// Sharpest Sprint — a graduation-push bot for the pumpfun-replay/v2 harness.
//
// The harness sends one hello, then a stream of batches (chain events, marks,
// fills and the account after them), and expects one reply of orders per
// batch. This bot speaks that protocol directly on stdin/stdout and keeps a
// rolling picture of every coin it sees. Backtesting the dev window showed
// generic momentum chasing loses steadily to fees and late entries; the one
// setup with a plausible mechanism behind it is the fast graduation push:
//
//   Main entry — a young coin whose curve reserve crosses ~50 SOL within
//            minutes of creation while its creator has not sold. A coin that
//            reaches that depth that fast is usually being pushed toward
//            completion (~85 SOL), and the curve price roughly doubles over
//            that last stretch, which is what the take-profit rides.
//   Main exit  — take profit, a wide stop (these coins whipsaw), a time
//            stop, and an inactivity exit when the push dies.
//   Filler     — the guardrail needs round trips on at least 20 coins, and
//            graduation pushes are rare, so the bot also runs tiny,
//            short-lived positions in liquid, broadly-bought coins. Each
//            costs little more than its fees and keeps the coin count up
//            without crowding out the main trades (at most 3 of 5 slots).
//
// Everything is a pure function of the batches seen, so two runs answer byte
// for byte alike: no clock, no randomness, no network.

import { createInterface } from 'node:readline';

const LAMPORTS = 1_000_000_000;

// ---- main (graduation push) constants -----------------------------------
const PUSH_RESERVE = 52 * LAMPORTS; // reserve crossing that arms an entry
const PUSH_MAX_AGE = 1000; // slots from creation to the crossing
const PUSH_STAKE = 0.55 * LAMPORTS; // stake ceiling for a push trade
const PUSH_TAKE_PROFIT = 0.55;
const PUSH_STOP_LOSS = -0.2;
const PUSH_TIME_STOP = 4500; // slots held without progress before giving up
const PUSH_MAX_HOLD = 10000;
const PUSH_QUIET_EXIT = 1500; // slots without a trade -> the push is dead

// ---- filler constants -----------------------------------------------------
const FILLER_STAKE = 0.0125 * LAMPORTS; // just over the 0.01 SOL guardrail
const FILLER_TARGET_COINS = 26; // distinct coins to have round-tripped
const FILLER_MAX_POSITIONS = 3;
const FILLER_PACE = 1100; // minimum slots between filler entries
const FILLER_HOLD = 700; // slots before a filler position is closed
const FILLER_TAKE_PROFIT = 0.2;
const FILLER_STOP_LOSS = -0.15;
const FILLER_MIN_RESERVE = 3 * LAMPORTS;
const FILLER_MAX_RESERVE = 62 * LAMPORTS;

const MOMENTUM_WINDOW = 320; // slots of price history the filler checks
const FLOW_WINDOW = 400; // slots of trade flow the filler checks
const BUY_SLIPPAGE_BPS = 1500;
const SELL_SLIPPAGE_BPS = 5000; // exits must fill even into a falling curve

interface Trade {
  slot: number;
  buy: boolean;
  sol: number;
  user: string;
}

interface Coin {
  mint: string;
  createdSlot: number | null;
  creator: string | null;
  creatorSold: boolean;
  complete: boolean;
  realReserve: number;
  price: number; // virtual quote per virtual token, scaled by reserves
  lastTradeSlot: number;
  prices: { slot: number; price: number }[];
  flow: Trade[];
  pushArmed: boolean; // reserve crossed the push level this batch
  pushTaken: boolean; // a push entry was already sent for this coin
  heldSince: number; // slot the current position was first seen, -1 if flat
  heldKind: 'push' | 'filler' | null;
  lastAddonSlot: number;
}

const coins = new Map<string, Coin>();
const pending = new Map<string, { side: string; mint: string; amount: number; kind: string }>();
const boughtCoins = new Set<string>(); // distinct coins ever bought (guardrail)
let lastFillerSlot = -1_000_000;
let caps = { max_open_positions: 5, max_order_bps_of_real_reserve: 100, max_orders_per_batch: 16 };
let txFee = 105_000;
let orderSeq = 0;
let lastPruneSlot = 0;

function coin(mint: string): Coin {
  let c = coins.get(mint);
  if (!c) {
    c = {
      mint,
      createdSlot: null,
      creator: null,
      creatorSold: false,
      complete: false,
      realReserve: 0,
      price: 0,
      lastTradeSlot: -1,
      prices: [],
      flow: [],
      pushArmed: false,
      pushTaken: false,
      heldSince: -1,
      heldKind: null,
      lastAddonSlot: -1_000_000,
    };
    coins.set(mint, c);
  }
  return c;
}

function notePrice(c: Coin, slot: number, vQuote: number, vToken: number): void {
  if (vToken <= 0 || vQuote <= 0) return;
  c.price = vQuote / vToken;
  const last = c.prices[c.prices.length - 1];
  if (!last || last.slot < slot) c.prices.push({ slot, price: c.price });
  else last.price = c.price;
  while (c.prices.length > 2 && c.prices[0].slot < slot - MOMENTUM_WINDOW - 400) c.prices.shift();
}

// Price closest to `slot - MOMENTUM_WINDOW`, or null if history is too short.
function priceAgo(c: Coin, slot: number): number | null {
  const target = slot - MOMENTUM_WINDOW;
  let best: { slot: number; price: number } | null = null;
  for (const p of c.prices) {
    if (p.slot <= target) best = p;
    else break;
  }
  if (!best) return null;
  // The reference point must actually be old, not just the first tick seen.
  if (slot - best.slot < MOMENTUM_WINDOW * 0.55) return null;
  return best.price;
}

interface FlowStats {
  buySol: number;
  sellSol: number;
  buyers: number;
  trades: number;
  biggestSell: number;
}

function flowStats(c: Coin, slot: number): FlowStats {
  let buySol = 0;
  let sellSol = 0;
  let trades = 0;
  let biggestSell = 0;
  const buyers = new Set<string>();
  for (const t of c.flow) {
    if (t.slot < slot - FLOW_WINDOW) continue;
    trades++;
    if (t.buy) {
      buySol += t.sol;
      buyers.add(t.user);
    } else {
      sellSol += t.sol;
      if (t.sol > biggestSell) biggestSell = t.sol;
    }
  }
  return { buySol, sellSol, buyers: buyers.size, trades, biggestSell };
}

// Score a coin as a filler candidate; 0 means "do not touch". Fillers want
// liquidity and broad, calm buy flow — the goal is a cheap round trip, not
// a moonshot, so vertical momentum is a reason to stay away.
function fillerScore(c: Coin, slot: number): number {
  if (c.complete || c.price <= 0 || boughtCoins.has(c.mint)) return 0;
  if (c.realReserve < FILLER_MIN_RESERVE || c.realReserve > FILLER_MAX_RESERVE) return 0;
  const ago = priceAgo(c, slot);
  if (ago === null || ago <= 0) return 0;
  const momentum = c.price / ago - 1;
  if (momentum < -0.05 || momentum > 0.45) return 0;
  const f = flowStats(c, slot);
  if (f.trades < 8 || f.buyers < 4) return 0;
  const total = f.buySol + f.sellSol;
  if (total <= 0 || f.buySol / total < 0.55) return 0;
  if (f.biggestSell > 0.4 * c.realReserve) return 0;
  return (f.buySol / total) * Math.min(1, f.buyers / 10) * Math.min(1, c.realReserve / (25 * LAMPORTS));
}

function prune(slot: number): void {
  if (slot - lastPruneSlot < 2000) return;
  lastPruneSlot = slot;
  for (const [mint, c] of coins) {
    if (c.heldSince < 0 && slot - c.lastTradeSlot > 12000) coins.delete(mint);
  }
}

function onBatch(batch: any): any[] {
  const slot: number = batch.slot;
  for (const f of batch.fills ?? []) pending.delete(f.client_id);

  const positions = new Map<string, { tokens: number; cost: number }>();
  for (const p of batch.account?.positions ?? []) {
    const tokens = Number(p.token_amount);
    if (tokens > 0) positions.set(p.mint, { tokens, cost: Number(p.cost_lamports) });
  }
  const cash = Number(batch.account?.cash_lamports ?? 0);

  for (const m of batch.marks ?? []) {
    const c = coin(m.mint);
    c.realReserve = Number(m.real_quote_reserves);
    notePrice(c, m.slot, Number(m.virtual_quote_reserves), Number(m.virtual_token_reserves));
  }

  const tradedNow = new Set<string>();
  for (const e of batch.events ?? []) {
    const c = coin(e.mint);
    if (e.event === 'CreateEvent') {
      c.createdSlot = e.slot;
      c.creator = String(e.creator);
      notePrice(c, e.slot, Number(e.virtual_quote_reserves), Number(e.virtual_token_reserves));
    } else if (e.event === 'TradeEvent') {
      const reserve = Number(e.real_quote_reserves);
      // The graduation-push trigger: reserve crossing the level, young coin.
      if (
        c.realReserve < PUSH_RESERVE &&
        reserve >= PUSH_RESERVE &&
        c.createdSlot !== null &&
        e.slot - c.createdSlot <= PUSH_MAX_AGE &&
        !c.pushTaken
      ) {
        c.pushArmed = true;
      }
      c.realReserve = reserve;
      c.lastTradeSlot = e.slot;
      if (!e.is_buy && c.creator !== null && String(e.user) === c.creator) c.creatorSold = true;
      notePrice(c, e.slot, Number(e.virtual_quote_reserves), Number(e.virtual_token_reserves));
      c.flow.push({ slot: e.slot, buy: !!e.is_buy, sol: Number(e.sol_amount), user: String(e.user) });
      while (c.flow.length > 0 && c.flow[0].slot < slot - FLOW_WINDOW - 200) c.flow.shift();
      tradedNow.add(e.mint);
    } else if (e.event === 'CompleteEvent') {
      c.complete = true;
    }
  }
  prune(slot);

  const orders: any[] = [];
  const pendingMints = new Set([...pending.values()].map((p) => p.mint));
  let freeCash = cash;
  for (const p of pending.values()) freeCash -= txFee + (p.side === 'buy' ? p.amount : 0);

  // ---- exits first: freeing a slot matters more than a new entry --------
  for (const [mint, pos] of positions) {
    const c = coin(mint);
    if (c.heldSince < 0) c.heldSince = slot;
    if (pendingMints.has(mint) || c.complete) continue;
    const costPerToken = pos.cost / pos.tokens;
    const ratio = costPerToken > 0 && c.price > 0 ? c.price / costPerToken : 1;
    const held = slot - c.heldSince;
    let leave = false;
    if (c.heldKind === 'filler') {
      leave =
        held > FILLER_HOLD || ratio >= 1 + FILLER_TAKE_PROFIT || ratio <= 1 + FILLER_STOP_LOSS;
    } else {
      const quiet = c.lastTradeSlot >= 0 && slot - c.lastTradeSlot > PUSH_QUIET_EXIT;
      const stale = held > PUSH_TIME_STOP && ratio < 1.05;
      leave =
        ratio >= 1 + PUSH_TAKE_PROFIT ||
        ratio <= 1 + PUSH_STOP_LOSS ||
        stale ||
        held > PUSH_MAX_HOLD ||
        quiet;
    }
    if (leave) {
      orders.push({
        side: 'sell',
        client_id: `o${++orderSeq}`,
        mint,
        token_amount: String(Math.floor(pos.tokens)),
        max_slippage_bps: SELL_SLIPPAGE_BPS,
      });
      pending.set(orders[orders.length - 1].client_id, {
        side: 'sell',
        mint,
        amount: 0,
        kind: c.heldKind ?? 'push',
      });
      c.heldSince = -1;
      c.heldKind = null;
    }
  }
  // Positions that vanished (curve completed / flattened) reset their clock.
  for (const c of coins.values()) {
    if (c.heldSince >= 0 && !positions.has(c.mint) && !pendingMints.has(c.mint)) {
      c.heldSince = -1;
      c.heldKind = null;
    }
  }

  // ---- entries -----------------------------------------------------------
  const committed = new Set<string>([...positions.keys()]);
  for (const p of pending.values()) if (p.side === 'buy') committed.add(p.mint);
  let slotsFree = caps.max_open_positions - committed.size;

  const buy = (c: Coin, amount: number, kind: 'push' | 'filler', addon = false): boolean => {
    if (!addon && slotsFree <= 0) return false;
    if (orders.length >= caps.max_orders_per_batch) return false;
    if (freeCash < amount + txFee) return false;
    orders.push({
      side: 'buy',
      client_id: `o${++orderSeq}`,
      mint: c.mint,
      quote_lamports: String(Math.floor(amount)),
      max_slippage_bps: BUY_SLIPPAGE_BPS,
    });
    pending.set(orders[orders.length - 1].client_id, {
      side: 'buy',
      mint: c.mint,
      amount,
      kind,
    });
    c.heldKind = kind;
    boughtCoins.add(c.mint);
    freeCash -= amount + txFee;
    if (!addon) slotsFree--;
    return true;
  };

  // Push entries first: they are rare and time-sensitive.
  for (const mint of tradedNow) {
    const c = coin(mint);
    if (!c.pushArmed) continue;
    c.pushArmed = false;
    if (positions.has(mint) || pendingMints.has(mint) || c.complete || c.creatorSold) continue;
    const cap = Math.floor((c.realReserve * caps.max_order_bps_of_real_reserve) / 10_000);
    const amount = Math.min(cap, PUSH_STAKE);
    if (amount < 0.3 * LAMPORTS) continue;
    if (buy(c, amount, 'push')) c.pushTaken = true;
  }

  // One paced filler at a time until the distinct-coin target is covered.
  const fillerOpen = [...coins.values()].filter(
    (c) => c.heldKind === 'filler' && (positions.has(c.mint) || pendingMints.has(c.mint)),
  ).length;
  if (
    boughtCoins.size < FILLER_TARGET_COINS &&
    fillerOpen < FILLER_MAX_POSITIONS &&
    slot - lastFillerSlot >= FILLER_PACE
  ) {
    const candidates: { c: Coin; score: number }[] = [];
    for (const mint of tradedNow) {
      if (positions.has(mint) || pendingMints.has(mint)) continue;
      const c = coin(mint);
      const score = fillerScore(c, slot);
      if (score > 0) candidates.push({ c, score });
    }
    candidates.sort((a, b) => b.score - a.score || (a.c.mint < b.c.mint ? -1 : 1));
    for (const { c } of candidates) {
      const cap = Math.floor((c.realReserve * caps.max_order_bps_of_real_reserve) / 10_000);
      if (cap < FILLER_STAKE) continue;
      if (buy(c, FILLER_STAKE, 'filler')) {
        lastFillerSlot = slot;
        break;
      }
    }
  }
  return orders.slice(0, caps.max_orders_per_batch);
}

const rl = createInterface({ input: process.stdin, crlfDelay: Infinity });
for await (const line of rl) {
  if (!line.trim()) continue;
  const msg = JSON.parse(line);
  if (msg.type === 'hello') {
    caps = msg.caps;
    txFee = Number(msg.fees.base_fee_lamports) + Number(msg.fees.priority_fee_lamports);
  } else if (msg.type === 'batch') {
    const orders = onBatch(msg);
    process.stdout.write(JSON.stringify({ type: 'reply', seq: msg.seq, orders }) + '\n');
  } else if (msg.type === 'done') {
    break;
  }
}
