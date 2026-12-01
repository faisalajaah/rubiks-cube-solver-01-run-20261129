// Rubik's Cube solver — my own implementation of Kociemba's two-phase algorithm.
//
// Phase 1: IDA* into the subgroup G1 (all corners/edges oriented, UD-slice edges
// in their slice), guided by pruning tables over (twist, slice) and (flip, slice).
// Phase 2: IDA* inside G1, guided by pruning tables over (corner perm, slice perm,
// parity) and (edge perm, slice perm, parity). The search is iterative-deepening
// over phase-1 depth; every phase-1 solution is completed in phase 2, and the
// shortest total found within a fixed deterministic node budget wins. No clock is
// ever read, so two runs on the same set are byte-identical.
//
// Coordinates are the standard Kociemba ones (twist 2187, flip 2048, slice 495,
// corner/edge permutations 20160, slice permutation 24); all tables are built at
// startup from the cube geometry below, nothing is shipped precomputed.
import { mkdirSync, readdirSync, readFileSync, writeFileSync } from 'node:fs';
import { join } from 'node:path';

const FACES = 'URFDLB';
// Corner slots: URF UFL ULB UBR DFR DLF DBL DRB. Edge slots: UR UF UL UB DR DF DL DB FR FL BL BR.
const CC = ['URF', 'UFL', 'ULB', 'UBR', 'DFR', 'DLF', 'DBL', 'DRB'];
const EC = ['UR', 'UF', 'UL', 'UB', 'DR', 'DF', 'DL', 'DB', 'FR', 'FL', 'BL', 'BR'];
// Facelet indices (0..53, faces U R F D L B, 9 each) of each cubie's stickers.
// Corners list U/D sticker first; edges list the sticker named first in EC first.
const CF = [
  [8, 9, 20], [6, 18, 38], [0, 36, 47], [2, 45, 11],
  [29, 26, 15], [27, 44, 24], [33, 53, 42], [35, 17, 51],
];
const EF = [
  [5, 10], [7, 19], [3, 37], [1, 46], [32, 16], [28, 25],
  [30, 43], [34, 52], [23, 12], [21, 41], [50, 39], [48, 14],
];
// A clockwise quarter turn of face f: the cubie now at slot i came from slot
// SRC[f][i] and its orientation grew by ORI[f][i]. (The cube's geometry: e.g. a U
// turn cycles the four U corners UBR->URF->UFL->ULB and the four U edges.)
const SRC_C = [
  [3, 0, 1, 2, 4, 5, 6, 7],
  [4, 1, 2, 0, 7, 5, 6, 3],
  [1, 5, 2, 3, 0, 4, 6, 7],
  [0, 1, 2, 3, 5, 6, 7, 4],
  [0, 2, 6, 3, 4, 1, 5, 7],
  [0, 1, 3, 7, 4, 5, 2, 6],
];
const ORI_C = [
  [0, 0, 0, 0, 0, 0, 0, 0],
  [2, 0, 0, 1, 1, 0, 0, 2],
  [1, 2, 0, 0, 2, 1, 0, 0],
  [0, 0, 0, 0, 0, 0, 0, 0],
  [0, 1, 2, 0, 0, 2, 1, 0],
  [0, 0, 1, 2, 0, 0, 2, 1],
];
const SRC_E = [
  [3, 0, 1, 2, 4, 5, 6, 7, 8, 9, 10, 11],
  [8, 1, 2, 3, 11, 5, 6, 7, 4, 9, 10, 0],
  [0, 9, 2, 3, 4, 8, 6, 7, 1, 5, 10, 11],
  [0, 1, 2, 3, 5, 6, 7, 4, 8, 9, 10, 11],
  [0, 1, 10, 3, 4, 5, 9, 7, 8, 2, 6, 11],
  [0, 1, 2, 11, 4, 5, 6, 10, 8, 9, 3, 7],
];
const ORI_E = [
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [0, 1, 0, 0, 0, 1, 0, 0, 1, 1, 0, 0],
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [0, 0, 0, 1, 0, 0, 0, 1, 0, 0, 1, 1],
];
// Move m = face*3 + power, power 0 quarter, 1 half, 2 counter-quarter.
const moveName = (m) => FACES[(m / 3) | 0] + ['', '2', "'"][m % 3];
const faceOf = (m) => (m / 3) | 0;

// ---- small combinatorics ----
const FACT = [1, 1, 2, 6, 24, 120, 720, 5040];
const CNK = [];
for (let n = 0; n <= 12; n++) {
  CNK.push([]);
  for (let k = 0; k <= 12; k++) {
    if (k < 0 || k > n) CNK[n][k] = 0;
    else if (k === 0 || k === n) CNK[n][k] = 1;
    else CNK[n][k] = CNK[n - 1][k - 1] + CNK[n - 1][k];
  }
}
const cnk = (n, k) => (n < 0 || k < 0 || k > n ? 0 : CNK[n][k]);

// ---- cube state (cubie model) ----
function newCube() {
  return {
    cp: [0, 1, 2, 3, 4, 5, 6, 7], co: [0, 0, 0, 0, 0, 0, 0, 0],
    ep: [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11], eo: [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  };
}
const _ncp = new Array(8); const _nco = new Array(8);
const _nep = new Array(12); const _neo = new Array(12);
function quarter(c, f) {
  const sc = SRC_C[f]; const oc = ORI_C[f]; const se = SRC_E[f]; const oe = ORI_E[f];
  for (let i = 0; i < 8; i++) { _ncp[i] = c.cp[sc[i]]; _nco[i] = (c.co[sc[i]] + oc[i]) % 3; }
  for (let i = 0; i < 12; i++) { _nep[i] = c.ep[se[i]]; _neo[i] = (c.eo[se[i]] + oe[i]) % 2; }
  for (let i = 0; i < 8; i++) { c.cp[i] = _ncp[i]; c.co[i] = _nco[i]; }
  for (let i = 0; i < 12; i++) { c.ep[i] = _nep[i]; c.eo[i] = _neo[i]; }
}
function applyMove(c, m) {
  const f = (m / 3) | 0;
  const times = (m % 3) + 1;
  for (let t = 0; t < times; t++) quarter(c, f);
}
function applyMoves(c, moves, n) {
  for (let i = 0; i < n; i++) applyMove(c, moves[i]);
}
function isSolved(c) {
  for (let i = 0; i < 8; i++) if (c.cp[i] !== i || c.co[i] !== 0) return false;
  for (let i = 0; i < 12; i++) if (c.ep[i] !== i || c.eo[i] !== 0) return false;
  return true;
}
function toFacelets(c) {
  const out = new Array(54);
  for (let i = 0; i < 6; i++) out[9 * i + 4] = FACES[i];
  for (let i = 0; i < 8; i++) for (let n = 0; n < 3; n++) out[CF[i][(n + c.co[i]) % 3]] = CC[c.cp[i]][n];
  for (let i = 0; i < 12; i++) for (let n = 0; n < 2; n++) out[EF[i][(n + c.eo[i]) % 2]] = EC[c.ep[i]][n];
  return out.join('');
}
function fromFacelets(s) {
  if (typeof s !== 'string' || !/^[URFDLB]{54}$/.test(s)) return null;
  for (let i = 0; i < 6; i++) if (s[9 * i + 4] !== FACES[i]) return null;
  const c = newCube();
  const seenC = new Set(); const seenE = new Set();
  for (let i = 0; i < 8; i++) {
    let ori = 0;
    while (ori < 3 && s[CF[i][ori]] !== 'U' && s[CF[i][ori]] !== 'D') ori++;
    if (ori === 3) return null;
    const j = CC.findIndex((cc) => cc[0] === s[CF[i][ori]] && cc[1] === s[CF[i][(ori + 1) % 3]] && cc[2] === s[CF[i][(ori + 2) % 3]]);
    if (j < 0 || seenC.has(j)) return null;
    seenC.add(j); c.cp[i] = j; c.co[i] = ori;
  }
  for (let i = 0; i < 12; i++) {
    const a = s[EF[i][0]]; const b = s[EF[i][1]];
    let j = EC.findIndex((ec) => ec[0] === a && ec[1] === b);
    let o = 0;
    if (j < 0) { j = EC.findIndex((ec) => ec[0] === b && ec[1] === a); o = 1; }
    if (j < 0 || seenE.has(j)) return null;
    seenE.add(j); c.ep[i] = j; c.eo[i] = o;
  }
  if (toFacelets(c) !== s) return null;
  return c;
}
function cornerParity(cp) {
  let s = 0;
  for (let i = 7; i >= 1; i--) for (let j = i - 1; j >= 0; j--) if (cp[j] > cp[i]) s++;
  return s % 2;
}

// ---- coordinates ----
function twistOf(co) { let v = 0; for (let i = 0; i < 7; i++) v = v * 3 + co[i]; return v; }
function setTwist(co, t) {
  let s = 0;
  for (let i = 6; i >= 0; i--) { co[i] = t % 3; s += co[i]; t = (t / 3) | 0; }
  co[7] = (3 - (s % 3)) % 3;
}
function flipOf(eo) { let v = 0; for (let i = 0; i < 11; i++) v = v * 2 + eo[i]; return v; }
function setFlip(eo, t) {
  let s = 0;
  for (let i = 10; i >= 0; i--) { eo[i] = t % 2; s += eo[i]; t = (t / 2) | 0; }
  eo[11] = (2 - (s % 2)) % 2;
}
// Slice coordinate: which 4 of the 12 edge slots hold the UD-slice edges (8..11).
// Ranked 0..494 with the solved position (slots 8,9,10,11) at 0.
function sliceOf(ep) {
  let r = 0; let k = 0;
  for (let i = 0; i < 12; i++) if (ep[i] >= 8) { k++; r += cnk(i, k); }
  return 494 - r;
}
function unrankSlicePositions(rank) {
  const p = [0, 0, 0, 0];
  let rem = 494 - rank;
  for (let k = 4; k >= 1; k--) {
    let n = 11;
    while (cnk(n, k) > rem) n--;
    p[k - 1] = n; rem -= cnk(n, k);
  }
  return p;
}
// FRtoBR: slice coordinate * 24 + Lehmer code of the slice edges' order.
function frtobrOf(ep) {
  const pos = []; const seq = [];
  for (let i = 0; i < 12; i++) if (ep[i] >= 8) { pos.push(i); seq.push(ep[i] - 8); }
  let r = 0; for (let j = 0; j < 4; j++) r += cnk(pos[j], j + 1);
  let perm = 0;
  for (let i = 0; i < 4; i++) {
    let cc = 0;
    for (let j = i + 1; j < 4; j++) if (seq[j] < seq[i]) cc++;
    perm = perm * (4 - i) + cc;
  }
  return (494 - r) * 24 + perm;
}
function setFRtoBR(ep, fr) {
  const slice = (fr / 24) | 0; let perm = fr % 24;
  const pos = unrankSlicePositions(slice);
  const rest = [8, 9, 10, 11]; const seq = [];
  for (let i = 0; i < 4; i++) {
    const f = FACT[3 - i]; const ix = (perm / f) | 0; perm %= f;
    seq.push(rest.splice(ix, 1)[0]);
  }
  const others = [0, 1, 2, 3, 4, 5, 6, 7];
  let si = 0; let oi = 0;
  for (let i = 0; i < 12; i++) {
    if (si < 4 && pos[si] === i) { ep[i] = seq[si]; si++; }
    else { ep[i] = others[oi]; oi++; }
  }
}
// Permutation of a subset of pieces (0..n-1) over all `total` slots:
// index = combination-rank * n! + Lehmer code of the order. Solved = 0.
// (For edges this is only a 20160-range coordinate inside G1, where pieces 0..5
// sit in slots 0..7; outside G1 it returns a larger index, which the phase-2
// move table stores but the phase-2 search never reads.)
function permCoordOf(arr, n, total) {
  const pos = []; const seq = [];
  for (let i = 0; i < total; i++) if (arr[i] < n) { pos.push(i); seq.push(arr[i]); }
  let comb = 0; for (let j = 0; j < n; j++) comb += cnk(pos[j], j + 1);
  let perm = 0;
  for (let i = 0; i < n; i++) {
    let cc = 0;
    for (let j = i + 1; j < n; j++) if (seq[j] < seq[i]) cc++;
    perm = perm * (n - i) + cc;
  }
  return comb * FACT[n] + perm;
}
function setPermCoord(arr, idx, n, nslots, total) {
  const f = FACT[n]; const comb = (idx / f) | 0; let perm = idx % f;
  const pos = []; let rem = comb;
  for (let k = n; k >= 1; k--) {
    let m = nslots - 1;
    while (cnk(m, k) > rem) m--;
    pos[k - 1] = m; rem -= cnk(m, k);
  }
  const rest = []; for (let i = 0; i < n; i++) rest.push(i);
  const seq = [];
  for (let i = 0; i < n; i++) {
    const ff = FACT[n - 1 - i]; const ix = (perm / ff) | 0; perm %= ff;
    seq.push(rest.splice(ix, 1)[0]);
  }
  const others = []; for (let i = n; i < total; i++) others.push(i);
  let si = 0; let oi = 0;
  for (let i = 0; i < total; i++) {
    if (si < n && pos[si] === i) { arr[i] = seq[si]; si++; }
    else { arr[i] = others[oi]; oi++; }
  }
}

// ---- tables ----
const N_TWIST = 2187; const N_FLIP = 2048; const N_FR = 11880;
const N_SLICE = 495; const N_PERM = 20160; const N_SPERM = 24;
const MOVES2 = [0, 1, 2, 4, 7, 9, 10, 11, 13, 16]; // U U2 U' R2 F2 D D2 D' L2 B2
const IN_MOVES2 = new Uint8Array(18);
for (const m of MOVES2) IN_MOVES2[m] = 1;
// A quarter turn of U or D permutes corners oddly; half turns and R/F/L/B
// quarter turns in phase 2 are even. Only U/D quarter turns flip corner parity.
const PARITY_FLIP = new Uint8Array(18);
for (let m = 0; m < 18; m++) PARITY_FLIP[m] = ((m / 3 | 0) === 0 || (m / 3 | 0) === 3) && (m % 3) !== 1 ? 1 : 0;

// Allowed next moves after a move of face `last` (6 = start): never the same face
// twice, and opposite faces only in the order U D, R L, F B.
function nextMoves(moves, last) {
  const out = [];
  for (const m of moves) {
    const f = (m / 3) | 0;
    if (last !== 6 && (f === last || f === last - 3)) continue;
    out.push(m);
  }
  return Int8Array.from(out);
}
const NEXT1 = []; const NEXT2 = [];
for (let last = 0; last <= 6; last++) {
  NEXT1.push(nextMoves([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17], last));
  NEXT2.push(nextMoves(MOVES2, last));
}

let moveTwist, moveFlip, moveFR, moveURF, moveURD, sliceMove, spermMove;
let pruneST, pruneSF, pruneTF, pruneP2A, pruneP2B;

function buildMoveTables() {
  const sc = newCube();
  moveTwist = new Int32Array(N_TWIST * 18);
  for (let i = 0; i < N_TWIST; i++) {
    for (let m = 0; m < 18; m++) {
      setTwist(sc.co, i); applyMove(sc, m);
      moveTwist[i * 18 + m] = twistOf(sc.co);
    }
  }
  moveFlip = new Int32Array(N_FLIP * 18);
  for (let i = 0; i < N_FLIP; i++) {
    for (let m = 0; m < 18; m++) {
      setFlip(sc.eo, i); applyMove(sc, m);
      moveFlip[i * 18 + m] = flipOf(sc.eo);
    }
  }
  moveFR = new Int32Array(N_FR * 18);
  for (let i = 0; i < N_FR; i++) {
    for (let m = 0; m < 18; m++) {
      setFRtoBR(sc.ep, i); applyMove(sc, m);
      moveFR[i * 18 + m] = frtobrOf(sc.ep);
    }
  }
  moveURF = new Int32Array(N_PERM * 18);
  for (let i = 0; i < N_PERM; i++) {
    for (let m = 0; m < 18; m++) {
      setPermCoord(sc.cp, i, 6, 8, 8); applyMove(sc, m);
      moveURF[i * 18 + m] = permCoordOf(sc.cp, 6, 8);
    }
  }
  moveURD = new Int32Array(N_PERM * 18);
  for (let i = 0; i < N_PERM; i++) {
    for (let m = 0; m < 18; m++) {
      setPermCoord(sc.ep, i, 6, 8, 12); applyMove(sc, m);
      moveURD[i * 18 + m] = permCoordOf(sc.ep, 6, 12);
    }
  }
  // Derived transitions: slice position (from any FRtoBR index with that slice),
  // and slice permutation (phase 2 keeps slicePos 0, so the FRtoBR index is the perm).
  sliceMove = new Int32Array(N_SLICE * 18);
  for (let s = 0; s < N_SLICE; s++) {
    for (let m = 0; m < 18; m++) sliceMove[s * 18 + m] = (moveFR[(s * 24) * 18 + m] / 24) | 0;
  }
  spermMove = new Int32Array(N_SPERM * 18);
  for (let s = 0; s < N_SPERM; s++) {
    for (let m = 0; m < 18; m++) spermMove[s * 18 + m] = moveFR[s * 18 + m] % 24;
  }
}

// Breadth-first pruning tables: dist[i] = moves from the solved coordinate.
// `next` maps (state, move) to the next state; `moves` is the move list.
function buildPrune(size, moves, next) {
  const dist = new Uint8Array(size).fill(255);
  const q = new Int32Array(size);
  dist[0] = 0; q[0] = 0;
  let head = 0; let tail = 1;
  while (head < tail) {
    const s = q[head++];
    const d = dist[s] + 1;
    for (let k = 0; k < moves.length; k++) {
      const j = next(s, moves[k]);
      if (dist[j] === 255) { dist[j] = d; q[tail++] = j; }
    }
  }
  return dist;
}
const ALL18 = [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17];

function buildPruneTables() {
  pruneST = buildPrune(N_SLICE * N_TWIST, ALL18, (i, m) => {
    const slice = i % N_SLICE; const twist = (i / N_SLICE) | 0;
    return moveTwist[twist * 18 + m] * N_SLICE + sliceMove[slice * 18 + m];
  });
  pruneSF = buildPrune(N_SLICE * N_FLIP, ALL18, (i, m) => {
    const slice = i % N_SLICE; const flip = (i / N_SLICE) | 0;
    return moveFlip[flip * 18 + m] * N_SLICE + sliceMove[slice * 18 + m];
  });
  // Joint orientation table: the distance to orient all corners AND edges at once.
  // It sees what the two slice tables miss (a move that fixes twist but breaks flip).
  pruneTF = buildPrune(N_TWIST * N_FLIP, ALL18, (i, m) => {
    const flip = i % N_FLIP; const twist = (i / N_FLIP) | 0;
    return moveTwist[twist * 18 + m] * N_FLIP + moveFlip[flip * 18 + m];
  });
  pruneP2A = buildPrune(N_SPERM * N_PERM * 2, MOVES2, (i, m) => {
    const parity = i % 2; const t = (i / 2) | 0;
    const sperm = t % N_SPERM; const urf = (t / N_SPERM) | 0;
    return (moveURF[urf * 18 + m] * N_SPERM + spermMove[sperm * 18 + m]) * 2 + (parity ^ PARITY_FLIP[m]);
  });
  pruneP2B = buildPrune(N_SPERM * N_PERM * 2, MOVES2, (i, m) => {
    const parity = i % 2; const t = (i / 2) | 0;
    const sperm = t % N_SPERM; const urd = (t / N_SPERM) | 0;
    return (moveURD[urd * 18 + m] * N_SPERM + spermMove[sperm * 18 + m]) * 2 + (parity ^ PARITY_FLIP[m]);
  });
}

let tablesReady = false;
function initTables() {
  if (tablesReady) return;
  buildMoveTables();
  buildPruneTables();
  tablesReady = true;
}

// ---- search ----
// Deterministic node budget per cube; the search never reads the clock.
const NODES_PER_CUBE = 12000000;
const STOP_LEN = 16; // stop improving a cube once a solution this short is found
const D1_MAX = 12; // phase-1 depth beyond this cannot yield a short total

const dist1 = (flip, twist, slice) => {
  const a = pruneSF[flip * N_SLICE + slice];
  const b = pruneST[twist * N_SLICE + slice];
  const c = pruneTF[twist * N_FLIP + flip];
  return a > b ? (a > c ? a : c) : (b > c ? b : c);
};
const dist2 = (urd, urf, sperm, parity) => {
  const a = pruneP2B[(urd * N_SPERM + sperm) * 2 + parity];
  const b = pruneP2A[(urf * N_SPERM + sperm) * 2 + parity];
  return a > b ? a : b;
};

function solveCube(start) {
  const flip0 = flipOf(start.eo);
  const twist0 = twistOf(start.co);
  const slice0 = sliceOf(start.ep);
  const path = new Int8Array(32);
  let best = null;
  let bestLen = 23;
  let nodes = 0;
  let stopped = false;

  function phase2(depth, target, urd, urf, sperm, parity, last, base) {
    if (++nodes > NODES_PER_CUBE) { stopped = true; return false; }
    if (depth === target) return dist2(urd, urf, sperm, parity) === 0;
    if (dist2(urd, urf, sperm, parity) > target - depth) return false;
    const next = NEXT2[last];
    for (let k = 0; k < next.length; k++) {
      const m = next[k];
      path[base + depth] = m;
      if (phase2(depth + 1, target, moveURD[urd * 18 + m], moveURF[urf * 18 + m],
        spermMove[sperm * 18 + m], parity ^ PARITY_FLIP[m], faceOf(m), base)) return true;
      if (stopped) return false;
    }
    return false;
  }

  function tryPhase2(d1) {
    // Replay the phase-1 prefix on the start cube to get the phase-2 coordinates.
    const c = newCube();
    c.cp = start.cp.slice(); c.co = start.co.slice(); c.ep = start.ep.slice(); c.eo = start.eo.slice();
    applyMoves(c, path, d1);
    const urf = permCoordOf(c.cp, 6, 8);
    const urd = permCoordOf(c.ep, 6, 12);
    const sperm = frtobrOf(c.ep) % 24;
    const parity = cornerParity(c.cp);
    const last = d1 === 0 ? 6 : faceOf(path[d1 - 1]);
    const d2min = dist2(urd, urf, sperm, parity);
    for (let d2 = d2min; d1 + d2 < bestLen; d2++) {
      if (phase2(0, d2, urd, urf, sperm, parity, last, d1)) {
        best = Array.from(path.subarray(0, d1 + d2));
        bestLen = d1 + d2;
        return;
      }
      if (stopped) return;
    }
  }

  function phase1(depth, target, flip, twist, slice, last) {
    if (++nodes > NODES_PER_CUBE) { stopped = true; return; }
    if (depth === target) {
      if (dist1(flip, twist, slice) === 0 && (depth === 0 || !IN_MOVES2[path[depth - 1]])) tryPhase2(depth);
      return;
    }
    if (dist1(flip, twist, slice) > target - depth) return;
    const next = NEXT1[last];
    for (let k = 0; k < next.length; k++) {
      const m = next[k];
      path[depth] = m;
      phase1(depth + 1, target, moveFlip[flip * 18 + m], moveTwist[twist * 18 + m],
        sliceMove[slice * 18 + m], faceOf(m));
      if (stopped) return;
    }
  }

  for (let d1 = 0; d1 <= D1_MAX && d1 < bestLen && !stopped && bestLen > STOP_LEN; d1++) {
    phase1(0, d1, flip0, twist0, slice0, 6);
  }
  return best;
}

// Inverting a cube state (piece p at slot i with orientation o goes back) and a
// move list. A solution of the inverse cube, inverted, solves the original cube —
// and the inverse cube's two-phase search tree is a genuinely different draw.
const INV_POW = [2, 1, 0];
const invMove = (m) => ((m / 3) | 0) * 3 + INV_POW[m % 3];
function invertState(c) {
  const inv = newCube();
  for (let i = 0; i < 8; i++) { inv.cp[c.cp[i]] = i; inv.co[c.cp[i]] = (3 - c.co[i]) % 3; }
  for (let i = 0; i < 12; i++) { inv.ep[c.ep[i]] = i; inv.eo[c.ep[i]] = c.eo[i]; }
  return inv;
}

// Merge/cancel adjacent moves on the same face (U U' -> drop, U U -> U2, ...).
function cleanup(moves) {
  const out = [];
  for (const m of moves) {
    const top = out.length - 1;
    if (top >= 0 && faceOf(out[top]) === faceOf(m)) {
      const sum = ((out[top] % 3) + 1 + (m % 3) + 1) % 4;
      out.pop();
      if (sum !== 0) out.push(faceOf(m) * 3 + sum - 1);
    } else out.push(m);
  }
  return out;
}

// ---- main ----
const I = process.env.MAKEFUN_INPUT_DIR ?? '/input';
const O = process.env.MAKEFUN_OUTPUT_DIR ?? '/output';
initTables();
for (const id of readdirSync(I).sort()) {
  let solution = '';
  try {
    const cube = fromFacelets(readFileSync(join(I, id, 'cube.txt'), 'utf8').trim());
    if (cube !== null) {
      let moves = solveCube(cube);
      if (moves !== null) {
        let clean = cleanup(moves);
        // A second, independent draw: solve the inverse cube when the direct
        // solution is long, and keep whichever comes back shorter.
        if (clean.length > 18) {
          const inv = solveCube(invertState(cube));
          if (inv !== null) {
            const back = cleanup(inv.reverse().map(invMove));
            if (back.length < clean.length) clean = back;
          }
        }
        const check = newCube();
        check.cp = cube.cp.slice(); check.co = cube.co.slice();
        check.ep = cube.ep.slice(); check.eo = cube.eo.slice();
        applyMoves(check, clean, clean.length);
        if (isSolved(check)) solution = clean.map(moveName).join(' ');
      }
    }
  } catch { solution = ''; }
  mkdirSync(join(O, id), { recursive: true });
  writeFileSync(join(O, id, 'solution.txt'), solution + '\n');
}
