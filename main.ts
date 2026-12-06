// Breakout Cube — a Rubik's Cube solver for make.fun
//
// One program answers a whole set of 10 scrambled 3x3x3 cubes. It reads
// /input/<id>/cube.txt (a 54-letter facelet string, Kociemba order) and
// writes /output/<id>/solution.txt (moves separated by spaces, half-turn
// metric: U, U2 and U' each count one move).
//
// Method: Kociemba two-phase search with IDA* and pruning tables.
//   Phase 1 reaches the subgroup G1 (corners and edges oriented, the four
//   middle-slice edges back in the middle slice) using any of the 18 moves.
//   Phase 2 solves inside G1 using only U, D quarter turns and half turns
//   of every face. The search runs over the TOTAL length, so the first
//   length that yields a solution is the shortest the search can prove
//   within its node budget, and a second pass keeps trying one move less.
//
// The heuristic is a pruning table: the exact distance-to-goal of three
// small coordinates, plus one combined table (corner twist x edge flip,
// 2187 x 2048 states) that is far stronger than the three alone. Every
// table is built at start-up by breadth-first search from the solved
// state, so the repository ships no lookup data and stays far under the
// 1 MiB cap.
//
// Determinism: the search is budgeted by WORK (a fixed number of expanded
// nodes per cube), never by the wall clock. The program reads no clock,
// no randomness and no environment value that could change an answer, so
// two runs on the same set write byte-identical files.
//
// Input is validated: a facelet string that names no cube, and a cube the
// search somehow fails to solve, both still get a (well-formed, empty)
// solution file, so the run never crashes and every instance is answered.

import { readdirSync, readFileSync, writeFileSync, mkdirSync, statSync } from 'node:fs';
import { join } from 'node:path';
import { pathToFileURL } from 'node:url';

// ---------------------------------------------------------------------------
// Constants
// ---------------------------------------------------------------------------

const FACES = 'URFDLB';

// The six basic face turns, as cubie permutations and orientation changes
// (the move definitions of the competition's cube model, cube.mjs).
// Each entry: cp/co for the 8 corners, ep/eo for the 12 edges.
// A move number is face * 3 + power: power 0 a quarter turn, 1 a half
// turn, 2 a counter-clockwise quarter turn.
const BASIC = [
  { cp: [3, 0, 1, 2, 4, 5, 6, 7], co: [0, 0, 0, 0, 0, 0, 0, 0], ep: [3, 0, 1, 2, 4, 5, 6, 7, 8, 9, 10, 11], eo: [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] }, // U
  { cp: [4, 1, 2, 0, 7, 5, 6, 3], co: [2, 0, 0, 1, 1, 0, 0, 2], ep: [8, 1, 2, 3, 11, 5, 6, 7, 4, 9, 10, 0], eo: [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] }, // R
  { cp: [1, 5, 2, 3, 0, 4, 6, 7], co: [1, 2, 0, 0, 2, 1, 0, 0], ep: [0, 9, 2, 3, 4, 8, 6, 7, 1, 5, 10, 11], eo: [0, 1, 0, 0, 0, 1, 0, 0, 1, 1, 0, 0] }, // F
  { cp: [0, 1, 2, 3, 5, 6, 7, 4], co: [0, 0, 0, 0, 0, 0, 0, 0], ep: [0, 1, 2, 3, 5, 6, 7, 4, 8, 9, 10, 11], eo: [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] }, // D
  { cp: [0, 2, 6, 3, 4, 1, 5, 7], co: [0, 1, 2, 0, 0, 2, 1, 0], ep: [0, 1, 10, 3, 4, 5, 9, 7, 8, 2, 6, 11], eo: [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] }, // L
  { cp: [0, 1, 3, 7, 4, 5, 2, 6], co: [0, 0, 1, 2, 0, 0, 2, 1], ep: [0, 1, 2, 11, 4, 5, 6, 10, 8, 9, 3, 7], eo: [0, 0, 0, 1, 0, 0, 0, 1, 0, 0, 1, 1] }, // B
];

// The ten moves of the subgroup G1: quarter turns of U and D, half turns
// of every face. Inside G1 no corner twists, no edge flips, and the
// middle-slice edges stay in the middle slice.
const G1_MOVES = [0, 1, 2, 9, 10, 11, 4, 13, 7, 16];

// Search budgets, counted in expanded nodes (deterministic work, not time).
const NODE_BUDGET_PER_CUBE = 25000000;
const PHASE_A_PER_T = 2000000; // nodes spent per total-length attempt, first pass
const PHASE_A_START_T = 18; // first total length tried for a first solution
const PHASE_A_MAX_T = 24; // last total length tried for a first solution
const IMPROVE_FLOOR = 12;     // never try to improve below this total length

// ---------------------------------------------------------------------------
// Small helpers
// ---------------------------------------------------------------------------

function binom(n, k) {
  if (k < 0 || k > n) return 0;
  if (k === 0 || k === n) return 1;
  let r = 1;
  for (let i = 0; i < k; i++) r = (r * (n - i)) / (i + 1);
  return r;
}

// Lehmer code of a permutation (values 0..n-1, each once): 0 is identity.
function permCode(p) {
  const n = p.length;
  let code = 0;
  for (let i = 0; i < n; i++) {
    let c = 0;
    for (let j = i + 1; j < n; j++) if (p[j] < p[i]) c++;
    code = code * (n - i) + c;
  }
  return code;
}

const moveName = (m) => FACES[(m / 3) | 0] + ['', '2', "'"][m % 3];

// ---------------------------------------------------------------------------
// Cube model (cubie form)
// ---------------------------------------------------------------------------

// Facelet indices of each corner and edge, in the order of the corner's
// and edge's own colours. Faces are U, R, F, D, L, B, nine facelets each.
const CORNER_FACELET = [
  [8, 9, 20], [6, 18, 38], [0, 36, 47], [2, 45, 11],
  [29, 26, 15], [27, 44, 24], [33, 53, 42], [35, 17, 51],
];
const EDGE_FACELET = [
  [5, 10], [7, 19], [3, 37], [1, 46],
  [32, 16], [28, 25], [30, 43], [34, 52],
  [23, 12], [21, 41], [50, 39], [48, 14],
];
const CORNER_COLOR = ['URF', 'UFL', 'ULB', 'UBR', 'DFR', 'DLF', 'DBL', 'DRB'];
const EDGE_COLOR = ['UR', 'UF', 'UL', 'UB', 'DR', 'DF', 'DL', 'DB', 'FR', 'FL', 'BL', 'BR'];

class Cube {
  constructor(o) {
    this.cp = o ? o.cp.slice() : [0, 1, 2, 3, 4, 5, 6, 7];
    this.co = o ? o.co.slice() : [0, 0, 0, 0, 0, 0, 0, 0];
    this.ep = o ? o.ep.slice() : [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11];
    this.eo = o ? o.eo.slice() : [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0];
  }

  clone() {
    return new Cube(this);
  }

  // One clockwise quarter turn of face f (0..5).
  basic(f) {
    const b = BASIC[f];
    const cp = new Array(8);
    const co = new Array(8);
    for (let to = 0; to < 8; to++) {
      cp[to] = this.cp[b.cp[to]];
      co[to] = (this.co[b.cp[to]] + b.co[to]) % 3;
    }
    const ep = new Array(12);
    const eo = new Array(12);
    for (let to = 0; to < 12; to++) {
      ep[to] = this.ep[b.ep[to]];
      eo[to] = (this.eo[b.ep[to]] + b.eo[to]) % 2;
    }
    this.cp = cp;
    this.co = co;
    this.ep = ep;
    this.eo = eo;
    return this;
  }

  // Move number m: face * 3 + power (0 quarter, 1 half, 2 counter-quarter).
  turn(m) {
    for (let k = 0; k <= m % 3; k++) this.basic((m / 3) | 0);
    return this;
  }

  apply(moves) {
    for (const m of moves) this.turn(m);
    return this;
  }

  isSolved() {
    for (let i = 0; i < 8; i++) if (this.cp[i] !== i || this.co[i] !== 0) return false;
    for (let i = 0; i < 12; i++) if (this.ep[i] !== i || this.eo[i] !== 0) return false;
    return true;
  }

  toFacelets() {
    const out = new Array(54);
    for (let i = 0; i < 6; i++) out[9 * i + 4] = FACES[i];
    for (let i = 0; i < 8; i++) {
      for (let n = 0; n < 3; n++) out[CORNER_FACELET[i][(n + this.co[i]) % 3]] = CORNER_COLOR[this.cp[i]][n];
    }
    for (let i = 0; i < 12; i++) {
      for (let n = 0; n < 2; n++) out[EDGE_FACELET[i][(n + this.eo[i]) % 2]] = EDGE_COLOR[this.ep[i]][n];
    }
    return out.join('');
  }

  // The cube a facelet string names, or null when it names none a cube
  // can be in (bad length, bad letters, wrong centres, a corner or edge
  // twice, or a parity/orientation a real cube cannot have).
  static fromFacelets(s) {
    if (typeof s !== 'string' || !/^[URFDLB]{54}$/.test(s)) return null;
    for (let i = 0; i < 6; i++) if (s[9 * i + 4] !== FACES[i]) return null;
    const c = new Cube();
    const seenC = new Set();
    for (let i = 0; i < 8; i++) {
      let ori = 0;
      while (ori < 3 && s[CORNER_FACELET[i][ori]] !== 'U' && s[CORNER_FACELET[i][ori]] !== 'D') ori++;
      if (ori === 3) return null;
      const col1 = s[CORNER_FACELET[i][(ori + 1) % 3]];
      const col2 = s[CORNER_FACELET[i][(ori + 2) % 3]];
      const j = CORNER_COLOR.findIndex(
        (cc) => cc[0] === s[CORNER_FACELET[i][ori]] && cc[1] === col1 && cc[2] === col2,
      );
      if (j < 0 || seenC.has(j)) return null;
      seenC.add(j);
      c.cp[i] = j;
      c.co[i] = ori;
    }
    const seenE = new Set();
    for (let i = 0; i < 12; i++) {
      const a = s[EDGE_FACELET[i][0]];
      const b = s[EDGE_FACELET[i][1]];
      let j = EDGE_COLOR.findIndex((ec) => ec[0] === a && ec[1] === b);
      let o = 0;
      if (j < 0) {
        j = EDGE_COLOR.findIndex((ec) => ec[0] === b && ec[1] === a);
        o = 1;
      }
      if (j < 0 || seenE.has(j)) return null;
      seenE.add(j);
      c.ep[i] = j;
      c.eo[i] = o;
    }
    if (c.toFacelets() !== s) return null;
    return c;
  }
}

// ---------------------------------------------------------------------------
// Coordinates: small numbers that name a cube's state, one per aspect
// ---------------------------------------------------------------------------

// Corner twist: base-3 digits of the first seven corner orientations.
// The eighth is fixed by the twist sum, so 3^7 = 2187 states, 0 solved.
function twistOf(c) {
  let t = 0;
  for (let i = 6; i >= 0; i--) t = t * 3 + c.co[i];
  return t;
}

// Edge flip: bits of the first eleven edge orientations. 2^11 = 2048
// states, 0 solved.
function flipOf(c) {
  let f = 0;
  for (let i = 10; i >= 0; i--) f = f * 2 + c.eo[i];
  return f;
}

// Middle-slice position: which four of the twelve edge slots hold the
// four middle-slice edges (FR, FL, BL, BR), as a combinatorial index.
// C(12,4) = 495 states. Solved (slots 8, 9, 10, 11) is index 494.
function sliceOf(c) {
  const pos = [];
  for (let s = 0; s < 12; s++) if (c.ep[s] >= 8) pos.push(s);
  return binom(pos[0], 1) + binom(pos[1], 2) + binom(pos[2], 3) + binom(pos[3], 4);
}

// Corner permutation inside G1 (and everywhere): Lehmer code, 40320 states.
function cornerPermOf(c) {
  return permCode(c.cp);
}

// Permutation of the eight up/down edges among their eight slots. Only
// meaningful inside G1, where those edges never leave those slots.
function edgePermOf(c) {
  return permCode(c.ep.slice(0, 8));
}

// Permutation of the four middle-slice edges among their four slots.
// Only meaningful inside G1. 24 states.
function slicePermOf(c) {
  return permCode([c.ep[8] - 8, c.ep[9] - 8, c.ep[10] - 8, c.ep[11] - 8]);
}

// ---------------------------------------------------------------------------
// Move tables: how one move changes one coordinate, built by BFS from the
// solved state. Each table is a flat Uint16Array, [state * nMoves + move].
// ---------------------------------------------------------------------------

// One basic quarter turn of face f on a copy of a corner-orientation array.
function coTurned(co, f) {
  const b = BASIC[f];
  const out = new Array(8);
  for (let to = 0; to < 8; to++) out[to] = (co[b.cp[to]] + b.co[to]) % 3;
  return out;
}

// One basic quarter turn of face f on a copy of an edge-orientation array.
function eoTurned(eo, f) {
  const b = BASIC[f];
  const out = new Array(12);
  for (let to = 0; to < 12; to++) out[to] = (eo[b.ep[to]] + b.eo[to]) % 2;
  return out;
}

// One basic quarter turn of face f on a copy of a corner-permutation array.
function cpTurned(cp, f) {
  const b = BASIC[f];
  const out = new Array(8);
  for (let to = 0; to < 8; to++) out[to] = cp[b.cp[to]];
  return out;
}

// One basic quarter turn of face f on a copy of a 12-edge permutation.
function epTurned(ep, f) {
  const b = BASIC[f];
  const out = new Array(12);
  for (let to = 0; to < 12; to++) out[to] = ep[b.ep[to]];
  return out;
}

// One basic quarter turn of face f on a middle-slice mask: a 12-bit number
// whose set bits are the slots holding middle-slice edges.
function maskTurned(mask, f) {
  const b = BASIC[f];
  let out = 0;
  for (let to = 0; to < 12; to++) if (mask & (1 << b.ep[to])) out |= 1 << to;
  return out;
}

// Move m (face * 3 + power) on a representative, via the basic-turn helper.
function repMoved(rep, m, turnFn) {
  let cur = rep;
  const face = (m / 3) | 0;
  for (let k = 0; k <= m % 3; k++) cur = turnFn(cur, face);
  return cur;
}

// The combinatorial index of a middle-slice mask (four bits set).
function sliceIndexOfMask(mask) {
  const pos = [];
  for (let s = 0; s < 12; s++) if (mask & (1 << s)) pos.push(s);
  return binom(pos[0], 1) + binom(pos[1], 2) + binom(pos[2], 3) + binom(pos[3], 4);
}

// Breadth-first build of one move table. `moves` is the list of move
// numbers (all 18, or the ten of G1). `start` is a representative of the
// goal state, `encode` maps a representative to its coordinate index.
function buildMoveTable(nStates, moves, start, turnFn, encode) {
  const table = new Uint16Array(nStates * moves.length);
  const seen = new Uint8Array(nStates);
  const qIdx = new Int32Array(nStates);
  const qRep = new Array(nStates);
  const startIdx = encode(start);
  seen[startIdx] = 1;
  qIdx[0] = startIdx;
  qRep[0] = start;
  let head = 0;
  let tail = 1;
  while (head < tail) {
    const s = qIdx[head];
    const rep = qRep[head];
    head++;
    const base = s * moves.length;
    for (let mi = 0; mi < moves.length; mi++) {
      const nrep = repMoved(rep, moves[mi], turnFn);
      const ns = encode(nrep);
      table[base + mi] = ns;
      if (!seen[ns]) {
        seen[ns] = 1;
        qIdx[tail] = ns;
        qRep[tail] = nrep;
        tail++;
      }
    }
  }
  return table;
}

// ---------------------------------------------------------------------------
// Pruning tables: exact distance-to-goal of one coordinate, by BFS.
// ---------------------------------------------------------------------------

function bfsDist(moveTable, nStates, nMoves, goal) {
  const dist = new Uint8Array(nStates).fill(255);
  const q = new Int32Array(nStates);
  let head = 0;
  let tail = 0;
  dist[goal] = 0;
  q[tail++] = goal;
  while (head < tail) {
    const s = q[head++];
    const d = dist[s] + 1;
    const base = s * nMoves;
    for (let m = 0; m < nMoves; m++) {
      const ns = moveTable[base + m];
      if (dist[ns] === 255) {
        dist[ns] = d;
        q[tail++] = ns;
      }
    }
  }
  return dist;
}

// A pair pruning table: the exact distance-to-goal of two coordinates
// together, by BFS over the pair. A pair table is always at least as
// strong as the best of the two separate tables, because it also knows
// how the two coordinates interact. States are indexed a * nB + b.
function bfsPair(moveA, nA, moveB, nB, nMoves, goalA, goalB) {
  const n = nA * nB;
  const dist = new Uint8Array(n).fill(255);
  const q = new Int32Array(n);
  let head = 0;
  let tail = 0;
  const goal = goalA * nB + goalB;
  dist[goal] = 0;
  q[tail++] = goal;
  while (head < tail) {
    const s = q[head++];
    const d = dist[s] + 1;
    const a = (s / nB) | 0;
    const b = s % nB;
    const ab = a * nMoves;
    const bb = b * nMoves;
    for (let m = 0; m < nMoves; m++) {
      const ns = moveA[ab + m] * nB + moveB[bb + m];
      if (dist[ns] === 255) {
        dist[ns] = d;
        q[tail++] = ns;
      }
    }
  }
  return dist;
}

// The combined twist x flip table (2187 x 2048 states): a much stronger
// phase-1 heuristic than the two separate tables, because it also knows
// how twist and flip interact. Built by BFS over the pair.
function bfsTwistFlip(twistMove, flipMove) {
  const n = 2187 * 2048;
  const dist = new Uint8Array(n).fill(255);
  const q = new Int32Array(n);
  let head = 0;
  let tail = 0;
  dist[0] = 0;
  q[tail++] = 0;
  while (head < tail) {
    const s = q[head++];
    const d = dist[s] + 1;
    const t = s >> 11;
    const f = s & 2047;
    const tb = t * 18;
    const fb = f * 18;
    for (let m = 0; m < 18; m++) {
      const ns = (twistMove[tb + m] << 11) | flipMove[fb + m];
      if (dist[ns] === 255) {
        dist[ns] = d;
        q[tail++] = ns;
      }
    }
  }
  return dist;
}

const ALL_MOVES = [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17];
const SOLVED_SLICE = binom(8, 1) + binom(9, 2) + binom(10, 3) + binom(11, 4); // 494

let TABLES = null;

// Test instrumentation only: records the last solve's work. It never
// changes an answer (solutions depend only on the node budgets).
export const DEBUG = { nodes: 0, status: '', rootH1: 0, rootTwist: 0, rootFlip: 0, rootSlice: 0 };

function buildTables() {
  if (TABLES) return TABLES;
  const twistMove = buildMoveTable(2187, ALL_MOVES, [0, 0, 0, 0, 0, 0, 0, 0], coTurned, (co) => {
    let t = 0;
    for (let i = 6; i >= 0; i--) t = t * 3 + co[i];
    return t;
  });
  const flipMove = buildMoveTable(2048, ALL_MOVES, [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], eoTurned, (eo) => {
    let f = 0;
    for (let i = 10; i >= 0; i--) f = f * 2 + eo[i];
    return f;
  });
  const sliceMove = buildMoveTable(495, ALL_MOVES, 0b111100000000, maskTurned, sliceIndexOfMask);
  const cornerMove = buildMoveTable(40320, G1_MOVES, [0, 1, 2, 3, 4, 5, 6, 7], cpTurned, permCode);
  const edgeMove = buildMoveTable(40320, G1_MOVES, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11], epTurned, (ep) => permCode(ep.slice(0, 8)));
  const slicePermMove = buildMoveTable(24, G1_MOVES, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11], epTurned, (ep) => permCode([ep[8] - 8, ep[9] - 8, ep[10] - 8, ep[11] - 8]));

  const twistPrun = bfsDist(twistMove, 2187, 18, 0);
  const flipPrun = bfsDist(flipMove, 2048, 18, 0);
  const slicePrun = bfsDist(sliceMove, 495, 18, SOLVED_SLICE);
  const twistFlipPrun = bfsTwistFlip(twistMove, flipMove);
  // Pair tables: each pair knows how its two coordinates interact, so
  // the best of the three pairs is a far stronger phase-1 heuristic
  // than any one coordinate alone.
  const twistSlicePrun = bfsPair(twistMove, 2187, sliceMove, 495, 18, 0, SOLVED_SLICE);
  const flipSlicePrun = bfsPair(flipMove, 2048, sliceMove, 495, 18, 0, SOLVED_SLICE);
  const cornerPrun = bfsDist(cornerMove, 40320, 10, 0);
  const edgePrun = bfsDist(edgeMove, 40320, 10, 0);
  const slicePermPrun = bfsDist(slicePermMove, 24, 10, 0);
  // Pair tables for phase 2, the same idea: corner x slice and edge x
  // slice together beat either coordinate alone.
  const cornerSlicePrun = bfsPair(cornerMove, 40320, slicePermMove, 24, 10, 0, 0);
  const edgeSlicePrun = bfsPair(edgeMove, 40320, slicePermMove, 24, 10, 0, 0);

  TABLES = { twistMove, flipMove, sliceMove, cornerMove, edgeMove, slicePermMove, twistPrun, flipPrun, slicePrun, twistFlipPrun, twistSlicePrun, flipSlicePrun, cornerPrun, edgePrun, slicePermPrun, cornerSlicePrun, edgeSlicePrun };
  return TABLES;
}

// ---------------------------------------------------------------------------
// Solver: two-phase IDA* over the total length
// ---------------------------------------------------------------------------

// Solve one facelet string. Returns an array of move numbers (possibly
// empty), never null. `nodeBudget` caps the total expanded nodes, so the
// run is deterministic: same input, same work, same answer.
function solveCube(facelets, nodeBudget) {
  const T = buildTables();
  const start = Cube.fromFacelets(facelets);
  if (start === null) return []; // names no cube: answer in format anyway
  if (start.isSolved()) return [];

  const t0 = twistOf(start);
  const f0 = flipOf(start);
  const s0 = sliceOf(start);
  // Phase-1 distance of the start cube: a lower bound on the phase-1
  // depth, so the first phase-1 depth worth trying.
  const h1root = Math.max(T.twistFlipPrun[(t0 << 11) | f0], T.twistSlicePrun[t0 * 495 + s0], T.flipSlicePrun[f0 * 495 + s0]);
  DEBUG.rootTwist = t0;
  DEBUG.rootFlip = f0;
  DEBUG.rootSlice = s0;
  DEBUG.rootH1 = h1root;

  let used = 0; // nodes expanded so far for this cube
  let limit = 0; // node cap of the search call now running
  const path = []; // moves of the solution being built

  // The cubie state at the end of `path`, replayed from the start cube.
  function replay() {
    const c = start.clone();
    for (const m of path) c.turn(m);
    return c;
  }

  // Phase 2: solve inside G1, SHORTEST first. The wrapper deepens the
  // phase-2 depth one move at a time (from the heuristic up to the
  // remaining total), so the first solution it returns for this G1 state
  // is that state's shortest, not merely the first a depth-first walk
  // happens to reach. That keeps the total short without any move
  // ordering, so the search stays fast. Returns 'found', 'none'
  // (proven: no solution this short from here) or 'cutoff'.
  function dfs2(maxDepth, cp, ep, sp) {
    const base = path.length;
    const h0 = Math.max(T.cornerSlicePrun[cp * 24 + sp], T.edgeSlicePrun[ep * 24 + sp]);
    for (let d = h0; d <= maxDepth; d++) {
      path.length = base;
      const r = dfs2Depth(0, d, cp, ep, sp, -1);
      if (r === 'found') return 'found';
      if (r === 'cutoff') {
        path.length = base;
        return 'cutoff';
      }
    }
    path.length = base;
    return 'none';
  }

  // One depth-first pass of phase 2, to exactly `maxDepth`.
  function dfs2Depth(depth, maxDepth, cp, ep, sp, prevFace) {
    used++;
    if (used >= limit) return 'cutoff';
    const h = Math.max(T.cornerSlicePrun[cp * 24 + sp], T.edgeSlicePrun[ep * 24 + sp]);
    if (h > maxDepth - depth) return 'none';
    if (cp === 0 && ep === 0 && sp === 0) return 'found';
    if (depth === maxDepth) return 'none';
    for (let gi = 0; gi < 10; gi++) {
      const m = G1_MOVES[gi];
      const face = (m / 3) | 0;
      if (face === prevFace) continue;
      if (prevFace === face + 3) continue; // opposite faces: one order only
      path.push(m);
      const r = dfs2Depth(depth + 1, maxDepth, T.cornerMove[cp * 10 + gi], T.edgeMove[ep * 10 + gi], T.slicePermMove[sp * 10 + gi], face);
      if (r === 'found') return 'found';
      if (r === 'cutoff') {
        path.pop();
        return 'cutoff';
      }
      path.pop();
    }
    return 'none';
  }

  // Phase 1: reach G1, then hand over to phase 2. `d1limit` is this
  // call's own phase-1 depth cap (kept tight, so the heuristic prunes
  // hard and the tree stays small); `totalLimit` is the total length
  // this call may spend (phase 1 + phase 2 together).
  function dfs1(depth, d1limit, totalLimit, twist, flip, slice, prevFace) {
    used++;
    if (used >= limit) return 'cutoff';
    const h1 = Math.max(T.twistFlipPrun[(twist << 11) | flip], T.twistSlicePrun[twist * 495 + slice], T.flipSlicePrun[flip * 495 + slice]);
    if (h1 > d1limit - depth) return 'none';
    if (twist === 0 && flip === 0 && slice === SOLVED_SLICE) {
      const st = replay();
      const r = dfs2(totalLimit - depth, cornerPermOf(st), edgePermOf(st), slicePermOf(st));
      if (r === 'found') return 'found';
      if (r === 'cutoff') return 'cutoff';
      // No phase-2 solution from this G1 state: keep going deeper in
      // phase 1, another G1 state may solve within the total.
    }
    if (depth === d1limit) return 'none';
    for (let m = 0; m < 18; m++) {
      const face = (m / 3) | 0;
      if (face === prevFace) continue;
      if (prevFace === face + 3) continue; // opposite faces: one order only
      path.push(m);
      const r = dfs1(depth + 1, d1limit, totalLimit, T.twistMove[twist * 18 + m], T.flipMove[flip * 18 + m], T.sliceMove[slice * 18 + m], face);
      if (r === 'found') return 'found';
      if (r === 'cutoff') {
        path.pop();
        return 'cutoff';
      }
      path.pop();
    }
    return 'none';
  }

  // Phase 1, branch-and-bound variant, used by the improving pass. Unlike
  // dfs1 it does NOT stop at the first solution: it records every
  // solution shorter than the current best (updating `best`/`bestLen`,
  // which tightens the prune for the rest of the tree) and keeps
  // exploring sibling branches, so one walk over the phase-1 tree finds
  // the shortest total it can reach instead of the first total a
  // fixed-total restart happens to reach. `d1limit` caps the phase-1
  // depth of this call; the bound is the shared `bestLen`.
  function dfs1BB(depth, d1limit, twist, flip, slice, prevFace) {
    used++;
    if (used >= limit) return 'cutoff';
    const h1 = Math.max(T.twistFlipPrun[(twist << 11) | flip], T.twistSlicePrun[twist * 495 + slice], T.flipSlicePrun[flip * 495 + slice]);
    if (h1 > d1limit - depth) return 'none';
    if (depth + h1 >= bestLen) return 'none'; // cannot beat the best total
    if (twist === 0 && flip === 0 && slice === SOLVED_SLICE) {
      const st = replay();
      const cp = cornerPermOf(st);
      const ep = edgePermOf(st);
      const sp = slicePermOf(st);
      const h2 = Math.max(T.cornerSlicePrun[cp * 24 + sp], T.edgeSlicePrun[ep * 24 + sp]);
      if (depth + h2 < bestLen) {
        const r = dfs2(bestLen - depth - 1, cp, ep, sp);
        if (r === 'found') {
          best = path.slice();
          bestLen = path.length;
          path.length = depth; // drop the phase-2 moves, keep exploring
        } else if (r === 'cutoff') {
          path.length = depth;
          return 'cutoff';
        } else {
          path.length = depth;
        }
      }
    }
    if (depth === d1limit) return 'none';
    for (let m = 0; m < 18; m++) {
      const face = (m / 3) | 0;
      if (face === prevFace) continue;
      if (prevFace === face + 3) continue; // opposite faces: one order only
      path.push(m);
      const r = dfs1BB(depth + 1, d1limit, T.twistMove[twist * 18 + m], T.flipMove[flip * 18 + m], T.sliceMove[slice * 18 + m], face);
      path.pop();
      if (r === 'cutoff') return 'cutoff';
    }
    return 'none';
  }

  // One bounded search for a solution of total length at most `total`.
  // Phase 1 is deepened one level at a time (a tight cap prunes far
  // harder than the loose total cap would), and each phase-1 depth gets
  // the phase-2 room that is left of the total.
  function searchTotal(total, budget) {
    limit = Math.min(used + budget, nodeBudget);
    for (let d1 = h1root; d1 <= total; d1++) {
      if (used >= limit) return { status: 'cutoff', moves: null };
      path.length = 0;
      const r = dfs1(0, d1, total, t0, f0, s0, -1);
      if (r === 'found') return { status: 'found', moves: path.slice() };
      if (r === 'cutoff') return { status: 'cutoff', moves: null };
      // 'none': no phase-1 solution of length at most d1 solves within
      // the total; try one phase-1 move deeper.
    }
    return { status: 'none', moves: null };
  }

  let best = null;
  let bestLen = 99;

  // First pass: find any solution, trying total lengths from 18 upward.
  for (let total = PHASE_A_START_T; total <= PHASE_A_MAX_T && !best; total++) {
    if (used >= nodeBudget) break;
    const r = searchTotal(total, Math.min(PHASE_A_PER_T, nodeBudget - used));
    if (r.status === 'found') {
      best = r.moves;
      bestLen = r.moves.length;
    }
  }
  // Fallback: a longer total, with whatever budget is left.
  if (!best && used < nodeBudget) {
    const r = searchTotal(26, nodeBudget - used);
    if (r.status === 'found') {
      best = r.moves;
      bestLen = r.moves.length;
    }
  }
  // Improving pass (branch and bound): one walk over the phase-1 tree
  // instead of restarting a fresh search for each shorter total. The
  // phase-1 depth is deepened one level at a time; every G1 state that
  // can beat the current best contributes its shortest phase 2, and the
  // best (and so the prune) tightens as shorter totals are found. The
  // phase-1 depth is capped at 13: a shorter total needs a short phase
  // 2, and a G1 state reached deeper than that almost never has one.
  // Runs until the node budget is spent or no shorter total is possible.
  // A second walk would only re-explore what this one already covered
  // under a tighter bound, so one walk is enough.
  if (best && bestLen > IMPROVE_FLOOR && used < nodeBudget) {
    limit = nodeBudget;
    for (let d1 = h1root; d1 <= Math.min(13, bestLen - 1) && used < nodeBudget; d1++) {
      path.length = 0;
      const r = dfs1BB(0, d1, t0, f0, s0, -1);
      if (r === 'cutoff') break;
    }
  }

  if (!best) {
    DEBUG.nodes = used;
    DEBUG.status = 'none-found';
    return [];
  }
  DEBUG.nodes = used;
  DEBUG.status = 'found:' + bestLen;
  // Safety net: never hand out a sequence that does not solve the cube.
  const check = start.clone().apply(best);
  if (!check.isSolved()) return [];
  return best;
}

// ---------------------------------------------------------------------------
// Entry point: one run answers every instance in the input directory
// ---------------------------------------------------------------------------

function main() {
  buildTables();
  const inputDir = process.env.MAKEFUN_INPUT_DIR || '/input';
  const outputDir = process.env.MAKEFUN_OUTPUT_DIR || '/output';
  let ids;
  try {
    ids = readdirSync(inputDir)
      .filter((d) => {
        try {
          return statSync(join(inputDir, d)).isDirectory();
        } catch {
          return false;
        }
      })
      .sort();
  } catch {
    ids = [];
  }
  for (const id of ids) {
    let moves = [];
    try {
      const text = readFileSync(join(inputDir, id, 'cube.txt'), 'utf8').trim();
      moves = solveCube(text, NODE_BUDGET_PER_CUBE);
    } catch {
      moves = [];
    }
    mkdirSync(join(outputDir, id), { recursive: true });
    writeFileSync(join(outputDir, id, 'solution.txt'), moves.length ? moves.map(moveName).join(' ') + '\n' : '');
    process.stderr.write(id + ': ' + moves.length + ' moves\n');
  }
}

const isMain = process.argv[1] && import.meta.url === pathToFileURL(process.argv[1]).href;
if (isMain) main();

export { solveCube, buildTables, moveName, Cube };
