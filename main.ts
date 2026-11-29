// Kociemba two-phase Rubik's Cube solver.
//
// Written from scratch for make.fun's "Build the best Rubik's Cube solver,
// 29 November 2026" bounty. One program answers a whole set of 10 cubes:
// it reads /input/<id>/cube.txt (a 54-letter facelet string, Kociemba order
// U, R, F, D, L, B) and writes /output/<id>/solution.txt (space-separated
// moves in the half-turn metric).
//
//   MAKEFUN_INPUT_DIR=... MAKEFUN_OUTPUT_DIR=... node main.ts
//
// Algorithm: Herbert Kociemba's two-phase algorithm.
//   Phase 1 drives the cube into the subgroup G1 (all corners and edges
//   oriented, the four middle-slice edges in the middle layer) with any of
//   the 18 moves, guided by two pruning tables (slice+twist, slice+flip).
//   Phase 2 solves inside G1 with the 10 moves U, U2, U', D, D2, D', R2,
//   L2, F2, B2, guided by two more pruning tables (slice-sorted + corner
//   permutation, slice-sorted + edge permutation). All four pruning tables
//   are built at run time by breadth-first search; no tables are shipped.
//   The search is iterative-deepening A* over the total length, so the
//   first solution found is the shortest the two-phase search can prove at
//   the budget; a short "secure" pass first guarantees a solution, then
//   the remaining budget is spent trying to shorten it. The cube is also
//   solved from its inverse and the shorter of the two directions is kept.
//
// Determinism: every search is cut off by a node budget only. The program
// never reads the wall clock, never uses randomness, never touches the
// network, and never lets the environment change its output, so two runs
// write byte-identical files. Node 22+ runs this file directly (erasable
// TypeScript syntax only, no imports beyond node built-ins).

import { mkdirSync, readdirSync, readFileSync, writeFileSync } from 'node:fs';
import { join } from 'node:path';

// ---------------------------------------------------------------------------
// The cube: cubie model and the six face turns.
//
// A cube is (cp, co, ep, eo): 8 corner cubies with orientations, 12 edge
// cubies with orientations. The six quarter turns below are the subject's
// own move definitions (kit/program/generator/subject/cube.mjs): cp[to] is
// the cubie that moves into position `to`, and co/ep/eo are the matching
// orientation changes. Applying a move m to a cube c is c * m:
//   newCp[to] = c.cp[m.cp[to]], newCo[to] = (c.co[m.cp[to]] + m.co[to]) % 3
// and likewise for the edges (mod 2).
// ---------------------------------------------------------------------------

const FACES = 'URFDLB';

// Corner positions: URF, UFL, ULB, UBR, DFR, DLF, DBL, DRB.
// Edge positions:   UR, UF, UL, UB, DR, DF, DL, DB, FR, FL, BL, BR.
const FACE_TURNS = [
  // U
  { cp: [3, 0, 1, 2, 4, 5, 6, 7], co: [0, 0, 0, 0, 0, 0, 0, 0],
    ep: [3, 0, 1, 2, 4, 5, 6, 7, 8, 9, 10, 11], eo: [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] },
  // R
  { cp: [4, 1, 2, 0, 7, 5, 6, 3], co: [2, 0, 0, 1, 1, 0, 0, 2],
    ep: [8, 1, 2, 3, 11, 5, 6, 7, 4, 9, 10, 0], eo: [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] },
  // F
  { cp: [1, 5, 2, 3, 0, 4, 6, 7], co: [1, 2, 0, 0, 2, 1, 0, 0],
    ep: [0, 9, 2, 3, 4, 8, 6, 7, 1, 5, 10, 11], eo: [0, 1, 0, 0, 0, 1, 0, 0, 1, 1, 0, 0] },
  // D
  { cp: [0, 1, 2, 3, 5, 6, 7, 4], co: [0, 0, 0, 0, 0, 0, 0, 0],
    ep: [0, 1, 2, 3, 5, 6, 7, 4, 8, 9, 10, 11], eo: [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] },
  // L
  { cp: [0, 2, 6, 3, 4, 1, 5, 7], co: [0, 1, 2, 0, 0, 2, 1, 0],
    ep: [0, 1, 10, 3, 4, 5, 9, 7, 8, 2, 6, 11], eo: [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] },
  // B
  { cp: [0, 1, 3, 7, 4, 5, 2, 6], co: [0, 0, 1, 2, 0, 0, 2, 1],
    ep: [0, 1, 2, 11, 4, 5, 6, 10, 8, 9, 3, 7], eo: [0, 0, 0, 1, 0, 0, 0, 1, 0, 0, 1, 1] },
];

// The 18 moves: move number m = face * 3 + power, power 0 a quarter turn,
// 1 a half turn, 2 a counter-clockwise quarter turn.
const MOVE_FACE = [0, 0, 0, 1, 1, 1, 2, 2, 2, 3, 3, 3, 4, 4, 4, 5, 5, 5];
const MOVE_NAME = ['U', 'U2', "U'", 'R', 'R2', "R'", 'F', 'F2', "F'", 'D', 'D2', "D'", 'L', 'L2', "L'", 'B', 'B2', "B'"];
// The 10 moves that stay inside G1: U, U2, U', R2, F2, D, D2, D', L2, B2.
const G1_MOVES = [0, 1, 2, 4, 7, 9, 10, 11, 13, 16];
const IN_G1 = new Uint8Array(18);
for (const m of G1_MOVES) IN_G1[m] = 1;

// Moves allowed after a move on face `last` (6 = no previous move): never
// the same face twice running, and opposite faces only in the order
// U D, R L, F B (so D after U is kept but U after D is dropped: the two
// orders name the same state, and one of them is enough). This cuts the
// branching from 15 to 12 after the first move and keeps the search
// complete, because any dropped order can be rewritten in the kept one.
const NEXT1 = [];
const NEXT2 = [];
for (let last = 0; last <= 6; last++) {
  const l1 = [];
  const l2 = [];
  for (let m = 0; m < 18; m++) {
    const f = MOVE_FACE[m];
    if (last === 6 || (f !== last && f !== last - 3)) l1.push(m);
  }
  for (let k = 0; k < 10; k++) {
    const f = MOVE_FACE[G1_MOVES[k]];
    if (last === 6 || (f !== last && f !== last - 3)) l2.push(k);
  }
  NEXT1.push(l1);
  NEXT2.push(l2);
}

// Cubie form of each of the 18 moves, as flat tables.
const MCP = new Int32Array(18 * 8);
const MCO = new Int32Array(18 * 8);
const MEP = new Int32Array(18 * 12);
const MEO = new Int32Array(18 * 12);
for (let face = 0; face < 6; face++) {
  for (let power = 0; power < 3; power++) {
    const m = face * 3 + power;
    let cp = [0, 1, 2, 3, 4, 5, 6, 7];
    let co = [0, 0, 0, 0, 0, 0, 0, 0];
    let ep = [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11];
    let eo = [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0];
    const t = FACE_TURNS[face];
    for (let k = 0; k <= power; k++) {
      const ncp = new Array(8);
      const nco = new Array(8);
      const nep = new Array(12);
      const neo = new Array(12);
      for (let i = 0; i < 8; i++) { ncp[i] = cp[t.cp[i]]; nco[i] = (co[t.cp[i]] + t.co[i]) % 3; }
      for (let i = 0; i < 12; i++) { nep[i] = ep[t.ep[i]]; neo[i] = (eo[t.ep[i]] + t.eo[i]) % 2; }
      cp = ncp; co = nco; ep = nep; eo = neo;
    }
    for (let i = 0; i < 8; i++) { MCP[m * 8 + i] = cp[i]; MCO[m * 8 + i] = co[i]; }
    for (let i = 0; i < 12; i++) { MEP[m * 12 + i] = ep[i]; MEO[m * 12 + i] = eo[i]; }
  }
}

// ---------------------------------------------------------------------------
// Facelet string <-> cubie conversion (the net of cube.txt, Kociemba order).
// ---------------------------------------------------------------------------

const fidx = (face, n) => 9 * FACES.indexOf(face) + n - 1;
const CORNER_FACELET = [
  [fidx('U', 9), fidx('R', 1), fidx('F', 3)],
  [fidx('U', 7), fidx('F', 1), fidx('L', 3)],
  [fidx('U', 1), fidx('L', 1), fidx('B', 3)],
  [fidx('U', 3), fidx('B', 1), fidx('R', 3)],
  [fidx('D', 3), fidx('F', 9), fidx('R', 7)],
  [fidx('D', 1), fidx('L', 9), fidx('F', 7)],
  [fidx('D', 7), fidx('B', 9), fidx('L', 7)],
  [fidx('D', 9), fidx('R', 9), fidx('B', 7)],
];
const EDGE_FACELET = [
  [fidx('U', 6), fidx('R', 2)],
  [fidx('U', 8), fidx('F', 2)],
  [fidx('U', 4), fidx('L', 2)],
  [fidx('U', 2), fidx('B', 2)],
  [fidx('D', 6), fidx('R', 8)],
  [fidx('D', 2), fidx('F', 8)],
  [fidx('D', 4), fidx('L', 8)],
  [fidx('D', 8), fidx('B', 8)],
  [fidx('F', 6), fidx('R', 4)],
  [fidx('F', 4), fidx('L', 6)],
  [fidx('B', 6), fidx('L', 4)],
  [fidx('B', 4), fidx('R', 6)],
];
const CORNER_COLOR = ['URF', 'UFL', 'ULB', 'UBR', 'DFR', 'DLF', 'DBL', 'DRB'];
const EDGE_COLOR = ['UR', 'UF', 'UL', 'UB', 'DR', 'DF', 'DL', 'DB', 'FR', 'FL', 'BL', 'BR'];

function fromFacelets(s) {
  if (typeof s !== 'string' || !/^[URFDLB]{54}$/.test(s)) return null;
  for (let i = 0; i < 6; i++) if (s[9 * i + 4] !== FACES[i]) return null;
  const cp = new Array(8);
  const co = new Array(8);
  const ep = new Array(12);
  const eo = new Array(12);
  const seenC = new Set();
  for (let i = 0; i < 8; i++) {
    let ori = 0;
    while (ori < 3 && s[CORNER_FACELET[i][ori]] !== 'U' && s[CORNER_FACELET[i][ori]] !== 'D') ori++;
    if (ori === 3) return null;
    const col1 = s[CORNER_FACELET[i][(ori + 1) % 3]];
    const col2 = s[CORNER_FACELET[i][(ori + 2) % 3]];
    const j = CORNER_COLOR.findIndex((cc) => cc[0] === s[CORNER_FACELET[i][ori]] && cc[1] === col1 && cc[2] === col2);
    if (j < 0 || seenC.has(j)) return null;
    seenC.add(j);
    cp[i] = j;
    co[i] = ori;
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
    ep[i] = j;
    eo[i] = o;
  }
  const c = { cp, co, ep, eo };
  if (toFacelets(c) !== s) return null;
  return c;
}

function toFacelets(c) {
  const out = new Array(54);
  for (let i = 0; i < 6; i++) out[9 * i + 4] = FACES[i];
  for (let i = 0; i < 8; i++) {
    for (let n = 0; n < 3; n++) out[CORNER_FACELET[i][(n + c.co[i]) % 3]] = CORNER_COLOR[c.cp[i]][n];
  }
  for (let i = 0; i < 12; i++) {
    for (let n = 0; n < 2; n++) out[EDGE_FACELET[i][(n + c.eo[i]) % 2]] = EDGE_COLOR[c.ep[i]][n];
  }
  return out.join('');
}

function invertCubie(c) {
  const cp = new Array(8);
  const co = new Array(8);
  const ep = new Array(12);
  const eo = new Array(12);
  for (let i = 0; i < 8; i++) { cp[c.cp[i]] = i; co[c.cp[i]] = (3 - c.co[i]) % 3; }
  for (let i = 0; i < 12; i++) { ep[c.ep[i]] = i; eo[c.ep[i]] = c.eo[i]; }
  return { cp, co, ep, eo };
}

function invertMoves(moves) {
  const out = new Array(moves.length);
  for (let i = 0; i < moves.length; i++) {
    const m = moves[moves.length - 1 - i];
    const face = (m / 3) | 0;
    const p = m % 3;
    out[i] = face * 3 + (p === 0 ? 2 : p === 2 ? 0 : 1);
  }
  return out;
}

// ---------------------------------------------------------------------------
// Coordinates. Twist (corner orientation, 3^7), flip (edge orientation,
// 2^11), slice (which 4 of the 12 edge slots hold the middle-slice edges
// FR, FL, BL, BR: C(12,4) = 495), corner permutation (8!), the permutation
// of the 8 U/D edges (8!), and the sorted slice (the order of the 4 middle
// edges in their slots, 4!).
// ---------------------------------------------------------------------------

const N_TWIST = 2187;
const N_FLIP = 2048;
const N_SLICE = 495;
const N_CORN = 40320;
const N_EDGE = 40320;
const N_SS = 24;

const FACT = [1, 1, 2, 6, 24, 120, 720, 5040, 40320];
const BINOM = [];
for (let n = 0; n <= 12; n++) {
  BINOM[n] = new Array(13).fill(0);
  for (let k = 0; k <= n; k++) BINOM[n][k] = k === 0 || k === n ? 1 : BINOM[n - 1][k - 1] + BINOM[n - 1][k];
}

function twistOf(co) {
  let t = 0;
  for (let i = 0; i < 7; i++) t = t * 3 + co[i];
  return t;
}
function decodeTwist(t, co) {
  let sum = 0;
  for (let i = 6; i >= 0; i--) { co[i] = t % 3; sum += co[i]; t = (t / 3) | 0; }
  co[7] = (3 - (sum % 3)) % 3;
}
function flipOf(eo) {
  let f = 0;
  for (let i = 0; i < 11; i++) f = f * 2 + eo[i];
  return f;
}
function decodeFlip(f, eo) {
  let sum = 0;
  for (let i = 10; i >= 0; i--) { eo[i] = f & 1; sum += eo[i]; f >>= 1; }
  eo[11] = sum % 2;
}
function sliceOf(ep) {
  const pos = [];
  for (let i = 0; i < 12; i++) if (ep[i] >= 8) pos.push(i);
  // Mirror the positions before the combinatorial index, so the solved
  // state (slice edges at 8, 9, 10, 11) encodes as 0: the pruning search
  // and the G1 test both take 0 to mean "solved" for this coordinate.
  const r0 = 11 - pos[3];
  const r1 = 11 - pos[2];
  const r2 = 11 - pos[1];
  const r3 = 11 - pos[0];
  return BINOM[r3][4] + BINOM[r2][3] + BINOM[r1][2] + BINOM[r0][1];
}
function decodeSlice(s, ep) {
  const r = new Array(4);
  let rem = s;
  for (let k = 4; k >= 1; k--) {
    let x = k - 1;
    while (BINOM[x + 1][k] <= rem) x++;
    r[4 - k] = x;
    rem -= BINOM[x][k];
  }
  // r holds [r3, r2, r1, r0]; un-mirror to the ascending positions.
  const pos = [11 - r[0], 11 - r[1], 11 - r[2], 11 - r[3]];
  for (let i = 0; i < 12; i++) ep[i] = -1;
  for (let j = 0; j < 4; j++) ep[pos[j]] = 8 + j;
  let v = 0;
  for (let i = 0; i < 12; i++) if (ep[i] === -1) ep[i] = v++;
}
function permOf(a, n) {
  let idx = 0;
  for (let i = 0; i < n; i++) {
    let c = 0;
    for (let j = i + 1; j < n; j++) if (a[j] < a[i]) c++;
    idx += c * FACT[n - 1 - i];
  }
  return idx;
}
function decodePerm(idx, n, out) {
  const used = new Array(n).fill(false);
  for (let i = 0; i < n; i++) {
    const f = FACT[n - 1 - i];
    const d = (idx / f) | 0;
    idx %= f;
    let cnt = -1;
    for (let v = 0; v < n; v++) {
      if (!used[v]) {
        cnt++;
        if (cnt === d) { out[i] = v; used[v] = true; break; }
      }
    }
  }
}

// ---------------------------------------------------------------------------
// Move tables: how each coordinate changes under each move. Built by
// decoding a coordinate, applying the move to a representative cubie, and
// encoding the result. Phase 1 uses all 18 moves; phase 2 uses the 10 G1
// moves, which keep the middle-slice edges in the middle layer and the U/D
// edges in the U/D layers, so the phase-2 coordinates stay well defined.
// ---------------------------------------------------------------------------

const twistMove = new Int32Array(N_TWIST * 18);
const flipMove = new Int32Array(N_FLIP * 18);
const sliceMove = new Int32Array(N_SLICE * 18);
const cornerMove = new Int32Array(N_CORN * 10);
const edgeMove = new Int32Array(N_EDGE * 10);
const ssMove = new Int32Array(N_SS * 10);

function buildMoveTables() {
  const co = new Array(8);
  const nco = new Array(8);
  const eo = new Array(12);
  const neo = new Array(12);
  const ep = new Array(12);
  const nep = new Array(12);
  const cp = new Array(8);
  const ncp = new Array(8);

  for (let t = 0; t < N_TWIST; t++) {
    decodeTwist(t, co);
    for (let m = 0; m < 18; m++) {
      const b = m * 8;
      for (let i = 0; i < 8; i++) nco[i] = (co[MCP[b + i]] + MCO[b + i]) % 3;
      twistMove[t * 18 + m] = twistOf(nco);
    }
  }
  for (let f = 0; f < N_FLIP; f++) {
    decodeFlip(f, eo);
    for (let m = 0; m < 18; m++) {
      const b = m * 12;
      for (let i = 0; i < 12; i++) neo[i] = (eo[MEP[b + i]] + MEO[b + i]) % 2;
      flipMove[f * 18 + m] = flipOf(neo);
    }
  }
  for (let s = 0; s < N_SLICE; s++) {
    decodeSlice(s, ep);
    for (let m = 0; m < 18; m++) {
      const b = m * 12;
      for (let i = 0; i < 12; i++) nep[i] = ep[MEP[b + i]];
      sliceMove[s * 18 + m] = sliceOf(nep);
    }
  }
  for (let c = 0; c < N_CORN; c++) {
    decodePerm(c, 8, cp);
    for (let k = 0; k < 10; k++) {
      const b = G1_MOVES[k] * 8;
      for (let i = 0; i < 8; i++) ncp[i] = cp[MCP[b + i]];
      cornerMove[c * 10 + k] = permOf(ncp, 8);
    }
  }
  for (let e = 0; e < N_EDGE; e++) {
    decodePerm(e, 8, ep);
    ep[8] = 8; ep[9] = 9; ep[10] = 10; ep[11] = 11;
    for (let k = 0; k < 10; k++) {
      const b = G1_MOVES[k] * 12;
      for (let i = 0; i < 8; i++) nep[i] = ep[MEP[b + i]];
      edgeMove[e * 10 + k] = permOf(nep, 8);
    }
  }
  for (let s = 0; s < N_SS; s++) {
    const mid = new Array(4);
    decodePerm(s, 4, mid);
    for (let i = 0; i < 8; i++) ep[i] = i;
    for (let i = 0; i < 4; i++) ep[8 + i] = mid[i] + 8;
    for (let k = 0; k < 10; k++) {
      const b = G1_MOVES[k] * 12;
      for (let i = 0; i < 4; i++) nep[i] = ep[MEP[b + 8 + i]] - 8;
      ssMove[s * 10 + k] = permOf(nep, 4);
    }
  }
}

// ---------------------------------------------------------------------------
// Pruning tables, built at run time by breadth-first search from the solved
// state. A table entry is the fewest moves that reach the state, or 255
// when unreachable (never happens for these coordinates); a state's depth
// is an admissible heuristic for the search, because every move changes
// each coordinate by exactly one table step.
//   sliceTwist: (slice, twist), 495 x 2187
//   sliceFlip:  (slice, flip),  495 x 2048
//   sliceCorn:  (sorted slice, corner perm), 24 x 40320
//   sliceEdge:  (sorted slice, U/D edge perm), 24 x 40320
// ---------------------------------------------------------------------------

let prunST;
let prunSF;
let prunSC;
let prunSE;

function buildPrun(na, nb, tableA, tableB, nMoves) {
  const size = na * nb;
  const prun = new Uint8Array(size).fill(255);
  prun[0] = 0;
  const q = new Int32Array(size);
  let qh = 0;
  let qt = 1;
  q[0] = 0;
  while (qh < qt) {
    const s = q[qh++];
    const a = (s / nb) | 0;
    const b = s % nb;
    const d = prun[s] + 1;
    const ab = a * nMoves;
    const bb = b * nMoves;
    for (let m = 0; m < nMoves; m++) {
      const ns = tableA[ab + m] * nb + tableB[bb + m];
      if (prun[ns] === 255) { prun[ns] = d; q[qt++] = ns; }
    }
  }
  return prun;
}

function buildPruningTables() {
  prunST = buildPrun(N_SLICE, N_TWIST, sliceMove, twistMove, 18);
  prunSF = buildPrun(N_SLICE, N_FLIP, sliceMove, flipMove, 18);
  prunSC = buildPrun(N_SS, N_CORN, ssMove, cornerMove, 10);
  prunSE = buildPrun(N_SS, N_EDGE, ssMove, edgeMove, 10);
}

// ---------------------------------------------------------------------------
// Search. Node budgets only: no clock, no randomness, no environment input,
// so the result is a pure function of the cube.
//
// The search runs phase 1 at a fixed depth d1, rising from 0: a
// depth-first search over (twist, flip, slice) that stops exactly at d1,
// and only there, when the cube is in G1, hands over to phase 2. Phase 2
// then searches inside G1 with its own iterative deepening, from its
// pruning lower bound up, while the total stays under the best length
// found so far. The first solution has the smallest phase-1 depth, then
// the smallest phase-2 depth for it; the search goes on for shorter ones
// while the node budget lasts, and keeps the shortest found. (Searching
// the total depth directly instead backfires: the depth-first search
// dives to the bottom first and only reaches G1 with no moves left for
// phase 2.)
// ---------------------------------------------------------------------------

const NODES_MAIN = 8000000;
const NODES_INVERSE = 4000000;

const path1 = new Int8Array(64);
const path2 = new Int8Array(64);
let nodes = { n: 0 };
let nodeLimit = 0;
let cutOff = false;
let startCubie = null;
let solLen2 = 0;
let best = null;
let bestLen = 25;

// Scratch cubie for replaying the phase-1 path when G1 is reached.
const repCp = new Array(8);
const repCo = new Array(8);
const repEp = new Array(12);
const repEo = new Array(12);

function replayPath(d1) {
  for (let i = 0; i < 8; i++) { repCp[i] = startCubie.cp[i]; repCo[i] = startCubie.co[i]; }
  for (let i = 0; i < 12; i++) { repEp[i] = startCubie.ep[i]; repEo[i] = startCubie.eo[i]; }
  for (let d = 0; d < d1; d++) {
    const m = path1[d];
    const b8 = m * 8;
    const b12 = m * 12;
    const ncp = new Array(8);
    const nco = new Array(8);
    const nep = new Array(12);
    const neo = new Array(12);
    for (let i = 0; i < 8; i++) { ncp[i] = repCp[MCP[b8 + i]]; nco[i] = (repCo[MCP[b8 + i]] + MCO[b8 + i]) % 3; }
    for (let i = 0; i < 12; i++) { nep[i] = repEp[MEP[b12 + i]]; neo[i] = (repEo[MEP[b12 + i]] + MEO[b12 + i]) % 2; }
    for (let i = 0; i < 8; i++) { repCp[i] = ncp[i]; repCo[i] = nco[i]; }
    for (let i = 0; i < 12; i++) { repEp[i] = nep[i]; repEo[i] = neo[i]; }
  }
}

function phase2DFS(cp, ep, ss, depth, limit, lastFace) {
  if (nodes.n >= nodeLimit) { cutOff = true; return false; }
  nodes.n++;
  const pa = prunSC[ss * N_CORN + cp];
  const pb = prunSE[ss * N_CORN + ep];
  const h = pa > pb ? pa : pb;
  if (depth + h > limit) return false;
  if (h === 0) { solLen2 = depth; return true; }
  if (depth >= limit) return false;
  const next = NEXT2[lastFace];
  for (let i = 0; i < next.length; i++) {
    const k = next[i];
    const m = G1_MOVES[k];
    path2[depth] = m;
    if (phase2DFS(cornerMove[cp * 10 + k], edgeMove[ep * 10 + k], ssMove[ss * 10 + k], depth + 1, limit, MOVE_FACE[m])) return true;
    if (cutOff) return false;
  }
  return false;
}

// Try phase 2 from the G1 position reached after the phase-1 path of
// length d1, with phase-2 depths rising from its lower bound. On success
// records the combined solution in `best` and shortens `bestLen`.
function startPhase2(d1) {
  replayPath(d1);
  const cp = permOf(repCp, 8);
  const ep = permOf(repEp, 8);
  const mid = new Array(4);
  for (let i = 0; i < 4; i++) mid[i] = repEp[8 + i] - 8;
  const ss = permOf(mid, 4);
  const pa = prunSC[ss * N_CORN + cp];
  const pb = prunSE[ss * N_CORN + ep];
  const h2 = pa > pb ? pa : pb;
  const lastF = d1 === 0 ? 6 : MOVE_FACE[path1[d1 - 1]];
  for (let d2 = h2; d1 + d2 < bestLen; d2++) {
    if (phase2DFS(cp, ep, ss, 0, d2, lastF)) {
      const total = d1 + solLen2;
      const sol = new Array(total);
      for (let i = 0; i < d1; i++) sol[i] = path1[i];
      for (let i = 0; i < solLen2; i++) sol[d1 + i] = path2[i];
      best = sol;
      bestLen = total;
      return;
    }
    if (cutOff) return;
  }
}

function phase1DFS(twist, flip, slice, depth, togo, lastFace) {
  if (nodes.n >= nodeLimit) { cutOff = true; return; }
  nodes.n++;
  if (togo === 0) {
    if (twist === 0 && flip === 0 && slice === 0) {
      // In G1. Skip when the last phase-1 move was itself a G1 move: the
      // same position was already offered to phase 2 one depth earlier.
      if (depth === 0 || !IN_G1[path1[depth - 1]]) startPhase2(depth);
    }
    return;
  }
  const pa = prunST[slice * N_TWIST + twist];
  const pb = prunSF[slice * N_FLIP + flip];
  const h = pa > pb ? pa : pb;
  if (h > togo) return;
  const next = NEXT1[lastFace];
  for (let i = 0; i < next.length; i++) {
    const m = next[i];
    path1[depth] = m;
    phase1DFS(twistMove[twist * 18 + m], flipMove[flip * 18 + m], sliceMove[slice * 18 + m], depth + 1, togo - 1, MOVE_FACE[m]);
    if (cutOff) return;
  }
}

// Solve one direction: phase-1 depth rising from 0, phase 2 at each G1
// position it reaches, keeping the shortest solution found within the
// node budget. Returns the move list or null.
function solveDirection(start, totalBudget) {
  startCubie = start;
  nodes.n = 0;
  nodeLimit = totalBudget;
  cutOff = false;
  best = null;
  bestLen = 25;
  const twist = twistOf(start.co);
  const flip = flipOf(start.eo);
  const slice = sliceOf(start.ep);
  for (let d1 = 0; d1 < bestLen; d1++) {
    if (nodes.n >= totalBudget) break;
    phase1DFS(twist, flip, slice, 0, d1, 6);
    if (cutOff) break;
  }
  return best;
}

function solveCube(cubie) {
  let bestSol = solveDirection(cubie, NODES_MAIN);
  const alt = solveDirection(invertCubie(cubie), NODES_INVERSE);
  if (alt) {
    const inv = invertMoves(alt);
    if (!bestSol || inv.length < bestSol.length) bestSol = inv;
  }
  return bestSol ?? [];
}

// ---------------------------------------------------------------------------
// Driver: one run over the whole set.
// ---------------------------------------------------------------------------

const INPUT_DIR = process.env.MAKEFUN_INPUT_DIR ?? '/input';
const OUTPUT_DIR = process.env.MAKEFUN_OUTPUT_DIR ?? '/output';

buildMoveTables();
buildPruningTables();
for (const id of readdirSync(INPUT_DIR).sort()) {
  const s = readFileSync(join(INPUT_DIR, id, 'cube.txt'), 'utf8').trim();
  const cubie = fromFacelets(s);
  if (cubie === null) throw new Error(`${id}/cube.txt names no cube`);
  const moves = solveCube(cubie);
  mkdirSync(join(OUTPUT_DIR, id), { recursive: true });
  writeFileSync(join(OUTPUT_DIR, id, 'solution.txt'), moves.map((m) => MOVE_NAME[m]).join(' ') + '\n');
}
