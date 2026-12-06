// Rubik's Cube solver core, compiled to WebAssembly with AssemblyScript.
//
// A two-phase solver (Kociemba's idea) written from scratch for the
// make.fun "Build the best Rubik's Cube solver, 6 December 2026" bounty.
// The whole search runs inside WASM: cubie coordinates, pruning tables
// built at start-up, phase-1 depth-first search that collects G1 leaves
// into a pool, phase-2 finishes from the pooled leaves, six
// configurations of the cube (three axes, each inverted or not), and a
// beam of short premove tails. All effort is bounded by node counts, so
// two runs are byte-identical: no clock reads, no randomness.
//
// ABI (the JS driver holds the WebAssembly.Memory this module imports):
//   init()            build every move and pruning table
//   scratchPtr()      address of a 512-byte scratch area: the driver writes
//                     the 54 facelet bytes at offset 0, then calls
//                     solveCube(budget); on return the solution is move
//                     indices (0..17) at offset 64 and the return value is
//                     its length (0 when nothing was found)
//   totalNodes()      cumulative search nodes spent so far (for budgeting)
//   lastNodes()       nodes spent by the most recent solveCube call
//
// Move numbering: move = face * 3 + power, face 0..5 = U R F D L B,
// power 0 = clockwise quarter turn, 1 = half turn, 2 = counter-clockwise.
// Coordinates: twist 0..2186, flip 0..2047, slice 0..494 (colex rank of the
// four middle-slice edge positions), corner perm 0..40319, U/D edge perm
// 0..40319, slice perm 0..23.

// ------------------------------------------------------------------ moves --
// The six quarter turns as cubie permutations (Kociemba's numbering:
// corners URF UFL ULB UBR DFR DLF DBL DRB, edges UR UF UL UB DR DF DL DB
// FR FL BL BR). new_cp[i] = cp[cpMove[i]], new_co[i] = (co[cpMove[i]] +
// coMove[i]) % 3, and the same pattern for edges with % 2.
const Q_CP: StaticArray<u8> = [
  3, 0, 1, 2, 4, 5, 6, 7, // U
  4, 1, 2, 0, 7, 5, 6, 3, // R
  1, 5, 2, 3, 0, 4, 6, 7, // F
  0, 1, 2, 3, 5, 6, 7, 4, // D
  0, 2, 6, 3, 4, 1, 5, 7, // L
  0, 1, 3, 7, 4, 5, 2, 6, // B
];
const Q_CO: StaticArray<u8> = [
  0, 0, 0, 0, 0, 0, 0, 0, // U
  2, 0, 0, 1, 1, 0, 0, 2, // R
  1, 2, 0, 0, 2, 1, 0, 0, // F
  0, 0, 0, 0, 0, 0, 0, 0, // D
  0, 1, 2, 0, 0, 2, 1, 0, // L
  0, 0, 1, 2, 0, 0, 2, 1, // B
];
const Q_EP: StaticArray<u8> = [
  3, 0, 1, 2, 4, 5, 6, 7, 8, 9, 10, 11, // U
  8, 1, 2, 3, 11, 5, 6, 7, 4, 9, 10, 0, // R
  0, 9, 2, 3, 4, 8, 6, 7, 1, 5, 10, 11, // F
  0, 1, 2, 3, 5, 6, 7, 4, 8, 9, 10, 11, // D
  0, 1, 10, 3, 4, 5, 9, 7, 8, 2, 6, 11, // L
  0, 1, 2, 11, 4, 5, 6, 10, 8, 9, 3, 7, // B
];
const Q_EO: StaticArray<u8> = [
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, // U
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, // R
  0, 1, 0, 0, 0, 1, 0, 0, 1, 1, 0, 0, // F
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, // D
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, // L
  0, 0, 0, 1, 0, 0, 0, 1, 0, 0, 1, 1, // B
];

const FACE_OF: StaticArray<u8> = [0, 0, 0, 1, 1, 1, 2, 2, 2, 3, 3, 3, 4, 4, 4, 5, 5, 5];
// The ten phase-2 moves (subgroup G1): U U2 U' D D2 D' R2 L2 F2 B2.
const G1: StaticArray<u8> = [0, 1, 2, 9, 10, 11, 4, 13, 7, 16];
const IS_G1: StaticArray<u8> = [1, 1, 1, 0, 1, 0, 0, 1, 0, 1, 1, 1, 0, 1, 0, 0, 1, 0];

// Moves allowed after a move on face pf (index pf + 1; index 0 is the
// start): never the same face twice, and of an opposite-face pair only in
// increasing face order, so every move sequence is generated once.
const OPP: StaticArray<i32> = [3, 4, 5, 0, 1, 2];
let MOVES_AFTER: Uint8Array = new Uint8Array(0); // 7 lists, 16 entries each
let MOVES_AFTER_LEN: Uint8Array = new Uint8Array(0);
let G1_AFTER: Uint8Array = new Uint8Array(0); // indices into G1, 7 lists
let G1_AFTER_LEN: Uint8Array = new Uint8Array(0);

function buildMoveLists(): void {
  MOVES_AFTER = new Uint8Array(7 * 16);
  MOVES_AFTER_LEN = new Uint8Array(7);
  G1_AFTER = new Uint8Array(7 * 10);
  G1_AFTER_LEN = new Uint8Array(7);
  for (let pf: i32 = -1; pf < 6; pf++) {
    const row: i32 = pf + 1;
    let n: i32 = 0;
    for (let m: i32 = 0; m < 18; m++) {
      const f: i32 = FACE_OF[m];
      if (f == pf) continue;
      if (pf >= 0 && f == OPP[pf] && f < pf) continue;
      MOVES_AFTER[row * 16 + n] = <u8>m;
      n++;
    }
    MOVES_AFTER_LEN[row] = <u8>n;
    let g: i32 = 0;
    for (let k: i32 = 0; k < 10; k++) {
      const f: i32 = FACE_OF[G1[k]];
      if (f == pf) continue;
      if (pf >= 0 && f == OPP[pf] && f < pf) continue;
      G1_AFTER[row * 10 + g] = <u8>k;
      g++;
    }
    G1_AFTER_LEN[row] = <u8>g;
  }
}

// The 18 moves as cubie tables, flat: MV_CP[m * 8 + i] etc.
let MV_CP: Uint8Array = new Uint8Array(0);
let MV_CO: Uint8Array = new Uint8Array(0);
let MV_EP: Uint8Array = new Uint8Array(0);
let MV_EO: Uint8Array = new Uint8Array(0);

// Scratch cubie arrays reused while building tables (single-threaded).
const S_CP: Uint8Array = new Uint8Array(8);
const S_CO: Uint8Array = new Uint8Array(8);
const S_EP: Uint8Array = new Uint8Array(12);
const S_EO: Uint8Array = new Uint8Array(12);
const T_CP: Uint8Array = new Uint8Array(8);
const T_CO: Uint8Array = new Uint8Array(8);
const T_EP: Uint8Array = new Uint8Array(12);
const T_EO: Uint8Array = new Uint8Array(12);

function buildMoveCubies(): void {
  MV_CP = new Uint8Array(18 * 8);
  MV_CO = new Uint8Array(18 * 8);
  MV_EP = new Uint8Array(18 * 12);
  MV_EO = new Uint8Array(18 * 12);
  for (let face: i32 = 0; face < 6; face++) {
    // start from the identity, apply the quarter turn (power + 1) times
    for (let i: i32 = 0; i < 8; i++) { S_CP[i] = <u8>i; S_CO[i] = 0; }
    for (let i: i32 = 0; i < 12; i++) { S_EP[i] = <u8>i; S_EO[i] = 0; }
    for (let power: i32 = 0; power < 3; power++) {
      const qb: i32 = face * 8;
      const qe: i32 = face * 12;
      for (let i: i32 = 0; i < 8; i++) {
        const f: i32 = Q_CP[qb + i];
        T_CP[i] = S_CP[f];
        T_CO[i] = <u8>((S_CO[f] + Q_CO[qb + i]) % 3);
      }
      for (let i: i32 = 0; i < 12; i++) {
        const f: i32 = Q_EP[qe + i];
        T_EP[i] = S_EP[f];
        T_EO[i] = <u8>((S_EO[f] + Q_EO[qe + i]) % 2);
      }
      for (let i: i32 = 0; i < 8; i++) { S_CP[i] = T_CP[i]; S_CO[i] = T_CO[i]; }
      for (let i: i32 = 0; i < 12; i++) { S_EP[i] = T_EP[i]; S_EO[i] = T_EO[i]; }
      const m: i32 = face * 3 + power;
      for (let i: i32 = 0; i < 8; i++) { MV_CP[m * 8 + i] = S_CP[i]; MV_CO[m * 8 + i] = S_CO[i]; }
      for (let i: i32 = 0; i < 12; i++) { MV_EP[m * 12 + i] = S_EP[i]; MV_EO[m * 12 + i] = S_EO[i]; }
    }
  }
}

// -------------------------------------------------------------- coordinates --
const FACT: StaticArray<i32> = [1, 1, 2, 6, 24, 120, 720, 5040, 40320];
const BINOM: StaticArray<i32> = [
  1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  1, 2, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  1, 3, 3, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  1, 4, 6, 4, 1, 0, 0, 0, 0, 0, 0, 0, 0,
  1, 5, 10, 10, 5, 1, 0, 0, 0, 0, 0, 0, 0,
  1, 6, 15, 20, 15, 6, 1, 0, 0, 0, 0, 0, 0,
  1, 7, 21, 35, 35, 21, 7, 1, 0, 0, 0, 0, 0,
  1, 8, 28, 56, 70, 56, 28, 8, 1, 0, 0, 0, 0,
  1, 9, 36, 84, 126, 126, 84, 36, 9, 1, 0, 0, 0,
  1, 10, 45, 120, 210, 252, 210, 120, 45, 10, 1, 0, 0,
  1, 11, 55, 165, 330, 462, 462, 330, 165, 55, 11, 1, 0,
  1, 12, 66, 220, 495, 792, 924, 792, 495, 220, 66, 12, 1,
];
function binom(n: i32, k: i32): i32 {
  if (k < 0 || k > n) return 0;
  return BINOM[n * 13 + k];
}
const SLICE_GOAL: i32 = 494; // colex rank of slice positions {8,9,10,11}

function twistOf(co: Uint8Array): i32 {
  let t: i32 = 0;
  for (let i: i32 = 0; i < 7; i++) t = t * 3 + unchecked(co[i]);
  return t;
}
function flipOf(eo: Uint8Array): i32 {
  let f: i32 = 0;
  for (let i: i32 = 0; i < 11; i++) f = f * 2 + unchecked(eo[i]);
  return f;
}
function sliceOf(ep: Uint8Array): i32 {
  let rank: i32 = 0;
  let seen: i32 = 0;
  for (let i: i32 = 0; i < 12; i++) {
    if (unchecked(ep[i]) >= 8) { seen++; rank += binom(i, seen); }
  }
  return rank;
}
function permRank8(p: Uint8Array): i32 {
  let c: i32 = 0;
  for (let i: i32 = 0; i < 7; i++) {
    let cnt: i32 = 0;
    for (let j: i32 = i + 1; j < 8; j++) if (unchecked(p[j]) < unchecked(p[i])) cnt++;
    c += cnt * unchecked(FACT[7 - i]);
  }
  return c;
}
function permRank4(p: Uint8Array): i32 {
  let c: i32 = 0;
  for (let i: i32 = 0; i < 3; i++) {
    let cnt: i32 = 0;
    for (let j: i32 = i + 1; j < 4; j++) if (unchecked(p[j]) < unchecked(p[i])) cnt++;
    c += cnt * unchecked(FACT[3 - i]);
  }
  return c;
}
// Unrank a permutation of 0..n-1 into out[0..n-1] (uses the REST scratch).
const REST: Uint8Array = new Uint8Array(12);
function permUnrank(c: i32, n: i32, out: Uint8Array): void {
  for (let i: i32 = 0; i < n; i++) unchecked(REST[i] = <u8>i);
  let r: i32 = c;
  for (let i: i32 = 0; i < n; i++) {
    const f: i32 = unchecked(FACT[n - 1 - i]);
    const k: i32 = (r / f) | 0;
    r -= k * f;
    unchecked(out[i] = unchecked(REST[k]));
    for (let j: i32 = k; j < n - 1 - i; j++) unchecked(REST[j] = unchecked(REST[j + 1]));
  }
}
function sliceUnrank(rank: i32, out: Uint8Array): void {
  let r: i32 = rank;
  for (let j: i32 = 4; j >= 1; j--) {
    let p: i32 = j - 1;
    while (binom(p + 1, j) <= r) p++;
    out[j - 1] = <u8>p;
    r -= binom(p, j);
  }
}

// ------------------------------------------------------------ move tables ---
let TW_MOVE: Uint16Array = new Uint16Array(0); // [2187 * 18]
let FL_MOVE: Uint16Array = new Uint16Array(0); // [2048 * 18]
let SL_MOVE: Uint16Array = new Uint16Array(0); // [495 * 18]
let CN_MOVE: Uint16Array = new Uint16Array(0); // corner perm, [40320 * 18]
let ED10: Uint16Array = new Uint16Array(0); // U/D edge perm, G1 moves, [40320 * 10]
let SP10: Uint8Array = new Uint8Array(0);   // slice perm, G1 moves, [24 * 10]
// Move index -> index into the ten G1 moves, or -1 (built at init).
const G1_INDEX: Int8Array = new Int8Array(18);

function buildCoordTables(): void {
  TW_MOVE = new Uint16Array(2187 * 18);
  FL_MOVE = new Uint16Array(2048 * 18);
  SL_MOVE = new Uint16Array(495 * 18);
  CN_MOVE = new Uint16Array(40320 * 18);
  ED10 = new Uint16Array(40320 * 10);
  SP10 = new Uint8Array(24 * 10);
  for (let i: i32 = 0; i < 18; i++) G1_INDEX[i] = -1;
  for (let k: i32 = 0; k < 10; k++) G1_INDEX[G1[k]] = <i8>k;

  // Twist: decode the orientation, apply each move, re-encode.
  for (let t: i32 = 0; t < 2187; t++) {
    let x: i32 = t;
    let sum: i32 = 0;
    for (let i: i32 = 6; i >= 0; i--) { S_CO[i] = <u8>(x % 3); sum += S_CO[i]; x = (x / 3) | 0; }
    S_CO[7] = <u8>((3 - (sum % 3)) % 3);
    for (let i: i32 = 0; i < 8; i++) S_CP[i] = <u8>i;
    for (let m: i32 = 0; m < 18; m++) {
      const mb: i32 = m * 8;
      for (let i: i32 = 0; i < 8; i++) {
        const f: i32 = MV_CP[mb + i];
        T_CO[i] = <u8>((S_CO[f] + MV_CO[mb + i]) % 3);
      }
      TW_MOVE[t * 18 + m] = <u16>twistOf(T_CO);
    }
  }
  // Flip: same pattern for edge orientations.
  for (let f: i32 = 0; f < 2048; f++) {
    let sum: i32 = 0;
    for (let i: i32 = 0; i < 11; i++) { S_EO[i] = <u8>((f >> (10 - i)) & 1); sum += S_EO[i]; }
    S_EO[11] = <u8>(sum % 2);
    for (let i: i32 = 0; i < 12; i++) S_EP[i] = <u8>i;
    for (let m: i32 = 0; m < 18; m++) {
      const mb: i32 = m * 12;
      for (let i: i32 = 0; i < 12; i++) {
        const g: i32 = MV_EP[mb + i];
        T_EO[i] = <u8>((S_EO[g] + MV_EO[mb + i]) % 2);
      }
      FL_MOVE[f * 18 + m] = <u16>flipOf(T_EO);
    }
  }
  // Slice: which positions hold the four middle-slice edges.
  const POS: Uint8Array = new Uint8Array(4);
  const IS_SL: Uint8Array = new Uint8Array(12);
  for (let s: i32 = 0; s < 495; s++) {
    sliceUnrank(s, POS);
    for (let i: i32 = 0; i < 12; i++) IS_SL[i] = 0;
    for (let j: i32 = 0; j < 4; j++) IS_SL[POS[j]] = 1;
    for (let m: i32 = 0; m < 18; m++) {
      const mb: i32 = m * 12;
      for (let i: i32 = 0; i < 12; i++) S_EP[i] = IS_SL[MV_EP[mb + i]] ? 8 : 0;
      SL_MOVE[s * 18 + m] = <u16>sliceOf(S_EP);
    }
  }
  // Corner / edge permutation tables, built from the six quarter turns and
  // then composed: move (face, power) is the quarter turn applied power+1
  // times, so one table per quarter turn plus lookups gives all 18 moves.
  const CN_Q: Uint16Array = new Uint16Array(6 * 40320);
  for (let c: i32 = 0; c < 40320; c++) {
    permUnrank(c, 8, S_CP);
    for (let face: i32 = 0; face < 6; face++) {
      const mb: i32 = face * 3 * 8; // quarter turn = move face*3+0
      for (let i: i32 = 0; i < 8; i++) T_CP[i] = S_CP[MV_CP[mb + i]];
      CN_Q[face * 40320 + c] = <u16>permRank8(T_CP);
    }
  }
  for (let c: i32 = 0; c < 40320; c++) {
    for (let face: i32 = 0; face < 6; face++) {
      let x: i32 = c;
      for (let power: i32 = 0; power < 3; power++) {
        x = CN_Q[face * 40320 + x];
        CN_MOVE[c * 18 + face * 3 + power] = <u16>x;
      }
    }
  }
  // Phase-2 edge tables, for the ten G1 moves only: the (U/D edge perm,
  // slice perm) coordinates are only closed under G1 moves, so they are
  // built from representatives that are already in G1 (slice edges in the
  // slice, U/D edges in the U/D positions).
  for (let e: i32 = 0; e < 40320; e++) {
    permUnrank(e, 8, S_EP);
    for (let i: i32 = 8; i < 12; i++) S_EP[i] = <u8>i;
    for (let k: i32 = 0; k < 10; k++) {
      const mb: i32 = G1[k] * 12;
      for (let i: i32 = 0; i < 12; i++) T_EP[i] = S_EP[MV_EP[mb + i]];
      ED10[e * 10 + k] = <u16>permRank8(T_EP);
    }
  }
  for (let sp: i32 = 0; sp < 24; sp++) {
    permUnrank(sp, 4, S_EP);
    for (let i: i32 = 0; i < 8; i++) T_EP[i] = <u8>i;
    for (let i: i32 = 0; i < 4; i++) T_EP[8 + i] = <u8>(S_EP[i] + 8);
    for (let k: i32 = 0; k < 10; k++) {
      const mb: i32 = G1[k] * 12;
      for (let i: i32 = 0; i < 12; i++) S_EP[i] = T_EP[MV_EP[mb + i]];
      const p4: Uint8Array = new Uint8Array(4);
      for (let i: i32 = 0; i < 4; i++) p4[i] = <u8>(S_EP[8 + i] - 8);
      SP10[sp * 10 + k] = <u8>permRank4(p4);
    }
  }
}

// ---------------------------------------------------------- pruning tables --
// Distance-to-goal tables, built once by breadth-first search. Phase 1:
// (twist, slice), (flip, slice) and (twist, flip). Phase 2: (corner perm,
// slice perm) and (edge perm, slice perm). A single queue is reused.
let P_TS: Uint8Array = new Uint8Array(0); // [2187 * 495]
let P_FS: Uint8Array = new Uint8Array(0); // [2048 * 495]
let P_TF: Uint8Array = new Uint8Array(0); // [2187 * 2048]
let P_CS: Uint8Array = new Uint8Array(0); // [40320 * 24]
let P_ES: Uint8Array = new Uint8Array(0); // [40320 * 24]
let QUEUE: Int32Array = new Int32Array(0);

function buildPruneTables(): void {
  P_TS = new Uint8Array(2187 * 495);
  P_FS = new Uint8Array(2048 * 495);
  P_TF = new Uint8Array(2187 * 2048);
  P_CS = new Uint8Array(40320 * 24);
  P_ES = new Uint8Array(40320 * 24);
  QUEUE = new Int32Array(2187 * 2048);
  let head: i32 = 0;
  let tail: i32 = 0;

  // (twist, slice): goal is twist 0, slice SLICE_GOAL.
  P_TS.fill(255);
  P_TS[SLICE_GOAL] = 0;
  QUEUE[0] = SLICE_GOAL;
  head = 0; tail = 1;
  while (head < tail) {
    const cur: i32 = unchecked(QUEUE[head++]);
    const tw: i32 = (cur / 495) | 0;
    const sl: i32 = cur % 495;
    const d: i32 = unchecked(P_TS[cur]) + 1;
    const tb: i32 = tw * 18;
    const sb: i32 = sl * 18;
    for (let m: i32 = 0; m < 18; m++) {
      const nxt: i32 = (<i32>unchecked(TW_MOVE[tb + m])) * 495 + <i32>unchecked(SL_MOVE[sb + m]);
      if (unchecked(P_TS[nxt]) == 255) { unchecked(P_TS[nxt] = <u8>d); unchecked(QUEUE[tail++] = nxt); }
    }
  }
  // (flip, slice).
  P_FS.fill(255);
  P_FS[SLICE_GOAL] = 0;
  QUEUE[0] = SLICE_GOAL;
  head = 0; tail = 1;
  while (head < tail) {
    const cur: i32 = unchecked(QUEUE[head++]);
    const fl: i32 = (cur / 495) | 0;
    const sl: i32 = cur % 495;
    const d: i32 = unchecked(P_FS[cur]) + 1;
    const fb: i32 = fl * 18;
    const sb: i32 = sl * 18;
    for (let m: i32 = 0; m < 18; m++) {
      const nxt: i32 = (<i32>unchecked(FL_MOVE[fb + m])) * 495 + <i32>unchecked(SL_MOVE[sb + m]);
      if (unchecked(P_FS[nxt]) == 255) { unchecked(P_FS[nxt] = <u8>d); unchecked(QUEUE[tail++] = nxt); }
    }
  }
  // (twist, flip), ignoring the slice.
  P_TF.fill(255);
  P_TF[0] = 0;
  QUEUE[0] = 0;
  head = 0; tail = 1;
  while (head < tail) {
    const cur: i32 = unchecked(QUEUE[head++]);
    const tw: i32 = (cur / 2048) | 0;
    const fl: i32 = cur % 2048;
    const d: i32 = unchecked(P_TF[cur]) + 1;
    const tb: i32 = tw * 18;
    const fb: i32 = fl * 18;
    for (let m: i32 = 0; m < 18; m++) {
      const nxt: i32 = (<i32>unchecked(TW_MOVE[tb + m])) * 2048 + <i32>unchecked(FL_MOVE[fb + m]);
      if (unchecked(P_TF[nxt]) == 255) { unchecked(P_TF[nxt] = <u8>d); unchecked(QUEUE[tail++] = nxt); }
    }
  }
  // (corner perm, slice perm), phase 2 moves only.
  P_CS.fill(255);
  P_CS[0] = 0;
  QUEUE[0] = 0;
  head = 0; tail = 1;
  while (head < tail) {
    const cur: i32 = unchecked(QUEUE[head++]);
    const cn: i32 = (cur / 24) | 0;
    const sp: i32 = cur % 24;
    const d: i32 = unchecked(P_CS[cur]) + 1;
    const cb: i32 = cn * 18;
    for (let k: i32 = 0; k < 10; k++) {
      const mv: i32 = unchecked(G1[k]);
      const nxt: i32 = (<i32>unchecked(CN_MOVE[cb + mv])) * 24 + <i32>unchecked(SP10[sp * 10 + k]);
      if (unchecked(P_CS[nxt]) == 255) { unchecked(P_CS[nxt] = <u8>d); unchecked(QUEUE[tail++] = nxt); }
    }
  }
  // (edge perm, slice perm), phase 2 moves only.
  P_ES.fill(255);
  P_ES[0] = 0;
  QUEUE[0] = 0;
  head = 0; tail = 1;
  while (head < tail) {
    const cur: i32 = unchecked(QUEUE[head++]);
    const ed: i32 = (cur / 24) | 0;
    const sp: i32 = cur % 24;
    const d: i32 = unchecked(P_ES[cur]) + 1;
    for (let k: i32 = 0; k < 10; k++) {
      const nxt: i32 = (<i32>unchecked(ED10[ed * 10 + k])) * 24 + <i32>unchecked(SP10[sp * 10 + k]);
      if (unchecked(P_ES[nxt]) == 255) { unchecked(P_ES[nxt] = <u8>d); unchecked(QUEUE[tail++] = nxt); }
    }
  }
}

// ------------------------------------------------------- facelet handling --
// Facelet layout of the 54-letter string (faces U, R, F, D, L, B, nine
// stickers each, row by row as seen from outside). Which facelets belong
// to each corner and edge position, and the colours of each cubie.
const CORNER_FACELET: StaticArray<i32> = [
  8, 9, 20, 6, 18, 38, 0, 36, 47, 2, 45, 11,
  29, 26, 15, 27, 44, 24, 33, 53, 42, 35, 17, 51,
];
const EDGE_FACELET: StaticArray<i32> = [
  5, 10, 7, 19, 3, 37, 1, 46, 32, 16, 28, 25,
  30, 43, 34, 52, 23, 12, 21, 41, 50, 39, 48, 14,
];
const CORNER_COLOR: StaticArray<u8> = [
  0, 1, 2, 0, 2, 4, 0, 4, 5, 0, 5, 1,
  3, 2, 1, 3, 4, 2, 3, 5, 4, 3, 1, 5,
];
const EDGE_COLOR: StaticArray<u8> = [
  0, 1, 0, 2, 0, 4, 0, 5, 3, 1, 3, 2,
  3, 4, 3, 5, 2, 1, 2, 4, 5, 4, 5, 1,
];
// CORNER_COLOR as face letters: URF UFL ULB UBR DFR DLF DBL DRB, encoded
// with U=0 R=1 F=2 D=3 L=4 B=5. EDGE_COLOR: UR UF UL UB DR DF DL DB FR FL
// BL BR in the same encoding.

// The cube's current state, kept as cubies in module globals.
const C_CP: Uint8Array = new Uint8Array(8);
const C_CO: Uint8Array = new Uint8Array(8);
const C_EP: Uint8Array = new Uint8Array(12);
const C_EO: Uint8Array = new Uint8Array(12);

// Parse the 54 facelet bytes at the scratch area into the C_* cubie state.
function parseFacelets(base: usize): void {
  for (let i: i32 = 0; i < 8; i++) {
    let ori: i32 = 0;
    while (ori < 3) {
      const ch: i32 = load<u8>(base + <usize>CORNER_FACELET[i * 3 + ori]);
      if (ch == 85 || ch == 68) break; // 'U' or 'D'
      ori++;
    }
    const c0: i32 = load<u8>(base + <usize>CORNER_FACELET[i * 3 + ori]) - 65;
    const c1: i32 = load<u8>(base + <usize>CORNER_FACELET[i * 3 + ((ori + 1) % 3)]) - 65;
    const c2: i32 = load<u8>(base + <usize>CORNER_FACELET[i * 3 + ((ori + 2) % 3)]) - 65;
    // Face letters are A..F only in the encoded form below; map the ASCII
    // letter to its face index 0..5 (U R F D L B).
    const f0: i32 = faceIndex(c0);
    const f1: i32 = faceIndex(c1);
    const f2: i32 = faceIndex(c2);
    let j: i32 = 0;
    while (j < 8) {
      if (CORNER_COLOR[j * 3] == f0 && CORNER_COLOR[j * 3 + 1] == f1 && CORNER_COLOR[j * 3 + 2] == f2) break;
      j++;
    }
    C_CP[i] = <u8>j;
    C_CO[i] = <u8>ori;
  }
  for (let i: i32 = 0; i < 12; i++) {
    const a: i32 = faceIndex(load<u8>(base + <usize>EDGE_FACELET[i * 2]) - 65);
    const b: i32 = faceIndex(load<u8>(base + <usize>EDGE_FACELET[i * 2 + 1]) - 65);
    let j: i32 = 0;
    let o: i32 = 0;
    while (j < 12 && (EDGE_COLOR[j * 2] != a || EDGE_COLOR[j * 2 + 1] != b)) j++;
    if (j == 12) {
      j = 0;
      while (EDGE_COLOR[j * 2] != b || EDGE_COLOR[j * 2 + 1] != a) j++;
      o = 1;
    }
    C_EP[i] = <u8>j;
    C_EO[i] = <u8>o;
  }
}
// ASCII letter ('U'=85 'R'=82 'F'=70 'D'=68 'L'=76 'B'=66) minus 'A' (65)
// maps to a face index 0..5 in U R F D L B order.
function faceIndex(code: i32): i32 {
  if (code == 20) return 0; // 'U' - 'A' = 20
  if (code == 17) return 1; // 'R'
  if (code == 5) return 2;  // 'F'
  if (code == 3) return 3;  // 'D'
  if (code == 11) return 4; // 'L'
  return 5;                 // 'B'
}

function invertCubies(): void {
  for (let i: i32 = 0; i < 8; i++) {
    T_CP[C_CP[i]] = <u8>i;
    T_CO[C_CP[i]] = <u8>((3 - C_CO[i]) % 3);
  }
  for (let i: i32 = 0; i < 12; i++) {
    T_EP[C_EP[i]] = <u8>i;
    T_EO[C_EP[i]] = C_EO[i];
  }
  for (let i: i32 = 0; i < 8; i++) { C_CP[i] = T_CP[i]; C_CO[i] = T_CO[i]; }
  for (let i: i32 = 0; i < 12; i++) { C_EP[i] = T_EP[i]; C_EO[i] = T_EO[i]; }
}

// Apply one move to the C_* cubie state.
function applyMoveToState(m: i32): void {
  const cb: i32 = m * 8;
  const eb: i32 = m * 12;
  for (let i: i32 = 0; i < 8; i++) {
    const f: i32 = MV_CP[cb + i];
    T_CP[i] = C_CP[f];
    T_CO[i] = <u8>((C_CO[f] + MV_CO[cb + i]) % 3);
  }
  for (let i: i32 = 0; i < 12; i++) {
    const f: i32 = MV_EP[eb + i];
    T_EP[i] = C_EP[f];
    T_EO[i] = <u8>((C_EO[f] + MV_EO[eb + i]) % 2);
  }
  for (let i: i32 = 0; i < 8; i++) { C_CP[i] = T_CP[i]; C_CO[i] = T_CO[i]; }
  for (let i: i32 = 0; i < 12; i++) { C_EP[i] = T_EP[i]; C_EO[i] = T_EO[i]; }
}

// ------------------------------------------------------------ rotations ----
// Geometry of the 54 facelets: each has a cubie-grid position and an
// outward normal, following the net of the cube definition.
const GEOM_POS: Int8Array = new Int8Array(54 * 3);
const GEOM_NORM: Int8Array = new Int8Array(54 * 3);
const GEOM_KEY: Int8Array = new Int8Array(27 * 6); // (pos, normal) -> index
const FACE_NORM: StaticArray<i32> = [0, 1, 0, 1, 0, 0, 0, 0, 1, 0, -1, 0, -1, 0, 0, 0, 0, -1];
const FACE_BYTE: StaticArray<u8> = [85, 82, 70, 68, 76, 66]; // U R F D L B

function normalFace(nx: i32, ny: i32, nz: i32): i32 {
  if (ny == 1) return 0;
  if (ny == -1) return 3;
  if (nx == 1) return 1;
  if (nx == -1) return 4;
  if (nz == 1) return 2;
  return 5;
}

function buildGeometry(): void {
  for (let idx: i32 = 0; idx < 54; idx++) {
    const face: i32 = (idx / 9) | 0;
    const r: i32 = ((idx % 9) / 3) | 0;
    const c: i32 = idx % 3;
    let px: i32 = 0, py: i32 = 0, pz: i32 = 0;
    if (face == 0) { px = c - 1; py = 1; pz = r - 1; }
    else if (face == 1) { px = 1; py = 1 - r; pz = 1 - c; }
    else if (face == 2) { px = c - 1; py = 1 - r; pz = 1; }
    else if (face == 3) { px = c - 1; py = -1; pz = 1 - r; }
    else if (face == 4) { px = -1; py = 1 - r; pz = c - 1; }
    else { px = 1 - c; py = 1 - r; pz = -1; }
    GEOM_POS[idx * 3] = <i8>px;
    GEOM_POS[idx * 3 + 1] = <i8>py;
    GEOM_POS[idx * 3 + 2] = <i8>pz;
    GEOM_NORM[idx * 3] = <i8>FACE_NORM[face * 3];
    GEOM_NORM[idx * 3 + 1] = <i8>FACE_NORM[face * 3 + 1];
    GEOM_NORM[idx * 3 + 2] = <i8>FACE_NORM[face * 3 + 2];
  }
  for (let i: i32 = 0; i < 27 * 6; i++) GEOM_KEY[i] = -1;
  for (let idx: i32 = 0; idx < 54; idx++) {
    const px: i32 = GEOM_POS[idx * 3];
    const py: i32 = GEOM_POS[idx * 3 + 1];
    const pz: i32 = GEOM_POS[idx * 3 + 2];
    const nf: i32 = normalFace(GEOM_NORM[idx * 3], GEOM_NORM[idx * 3 + 1], GEOM_NORM[idx * 3 + 2]);
    const key: i32 = ((px + 1) + 3 * (py + 1) + 9 * (pz + 1)) * 6 + nf;
    GEOM_KEY[key] = <i8>idx;
  }
}

let ROT_X: i32 = 0, ROT_Y: i32 = 0, ROT_Z: i32 = 0;
function applyRot(kind: i32, x: i32, y: i32, z: i32): void {
  if (kind == 0) { ROT_X = x; ROT_Y = -z; ROT_Z = y; } // F/B axis -> U/D
  else { ROT_X = -y; ROT_Y = x; ROT_Z = z; }          // R/L axis -> U/D
}

// Per rotation: facelet permutation, face map (new face -> old face) and
// colour rename (old face -> new face).
const ROT_PERM: Uint8Array = new Uint8Array(2 * 54);
const ROT_FMAP: Uint8Array = new Uint8Array(2 * 6);
const ROT_RENAME: Uint8Array = new Uint8Array(2 * 6);

function buildRotations(): void {
  for (let kind: i32 = 0; kind < 2; kind++) {
    for (let i: i32 = 0; i < 54; i++) {
      const px: i32 = GEOM_POS[i * 3];
      const py: i32 = GEOM_POS[i * 3 + 1];
      const pz: i32 = GEOM_POS[i * 3 + 2];
      const nx: i32 = GEOM_NORM[i * 3];
      const ny: i32 = GEOM_NORM[i * 3 + 1];
      const nz: i32 = GEOM_NORM[i * 3 + 2];
      applyRot(kind, px, py, pz);
      const qx: i32 = ROT_X, qy: i32 = ROT_Y, qz: i32 = ROT_Z;
      applyRot(kind, nx, ny, nz);
      const nf: i32 = normalFace(ROT_X, ROT_Y, ROT_Z);
      const key: i32 = ((qx + 1) + 3 * (qy + 1) + 9 * (qz + 1)) * 6 + nf;
      ROT_PERM[kind * 54 + GEOM_KEY[key]] = <u8>i;
    }
    for (let oldf: i32 = 0; oldf < 6; oldf++) {
      applyRot(kind, FACE_NORM[oldf * 3], FACE_NORM[oldf * 3 + 1], FACE_NORM[oldf * 3 + 2]);
      const nf: i32 = normalFace(ROT_X, ROT_Y, ROT_Z);
      ROT_FMAP[kind * 6 + nf] = <u8>oldf;
    }
    for (let nf: i32 = 0; nf < 6; nf++) ROT_RENAME[kind * 6 + ROT_FMAP[kind * 6 + nf]] = <u8>nf;
  }
}

// Rotate the 54 facelet bytes at srcBase by rotation kind, writing the
// result (with centres renamed back to standard) at dstBase.
function rotateFacelets(kind: i32, srcBase: usize, dstBase: usize): void {
  for (let j: i32 = 0; j < 54; j++) {
    const ch: i32 = load<u8>(srcBase + <usize>ROT_PERM[kind * 54 + j]);
    const f: i32 = faceIndex(ch - 65);
    store<u8>(dstBase + <usize>j, FACE_BYTE[ROT_RENAME[kind * 6 + f]]);
  }
}

// ------------------------------------------------------------- start coords --
let G_TW: i32 = 0, G_FL: i32 = 0, G_SL: i32 = 0;
let G_CN: i32 = 0, G_ED: i32 = 0, G_SP: i32 = 0;

function coordsOfState(): void {
  G_TW = twistOf(C_CO);
  G_FL = flipOf(C_EO);
  G_SL = sliceOf(C_EP);
  G_CN = permRank8(C_CP);
  G_ED = permRank8(C_EP);
  const p4: Uint8Array = new Uint8Array(4);
  for (let i: i32 = 0; i < 4; i++) p4[i] = <u8>(C_EP[8 + i] - 8);
  G_SP = permRank4(p4);
}
function phase1Bound(): i32 {
  let h: i32 = P_TS[G_TW * 495 + G_SL];
  const a: i32 = P_FS[G_FL * 495 + G_SL];
  if (a > h) h = a;
  const b: i32 = P_TF[G_TW * 2048 + G_FL];
  if (b > h) h = b;
  return h;
}

// Snapshot of a config's cubies, restored before each premove trial.
const SNAP_CP: Uint8Array = new Uint8Array(8);
const SNAP_CO: Uint8Array = new Uint8Array(8);
const SNAP_EP: Uint8Array = new Uint8Array(12);
const SNAP_EO: Uint8Array = new Uint8Array(12);
function saveSnapshot(): void {
  for (let i: i32 = 0; i < 8; i++) { SNAP_CP[i] = C_CP[i]; SNAP_CO[i] = C_CO[i]; }
  for (let i: i32 = 0; i < 12; i++) { SNAP_EP[i] = C_EP[i]; SNAP_EO[i] = C_EO[i]; }
}
function restoreSnapshot(): void {
  for (let i: i32 = 0; i < 8; i++) { C_CP[i] = SNAP_CP[i]; C_CO[i] = SNAP_CO[i]; }
  for (let i: i32 = 0; i < 12; i++) { C_EP[i] = SNAP_EP[i]; C_EO[i] = SNAP_EO[i]; }
}

// ----------------------------------------------------------------- search ---
// All search effort is counted in nodes and bounded by fixed caps, so runs
// are byte-for-byte deterministic. NODES counts the current call; every
// call adds its nodes to TOTAL_NODES, and no call may push the cumulative
// total past HARD_LIMIT (the per-cube budget the driver hands down).
let NODES: i32 = 0;
let TOTAL_NODES: i32 = 0;
let LIMIT: i32 = 0;
let HARD_LIMIT: i32 = 0;
let SOFT_LIMIT: i32 = 0; // per-config cap (<= HARD_LIMIT)
let ABORTED: bool = false;
let P2_CAP: i32 = 100000;
let P2_DEADLINE: i32 = 0;
let P2_ABORT: bool = false;
let LAST_NODES: i32 = 0;
let ST_GREEDY: i32 = 0;
let ST_COLLECT: i32 = 0;
let ST_TRY: i32 = 0;
let ST_PRE: i32 = 0;
let ST_CFG: i32 = 0;
let ST_LEAF1: i32 = 0; // phase-1 leaf visits in dfs1
let ST_LEAFC: i32 = 0; // phase-1 leaf visits in dfs1Collect
let ST_DUP: i32 = 0;   // duplicate leaves dropped by dedupe

const PATH1: Uint8Array = new Uint8Array(16);
const PATH2: Uint8Array = new Uint8Array(40);
let SOL2_LEN: i32 = 0;
// The solution a search just found, in the current config's frame.
const SOL_MOVES: Uint8Array = new Uint8Array(64);
let SOL_LEN: i32 = 0;

function beginSearch(limit: i32): void {
  NODES = 0;
  // Clamp the call's limit to what the cube's hard budget still allows.
  let lim: i32 = limit;
  let remain: i32 = HARD_LIMIT - TOTAL_NODES;
  const soft: i32 = SOFT_LIMIT - TOTAL_NODES;
  if (soft < remain) remain = soft;
  if (lim > remain) lim = remain;
  if (lim < 0) lim = 0;
  LIMIT = lim;
  ABORTED = false;
  P2_ABORT = false;
}
function endSearch(): i32 {
  TOTAL_NODES += NODES;
  return NODES;
}
function checkBudget(): bool {
  // Called every 1024 nodes; returns true when the search must stop.
  if (NODES > LIMIT || TOTAL_NODES + NODES > HARD_LIMIT) { ABORTED = true; return true; }
  if (NODES > P2_DEADLINE) { P2_ABORT = true; return true; }
  return false;
}

// Bounded depth-first search inside G1 for a completion of length <= limit.
function dfs2(cn: i32, ed: i32, sp: i32, depth: i32, limit: i32, prevFace: i32): bool {
  if (P2_ABORT || ABORTED) return false;
  NODES++;
  if ((NODES & 1023) == 0 && checkBudget()) return false;
  if (cn == 0 && ed == 0 && sp == 0) { SOL2_LEN = depth; return true; }
  const rem: i32 = limit - depth;
  if (rem == 0) return false;
  let h: i32 = unchecked(P_CS[cn * 24 + sp]);
  const b: i32 = unchecked(P_ES[ed * 24 + sp]);
  if (b > h) h = b;
  if (h > rem) return false;
  const row: i32 = prevFace + 1;
  const n: i32 = unchecked(G1_AFTER_LEN[row]);
  for (let i: i32 = 0; i < n; i++) {
    const k: i32 = unchecked(G1_AFTER[row * 10 + i]);
    const mv: i32 = unchecked(G1[k]);
    unchecked(PATH2[depth] = <u8>mv);
    if (dfs2(unchecked(CN_MOVE[cn * 18 + mv]), unchecked(ED10[ed * 10 + k]), unchecked(SP10[sp * 10 + k]), depth + 1, limit, unchecked(FACE_OF[mv]))) return true;
    if (P2_ABORT || ABORTED) return false;
  }
  return false;
}

// The edge permutation at each phase-1 depth, tracked incrementally: the
// (U/D edge perm, slice perm) coordinates are only defined inside G1, so
// phase 1 carries the raw edge permutation and ranks it at the leaf.
const EP_BUF: Uint8Array = new Uint8Array(16 * 12);
function setEpRoot(): void {
  for (let i: i32 = 0; i < 12; i++) EP_BUF[i] = C_EP[i];
}
// Replay the phase-1 path in PATH1[0..d1) on the root edge and corner
// permutations and rank the resulting (corner perm, U/D edge perm, slice
// perm). Leaves are rare next to search nodes, so replaying here is far
// cheaper than tracking the permutations at every node, and it keeps the
// big corner-perm move table out of the phase-1 working set.
const RP_A: Uint8Array = new Uint8Array(12);
const RP_B: Uint8Array = new Uint8Array(12);
const RC_A: Uint8Array = new Uint8Array(8);
const RC_B: Uint8Array = new Uint8Array(8);
let LEAF_CN: i32 = 0;
let LEAF_ED: i32 = 0;
let LEAF_SP: i32 = 0;
function replayLeaf(d1: i32): void {
  for (let i: i32 = 0; i < 12; i++) RP_A[i] = EP_BUF[i];
  for (let i: i32 = 0; i < 8; i++) RC_A[i] = C_CP[i];
  let cur: Uint8Array = RP_A;
  let nxt: Uint8Array = RP_B;
  let cc: Uint8Array = RC_A;
  let cn2: Uint8Array = RC_B;
  for (let d: i32 = 0; d < d1; d++) {
    const mv: i32 = PATH1[d];
    const mb: i32 = mv * 12;
    const cb: i32 = mv * 8;
    for (let i: i32 = 0; i < 12; i++) unchecked(nxt[i] = unchecked(cur[unchecked(MV_EP[mb + i])]));
    for (let i: i32 = 0; i < 8; i++) unchecked(cn2[i] = unchecked(cc[unchecked(MV_CP[cb + i])]));
    let tmp: Uint8Array = cur;
    cur = nxt;
    nxt = tmp;
    tmp = cc;
    cc = cn2;
    cn2 = tmp;
  }
  LEAF_CN = permRank8(cc);
  LEAF_ED = permRank8(cur);
  let c: i32 = 0;
  for (let i: i32 = 0; i < 3; i++) {
    let cnt: i32 = 0;
    for (let j: i32 = i + 1; j < 4; j++) if (unchecked(cur[8 + j]) < unchecked(cur[8 + i])) cnt++;
    c += cnt * unchecked(FACT[3 - i]);
  }
  LEAF_SP = c;
}

// Phase-1 depth-first search to a G1 state at exactly depth d1, finishing
// each leaf at once with a phase-2 allowance of L2 moves.
function dfs1(tw: i32, fl: i32, sl: i32, depth: i32, d1: i32, prevFace: i32, L2: i32): bool {
  if (ABORTED) return false;
  NODES++;
  if ((NODES & 1023) == 0 && NODES > LIMIT) { ABORTED = true; return false; }
  const rem: i32 = d1 - depth;
  let h: i32 = unchecked(P_TS[tw * 495 + sl]);
  let a: i32 = unchecked(P_FS[fl * 495 + sl]);
  if (a > h) h = a;
  a = unchecked(P_TF[tw * 2048 + fl]);
  if (a > h) h = a;
  if (h > rem) return false;
  if (rem == 0) {
    ST_LEAF1++;
    if (depth > 0 && unchecked(IS_G1[unchecked(PATH1[depth - 1])]) == 1) return false;
    replayLeaf(depth);
    const cn: i32 = LEAF_CN;
    const ed: i32 = LEAF_ED;
    const sp: i32 = LEAF_SP;
    P2_ABORT = false;
    P2_DEADLINE = NODES + P2_CAP;
    if (dfs2(cn, ed, sp, 0, L2, prevFace)) {
      for (let i: i32 = 0; i < depth; i++) SOL_MOVES[i] = PATH1[i];
      for (let i: i32 = 0; i < SOL2_LEN; i++) SOL_MOVES[depth + i] = PATH2[i];
      SOL_LEN = depth + SOL2_LEN;
      return true;
    }
    return false;
  }
  const row: i32 = prevFace + 1;
  const n: i32 = unchecked(MOVES_AFTER_LEN[row]);
  const twB: i32 = tw * 18, flB: i32 = fl * 18, slB: i32 = sl * 18;
  for (let i: i32 = 0; i < n; i++) {
    const m: i32 = unchecked(MOVES_AFTER[row * 16 + i]);
    unchecked(PATH1[depth] = <u8>m);
    if (dfs1(unchecked(TW_MOVE[twB + m]), unchecked(FL_MOVE[flB + m]), unchecked(SL_MOVE[slB + m]),
             depth + 1, d1, unchecked(FACE_OF[m]), L2)) return true;
    if (ABORTED) return false;
  }
  return false;
}

// ------------------------------------------------------------ leaf pool -----
// G1 leaves collected by the phase-1 search, kept in flat arrays so the
// caller can try the most promising ones first. A leaf's phase-1 path is
// packed in POOL_PATH (one byte per move).
const POOL_CAP: i32 = 2000000;
let POOL_CN: Uint32Array = new Uint32Array(0);
let POOL_ED: Uint32Array = new Uint32Array(0);
let POOL_SP: Uint8Array = new Uint8Array(0);
let POOL_H2: Uint8Array = new Uint8Array(0);
let POOL_D1: Uint8Array = new Uint8Array(0);
let POOL_PATH: Uint8Array = new Uint8Array(0);
let POOL_ORDER: Uint32Array = new Uint32Array(0);
let POOL_TRIED: Uint8Array = new Uint8Array(0); // largest phase-2 limit already exhausted per leaf
let POOL_MIN_LB: i32 = 99;
let POOL_N: i32 = 0;
let POOL_COLLECTED_TO: i32 = -1;
// Open-addressing dedupe table for (corner, edge, slice) leaf keys.
const DED_BITS: i32 = 21;
const DED_MASK: i32 = (1 << DED_BITS) - 1;
let DED_LO: Uint32Array = new Uint32Array(0);
let DED_HI: Uint32Array = new Uint32Array(0);
let DED_USED: Uint8Array = new Uint8Array(0);

function allocPool(): void {
  POOL_CN = new Uint32Array(POOL_CAP);
  POOL_ED = new Uint32Array(POOL_CAP);
  POOL_SP = new Uint8Array(POOL_CAP);
  POOL_H2 = new Uint8Array(POOL_CAP);
  POOL_D1 = new Uint8Array(POOL_CAP);
  POOL_PATH = new Uint8Array(POOL_CAP * 14);
  POOL_ORDER = new Uint32Array(POOL_CAP);
  POOL_TRIED = new Uint8Array(POOL_CAP);
  DED_LO = new Uint32Array(1 << DED_BITS);
  DED_HI = new Uint32Array(1 << DED_BITS);
  DED_USED = new Uint8Array(1 << DED_BITS);
}

function dedupeAdd(cn: i32, ed: i32, sp: i32): bool {
  // Returns true when this leaf is new (and records it).
  const key: i64 = ( (<i64>cn * 40320 + <i64>ed) * 24 + <i64>sp );
  const lo: u32 = <u32>(key & 0xffffffff);
  const hi: u32 = <u32>((key >> 32) & 0xffffffff);
  let h: i32 = <i32>(((lo * 2654435761) ^ (hi * 40503) ^ (lo >> 16)) & <u32>DED_MASK);
  for (let probe: i32 = 0; probe < 64; probe++) {
    const slot: i32 = (h + probe) & DED_MASK;
    if (DED_USED[slot] == 0) {
      DED_USED[slot] = 1;
      DED_LO[slot] = lo;
      DED_HI[slot] = hi;
      return true;
    }
    if (DED_LO[slot] == lo && DED_HI[slot] == hi) return false;
  }
  return true; // table crowded: accept the possible duplicate
}

let COLLECT_STOP: bool = false;
let COLLECT_DEADLINE: i32 = 0;

function dfs1Collect(tw: i32, fl: i32, sl: i32, depth: i32, d1: i32, prevFace: i32): void {
  if (COLLECT_STOP || ABORTED) return;
  NODES++;
  if ((NODES & 1023) == 0) {
    if (NODES > LIMIT || TOTAL_NODES + NODES > HARD_LIMIT) { ABORTED = true; return; }
    if (NODES > COLLECT_DEADLINE) { COLLECT_STOP = true; return; }
  }
  const rem: i32 = d1 - depth;
  let h: i32 = unchecked(P_TS[tw * 495 + sl]);
  let a: i32 = unchecked(P_FS[fl * 495 + sl]);
  if (a > h) h = a;
  a = unchecked(P_TF[tw * 2048 + fl]);
  if (a > h) h = a;
  if (h > rem) return;
  if (rem == 0) {
    ST_LEAFC++;
    if (POOL_N >= POOL_CAP) { COLLECT_STOP = true; return; }
    replayLeaf(depth);
    const cn: i32 = LEAF_CN;
    const ed: i32 = LEAF_ED;
    const sp: i32 = LEAF_SP;
    let h2: i32 = unchecked(P_CS[cn * 24 + sp]);
    const b: i32 = unchecked(P_ES[ed * 24 + sp]);
    if (b > h2) h2 = b;
    if (!dedupeAdd(cn, ed, sp)) { ST_DUP++; return; }
    const idx: i32 = POOL_N;
    POOL_CN[idx] = <u32>cn;
    POOL_ED[idx] = <u32>ed;
    POOL_SP[idx] = <u8>sp;
    POOL_H2[idx] = <u8>h2;
    POOL_D1[idx] = <u8>depth;
    for (let i: i32 = 0; i < depth; i++) POOL_PATH[idx * 14 + i] = PATH1[i];
    POOL_N++;
    return;
  }
  const row: i32 = prevFace + 1;
  const n: i32 = unchecked(MOVES_AFTER_LEN[row]);
  const twB: i32 = tw * 18, flB: i32 = fl * 18, slB: i32 = sl * 18;
  for (let i: i32 = 0; i < n; i++) {
    const m: i32 = unchecked(MOVES_AFTER[row * 16 + i]);
    unchecked(PATH1[depth] = <u8>m);
    dfs1Collect(unchecked(TW_MOVE[twB + m]), unchecked(FL_MOVE[flB + m]), unchecked(SL_MOVE[slB + m]),
                depth + 1, d1, unchecked(FACE_OF[m]));
    if (COLLECT_STOP || ABORTED) return;
  }
}

// Counting-sort the pool by (d1 + h2, d1): the leaves most likely to finish
// short come first.
const SORT_CNT: Int32Array = new Int32Array(512);
function buildOrder(): void {
  POOL_MIN_LB = 99;
  for (let i: i32 = 0; i < POOL_N; i++) {
    const v: i32 = <i32>POOL_D1[i] + <i32>POOL_H2[i];
    if (v < POOL_MIN_LB) POOL_MIN_LB = v;
  }
  for (let i: i32 = 0; i < 512; i++) SORT_CNT[i] = 0;
  for (let i: i32 = 0; i < POOL_N; i++) {
    const key: i32 = (<i32>POOL_D1[i] + <i32>POOL_H2[i]) * 16 + <i32>POOL_D1[i];
    SORT_CNT[key]++;
  }
  let acc: i32 = 0;
  for (let i: i32 = 0; i < 512; i++) { const c: i32 = SORT_CNT[i]; SORT_CNT[i] = acc; acc += c; }
  for (let i: i32 = 0; i < POOL_N; i++) {
    const key: i32 = (<i32>POOL_D1[i] + <i32>POOL_H2[i]) * 16 + <i32>POOL_D1[i];
    POOL_ORDER[SORT_CNT[key]++] = <u32>i;
  }
}

// Try the pooled leaves at total length at most L, cheapest first. A leaf
// already proven to have no completion within some limit is not retried
// at a limit at or below it (POOL_TRIED); a leaf whose phase-2 call was
// cut off by its node cap is retried later, when the limit has grown.
function tryLeaves(L: i32, attemptCap: i32): bool {
  beginSearch(attemptCap);
  for (let oi: i32 = 0; oi < POOL_N; oi++) {
    if (ABORTED) break;
    const leaf: i32 = POOL_ORDER[oi];
    const d1: i32 = POOL_D1[leaf];
    if (d1 + POOL_H2[leaf] > L) continue;
    const lim2: i32 = L - d1;
    if (<i32>POOL_TRIED[leaf] >= lim2) continue;
    const prevFace: i32 = d1 > 0 ? FACE_OF[POOL_PATH[leaf * 14 + d1 - 1]] : -1;
    P2_ABORT = false;
    P2_DEADLINE = NODES + P2_CAP;
    if (dfs2(POOL_CN[leaf], POOL_ED[leaf], POOL_SP[leaf], 0, lim2, prevFace)) {
      for (let i: i32 = 0; i < d1; i++) SOL_MOVES[i] = POOL_PATH[leaf * 14 + i];
      for (let i: i32 = 0; i < SOL2_LEN; i++) SOL_MOVES[d1 + i] = PATH2[i];
      SOL_LEN = d1 + SOL2_LEN;
      ST_TRY += endSearch();
      return true;
    }
    if (!P2_ABORT && !ABORTED) POOL_TRIED[leaf] = <u8>lim2;
  }
  ST_TRY += endSearch();
  return false;
}

// Collect the pool up to phase-1 depth d1Max (continuing where the last
// collection stopped), bounded by nodeBudget.
function collectTo(d1Max: i32, lb1: i32, nodeBudget: i32): void {
  beginSearch(nodeBudget);
  setEpRoot();
  const tw: i32 = G_TW, fl: i32 = G_FL, sl: i32 = G_SL;
  for (let d1: i32 = POOL_COLLECTED_TO + 1; d1 <= d1Max; d1++) {
    if (ABORTED) break;
    if (d1 < lb1) continue;
    COLLECT_STOP = false;
    COLLECT_DEADLINE = NODES + 20000000;
    if (COLLECT_DEADLINE > LIMIT) COLLECT_DEADLINE = LIMIT;
    dfs1Collect(tw, fl, sl, 0, d1, -1);
    if (!COLLECT_STOP && !ABORTED) POOL_COLLECTED_TO = d1;
  }
  ST_COLLECT += endSearch();
}

// Classic first-solution search: increasing phase-1 depth, each G1 leaf
// finished with a generous phase-2 allowance.
function greedy(nodeLimit: i32, lb1: i32): bool {
  const tw: i32 = G_TW, fl: i32 = G_FL, sl: i32 = G_SL;
  setEpRoot();
  const savedCap: i32 = P2_CAP;
  P2_CAP = 300000;
  for (let d1: i32 = lb1; d1 <= 12; d1++) {
    beginSearch(nodeLimit);
    if (dfs1(tw, fl, sl, 0, d1, -1, 16)) { ST_GREEDY += endSearch(); P2_CAP = savedCap; return true; }
    ST_GREEDY += endSearch();
    if (ABORTED) break;
  }
  P2_CAP = savedCap;
  return false;
}

// Find a solution of total length at most target, or false. Used for
// premove trials and as a fallback when the greedy search finds nothing.
function solveForLimit(target: i32, nodeLimit: i32, lb1: i32): bool {
  const tw: i32 = G_TW, fl: i32 = G_FL, sl: i32 = G_SL;
  setEpRoot();
  const savedCap: i32 = P2_CAP;
  P2_CAP = 100000;
  const d1Max: i32 = target < 12 ? target : 12;
  for (let d1: i32 = lb1; d1 <= d1Max; d1++) {
    beginSearch(nodeLimit);
    if (dfs1(tw, fl, sl, 0, d1, -1, target - d1)) { ST_PRE += endSearch(); P2_CAP = savedCap; return true; }
    ST_PRE += endSearch();
    if (ABORTED) break;
  }
  P2_CAP = savedCap;
  return false;
}

// ------------------------------------------------------------------ driver --
// The best solution found so far, in the original cube's frame.
const BEST_MOVES: Uint8Array = new Uint8Array(64);
let BEST_LEN: i32 = 99;
// Premove trial context: when PRE_TRIAL > 0 the current search runs on a
// premove-transformed state, and storeCurAsBest prepends the premove (in
// the config's frame) before storing.
let PRE_TRIAL: i32 = 0;
let PRE_TRIAL_PATH: u32 = 0;
const TMP_MOVES: Uint8Array = new Uint8Array(64);
// The incumbent solution in the current config's frame.
const CUR_MOVES: Uint8Array = new Uint8Array(64);
let CUR_LEN: i32 = 99;
let PREMOVES_ON: i32 = 1;

function invertMove(m: i32): i32 {
  return ((m / 3) | 0) * 3 + (2 - (m % 3));
}
// Map a config-frame solution (src, len) into the original frame (dst).
function mapMoves(src: Uint8Array, len: i32, cfgKind: i32, dst: Uint8Array): void {
  const rot: i32 = cfgKind == 2 || cfgKind == 3 ? 0 : cfgKind == 4 || cfgKind == 5 ? 1 : -1;
  const inv: bool = cfgKind == 1 || cfgKind == 3 || cfgKind == 5;
  for (let i: i32 = 0; i < len; i++) {
    let m: i32 = inv ? invertMove(src[len - 1 - i]) : src[i];
    if (rot >= 0) m = ROT_FMAP[rot * 6 + FACE_OF[m]] * 3 + (m % 3);
    dst[i] = <u8>m;
  }
}
function storeCurAsBest(cfgKind: i32): void {
  let total: i32 = CUR_LEN;
  if (PRE_TRIAL > 0) total = CUR_LEN + PRE_TRIAL;
  if (total >= BEST_LEN) return;
  if (PRE_TRIAL > 0) {
    for (let i: i32 = 0; i < PRE_TRIAL; i++) TMP_MOVES[i] = <u8>premovePathMove(PRE_TRIAL_PATH, i);
    for (let i: i32 = 0; i < CUR_LEN; i++) TMP_MOVES[PRE_TRIAL + i] = CUR_MOVES[i];
    mapMoves(TMP_MOVES, total, cfgKind, BEST_MOVES);
    BEST_LEN = total;
  } else {
    mapMoves(CUR_MOVES, CUR_LEN, cfgKind, BEST_MOVES);
    BEST_LEN = CUR_LEN;
  }
}
function takeSolAsCur(): void {
  for (let i: i32 = 0; i < SOL_LEN; i++) CUR_MOVES[i] = SOL_MOVES[i];
  CUR_LEN = SOL_LEN;
}

// Try to walk the incumbent down with the pooled leaves, from
// min(CUR_LEN, BEST_LEN) - 1 down to floor.
function descendLoop(cfgKind: i32, floor: i32): void {
  P2_CAP = 100000;
  let L: i32 = (CUR_LEN < BEST_LEN ? CUR_LEN : BEST_LEN) - 1;
  while (L >= floor) {
    if (TOTAL_NODES >= HARD_LIMIT) break;
    if (tryLeaves(L, 8000000)) {
      takeSolAsCur();
      storeCurAsBest(cfgKind);
      L = CUR_LEN - 1;
    } else break;
  }
}

// --------------------------------------------------------------- premoves ---
// Beam of short premove tails: a premove P applied to the cube first, then
// a two-phase solution for the transformed cube, gives a full solution of
// length |P| + sol'. Only premoves whose phase-1 lower bound leaves room
// for a gain are tried, and only on the first two configs.
const BEAM_MAX: i32 = 32;
const BEAM_PATH: Uint32Array = new Uint32Array(BEAM_MAX);
const BEAM_LEN: Uint8Array = new Uint8Array(BEAM_MAX);
const BEAM_LB: Uint8Array = new Uint8Array(BEAM_MAX);
let BEAM_N: i32 = 0;
const CAND_PATH: Uint32Array = new Uint32Array(512);
const CAND_SCORE: Uint8Array = new Uint8Array(512);
let CAND_N: i32 = 0;

function premovePathMove(path: u32, i: i32): i32 {
  return <i32>((path >> (5 * i)) & 31);
}
function applyPremove(path: u32, len: i32): void {
  restoreSnapshot();
  for (let i: i32 = 0; i < len; i++) applyMoveToState(premovePathMove(path, i));
  coordsOfState();
}

// One premove trial on the pooled search: transform the state by the
// premove, collect a small pool and climb, looking for a transformed
// solution shorter than BEST_LEN - plen (so the real total beats the
// incumbent). The pool is rebuilt per trial; callers run this after the
// config's own pooled stages, so no pool needs preserving.
function tryPremovePool(path: u32, plen: i32, cfgKind: i32): void {
  saveSnapshot();
  applyPremove(path, plen);
  const lb1: i32 = phase1Bound();
  const threshold: i32 = BEST_LEN - plen;
  if (threshold <= lb1) { restoreSnapshot(); coordsOfState(); return; }
  POOL_N = 0;
  POOL_COLLECTED_TO = lb1 - 1;
  DED_USED.fill(0);
  POOL_TRIED.fill(0);
  const savedCurLen: i32 = CUR_LEN;
  CUR_LEN = threshold;
  PRE_TRIAL = plen;
  PRE_TRIAL_PATH = path;
  const floor: i32 = lb1 > 14 ? lb1 : 14;
  P2_CAP = 30000;
  collectTo(11, lb1, 600000);
  buildOrder();
  climb(cfgKind, floor);
  PRE_TRIAL = 0;
  // Keep the config's incumbent consistent with the (possibly improved)
  // global best; the next config resets CUR_LEN anyway.
  if (BEST_LEN < savedCurLen) CUR_LEN = BEST_LEN; else CUR_LEN = savedCurLen;
  restoreSnapshot();
  coordsOfState();
}

function tryPremoves(cfgKind: i32): void {
  if (PREMOVES_ON == 0) return;
  if (CUR_LEN <= 16 || BEST_LEN <= 16) return;
  saveSnapshot();
  BEAM_N = 0;
  // Length 1: every move is a candidate.
  CAND_N = 0;
  for (let m: i32 = 0; m < 18; m++) {
    restoreSnapshot();
    applyMoveToState(m);
    coordsOfState();
    const lb: i32 = phase1Bound();
    if (lb + 1 + 4 < CUR_LEN) {
      CAND_PATH[CAND_N] = <u32>m;
      CAND_SCORE[CAND_N] = <u8>(lb + 1);
      CAND_N++;
    }
  }
  // Keep the best BEAM_MAX by (lb + len), ties by path value.
  sortCandidates();
  BEAM_N = CAND_N < BEAM_MAX ? CAND_N : BEAM_MAX;
  for (let i: i32 = 0; i < BEAM_N; i++) {
    BEAM_PATH[i] = CAND_PATH[i];
    BEAM_LEN[i] = 1;
    BEAM_LB[i] = CAND_SCORE[i] - 1;
  }
  for (let len: i32 = 1; len <= 4; len++) {
    // No incumbent yet (CUR_LEN == 99) means there is nothing to improve
    // and the trial target would be meaningless (and huge enough to
    // overflow the phase-2 path buffer); skip premoves entirely then.
    if (CUR_LEN <= 16 || CUR_LEN >= 60 || BEST_LEN <= 16) break;
    if (TOTAL_NODES >= SOFT_LIMIT) break;
    // Try the best few premoves of this length on the pooled search.
    const tries: i32 = BEAM_N < 2 ? BEAM_N : 2;
    for (let bi: i32 = 0; bi < tries; bi++) {
      if (TOTAL_NODES >= SOFT_LIMIT) break;
      tryPremovePool(BEAM_PATH[bi], BEAM_LEN[bi], cfgKind);
    }
    if (len == 4) break;
    // Extend the beam by one move.
    CAND_N = 0;
    for (let bi: i32 = 0; bi < BEAM_N; bi++) {
      const path: u32 = BEAM_PATH[bi];
      const plen: i32 = BEAM_LEN[bi];
      const lastFace: i32 = FACE_OF[premovePathMove(path, plen - 1)];
      const row: i32 = lastFace + 1;
      const n: i32 = MOVES_AFTER_LEN[row];
      for (let i: i32 = 0; i < n; i++) {
        const m: i32 = MOVES_AFTER[row * 16 + i];
        const np: u32 = path | (<u32>m << (5 * plen));
        restoreSnapshot();
        for (let j: i32 = 0; j < plen; j++) applyMoveToState(premovePathMove(path, j));
        applyMoveToState(m);
        coordsOfState();
        const lb: i32 = phase1Bound();
        if (lb + plen + 1 + 4 < CUR_LEN && CAND_N < 512) {
          CAND_PATH[CAND_N] = np;
          CAND_SCORE[CAND_N] = <u8>(lb + plen + 1);
          CAND_N++;
        }
      }
    }
    sortCandidates();
    BEAM_N = CAND_N < BEAM_MAX ? CAND_N : BEAM_MAX;
    for (let i: i32 = 0; i < BEAM_N; i++) {
      BEAM_PATH[i] = CAND_PATH[i];
      BEAM_LEN[i] = <u8>(len + 1);
      BEAM_LB[i] = CAND_SCORE[i] - (len + 1);
    }
  }
  restoreSnapshot();
  coordsOfState();
}

// Insertion sort of the candidates by (score, path); keeps the best first.
function sortCandidates(): void {
  for (let i: i32 = 1; i < CAND_N; i++) {
    const p: u32 = CAND_PATH[i];
    const s: u8 = CAND_SCORE[i];
    let j: i32 = i - 1;
    while (j >= 0 && (CAND_SCORE[j] > s || (CAND_SCORE[j] == s && CAND_PATH[j] > p))) {
      CAND_PATH[j + 1] = CAND_PATH[j];
      CAND_SCORE[j + 1] = CAND_SCORE[j];
      j--;
    }
    CAND_PATH[j + 1] = p;
    CAND_SCORE[j + 1] = s;
  }
}

// ------------------------------------------------------------- per-cube -----
// Solve one config of the cube now in C_* (G_* holds its start coords).
function solveConfig(cfgKind: i32, cfgCap: i32): void {
  const lb1: i32 = phase1Bound();
  POOL_N = 0;
  POOL_COLLECTED_TO = lb1 - 1;
  DED_USED.fill(0);
  POOL_TRIED.fill(0);
  CUR_LEN = 99;
  SOFT_LIMIT = TOTAL_NODES + cfgCap;
  if (SOFT_LIMIT > HARD_LIMIT) SOFT_LIMIT = HARD_LIMIT;
  const floor: i32 = lb1 > 14 ? lb1 : 14;
  P2_CAP = 30000;
  // Stage 1: shallow pool, climb.
  if (TOTAL_NODES < SOFT_LIMIT) {
    collectTo(10, lb1, 1500000);
    buildOrder();
    climb(cfgKind, floor);
  }
  // Stage 2: depth 11, climb.
  if (CUR_LEN > 16 && TOTAL_NODES < SOFT_LIMIT) {
    collectTo(11, lb1, 3000000);
    buildOrder();
    climb(cfgKind, floor);
  }
  // Stage 3: depth 12, climb.
  if (CUR_LEN > 16 && TOTAL_NODES < SOFT_LIMIT) {
    collectTo(12, lb1, 4000000);
    buildOrder();
    climb(cfgKind, floor);
  }
  // Stage 4: depth 13 for stubborn cubes.
  if (CUR_LEN >= 18 && TOTAL_NODES < SOFT_LIMIT) {
    collectTo(13, lb1, 2000000);
    buildOrder();
    climb(cfgKind, floor);
  }
  // Premove tails on the first two configs, while budget remains. Runs
  // last: each trial rebuilds the pool for its transformed state.
  if (cfgKind <= 1) tryPremoves(cfgKind);
  if (CUR_LEN == 99) {
    // Fallback: the interleaved greedy search, then a long length-capped
    // search, so a cube is never left unanswered.
    if (greedy(6000000, lb1)) { takeSolAsCur(); storeCurAsBest(cfgKind); }
    if (CUR_LEN == 99 && solveForLimit(26, 16000000, lb1)) { takeSolAsCur(); storeCurAsBest(cfgKind); }
    if (CUR_LEN == 99 && solveForLimit(30, 16000000, lb1)) { takeSolAsCur(); storeCurAsBest(cfgKind); }
  }
}

// Walk the total length up from the pooled lower bound until a solution is
// found, then walk it back down as far as the pool allows.
function climb(cfgKind: i32, floor: i32): void {
  let T: i32 = POOL_MIN_LB;
  if (T < floor) T = floor;
  const top: i32 = CUR_LEN < BEST_LEN ? CUR_LEN : BEST_LEN;
  while (T < top && TOTAL_NODES < SOFT_LIMIT) {
    if (tryLeaves(T, 2000000)) {
      takeSolAsCur();
      storeCurAsBest(cfgKind);
      break;
    }
    T++;
  }
  let L: i32 = (CUR_LEN < BEST_LEN ? CUR_LEN : BEST_LEN) - 1;
  while (L >= floor && TOTAL_NODES < SOFT_LIMIT) {
    if (tryLeaves(L, 4000000)) {
      takeSolAsCur();
      storeCurAsBest(cfgKind);
      L = CUR_LEN - 1;
    } else break;
  }
}

// -------------------------------------------------------------- entry points --
const SCRATCH: StaticArray<u8> = new StaticArray<u8>(512);

export function scratchPtr(): usize {
  return changetype<usize>(SCRATCH);
}
export function totalNodes(): i32 {
  return TOTAL_NODES;
}
export function lastNodes(): i32 {
  return LAST_NODES;
}
export function poolSize(): i32 {
  return POOL_N;
}
export function statGreedy(): i32 { return ST_GREEDY; }
export function statCollect(): i32 { return ST_COLLECT; }
export function statTry(): i32 { return ST_TRY; }
export function statPre(): i32 { return ST_PRE; }
export function statLeaf1(): i32 { return ST_LEAF1; }
export function statLeafC(): i32 { return ST_LEAFC; }
export function statDup(): i32 { return ST_DUP; }
export function setPremoves(on: i32): void {
  PREMOVES_ON = on;
}

export function init(): void {
  buildMoveLists();
  buildMoveCubies();
  buildCoordTables();
  buildPruneTables();
  buildGeometry();
  buildRotations();
  allocPool();
}

// Solve the cube whose 54 facelet bytes sit at scratch offset 0, with a
// node budget for this cube. Writes the solution's move indices at scratch
// offset 64 and returns its length (0 when nothing was found).
export function solveCube(budget: i32): i32 {
  const startNodes: i32 = TOTAL_NODES;
  HARD_LIMIT = TOTAL_NODES + budget;
  BEST_LEN = 99;
  const base: usize = changetype<usize>(SCRATCH);
  // Each config takes a fraction of the budget that is still left, so a
  // config that finishes early leaves its share for the later ones.
  // Config 0: as given.
  parseFacelets(base);
  coordsOfState();
  solveConfig(0, (HARD_LIMIT - TOTAL_NODES) * 45 / 100);
  // Config 1: inverted.
  if (BEST_LEN > 15 && TOTAL_NODES < HARD_LIMIT - 500000) {
    parseFacelets(base);
    invertCubies();
    coordsOfState();
    solveConfig(1, (HARD_LIMIT - TOTAL_NODES) * 45 / 100);
  }
  // Configs 2/3: F/B axis as the U/D axis.
  if (BEST_LEN > 16 && TOTAL_NODES < HARD_LIMIT - 500000) {
    rotateFacelets(0, base, base + 128);
    parseFacelets(base + 128);
    coordsOfState();
    solveConfig(2, (HARD_LIMIT - TOTAL_NODES) * 50 / 100);
  }
  if (BEST_LEN > 16 && TOTAL_NODES < HARD_LIMIT - 500000) {
    rotateFacelets(0, base, base + 128);
    parseFacelets(base + 128);
    invertCubies();
    coordsOfState();
    solveConfig(3, (HARD_LIMIT - TOTAL_NODES) * 50 / 100);
  }
  // Configs 4/5: R/L axis as the U/D axis.
  if (BEST_LEN > 17 && TOTAL_NODES < HARD_LIMIT - 500000) {
    rotateFacelets(1, base, base + 128);
    parseFacelets(base + 128);
    coordsOfState();
    solveConfig(4, (HARD_LIMIT - TOTAL_NODES) * 60 / 100);
  }
  if (BEST_LEN > 17 && TOTAL_NODES < HARD_LIMIT - 500000) {
    rotateFacelets(1, base, base + 128);
    parseFacelets(base + 128);
    invertCubies();
    coordsOfState();
    solveConfig(5, HARD_LIMIT - TOTAL_NODES);
  }
  if (BEST_LEN <= 60) {
    for (let i: i32 = 0; i < BEST_LEN; i++) store<u8>(base + 64 + <usize>i, BEST_MOVES[i]);
    LAST_NODES = TOTAL_NODES - startNodes;
    return BEST_LEN;
  }
  LAST_NODES = TOTAL_NODES - startNodes;
  return 0;
}

// Debug probe: read one scratch byte back.
export function peekScratch(i: i32): i32 {
  const base: usize = changetype<usize>(SCRATCH);
  return load<u8>(base + <usize>i);
}

// Debug probes.
export function dbgTwist(t: i32, m: i32): i32 { return TW_MOVE[t * 18 + m]; }
export function dbgSlice(s: i32, m: i32): i32 { return SL_MOVE[s * 18 + m]; }
export function dbgPruneTS(tw: i32, sl: i32): i32 { return P_TS[tw * 495 + sl]; }
export function dbgPruneTF(tw: i32, fl: i32): i32 { return P_TF[tw * 2048 + fl]; }
export function dbgLb(): i32 {
  const base: usize = changetype<usize>(SCRATCH);
  parseFacelets(base);
  coordsOfState();
  return phase1Bound();
}
export function dbgCoords(): i32 {
  const base: usize = changetype<usize>(SCRATCH);
  parseFacelets(base);
  coordsOfState();
  return G_TW * 1000000 + G_FL * 1000 + G_SL;
}
export function dbgPruneFS(fl: i32, sl: i32): i32 { return P_FS[fl * 495 + sl]; }
export function dbgFlip(f: i32, m: i32): i32 { return FL_MOVE[f * 18 + m]; }
export function dbgTwistAll(t: i32): i32 {
  let s: i32 = 0;
  for (let m: i32 = 0; m < 18; m++) s += TW_MOVE[t * 18 + m];
  return s;
}
export function dbgCount255TF(): i32 {
  let c: i32 = 0;
  for (let i: i32 = 0; i < 2187 * 2048; i++) if (P_TF[i] == 255) c++;
  return c;
}
export function dbgCount255TS(): i32 {
  let c: i32 = 0;
  for (let i: i32 = 0; i < 2187 * 495; i++) if (P_TS[i] == 255) c++;
  return c;
}
export function dbgMaxTF(): i32 {
  let m: i32 = 0;
  for (let i: i32 = 0; i < 2187 * 2048; i++) { const v: i32 = P_TF[i]; if (v != 255 && v > m) m = v; }
  return m;
}
export function dbgCn(c: i32, m: i32): i32 { return CN_MOVE[c * 18 + m]; }
export function dbgEd(e: i32, m: i32): i32 { const k: i32 = G1_INDEX[m]; return k < 0 ? -1 : ED10[e * 10 + k]; }
export function dbgSp(s: i32, m: i32): i32 { const k: i32 = G1_INDEX[m]; return k < 0 ? -1 : SP10[s * 10 + k]; }
export function dbgSl(s: i32, m: i32): i32 { return SL_MOVE[s * 18 + m]; }
