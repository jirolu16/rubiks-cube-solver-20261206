// Rubik's Cube solver entry for make.fun rubiks-cube-solver-01-run-20261206.
//
// A WASM two-phase (Kociemba-style) solver: pooled G1 leaves per phase-1
// depth, six configurations (as given, inverted, three axes), G1-sandwich
// premove tails, deterministic node budgets shared across the whole set.
// The search core lives in solver.wasm (compiled from core.ts, written in
// this session); this file is only the driver: read the cubes, hand each
// one a share of one global node budget, write the solutions.
//
// Deterministic: the budget is counted in search nodes only, never in wall
// time; no clock reads, no randomness, no environment access beyond the
// two directory overrides. Both executions therefore write byte-identical
// outputs.
import { mkdirSync, readdirSync, readFileSync, writeFileSync } from 'node:fs';
import { dirname, join } from 'node:path';
import { fileURLToPath } from 'node:url';

const I = process.env.MAKEFUN_INPUT_DIR ?? '/input';
const O = process.env.MAKEFUN_OUTPUT_DIR ?? '/output';

// One global node budget for the whole set. At ~5M nodes/s locally this
// is ~16 s of search plus ~8 s of table building, ~24 s locally, leaving
// wide headroom under the 60 s wall for a slower grading sandbox. Cubes
// that finish early (a short solution stops their later configurations)
// leave their share for the cubes that are still hard: each cube is
// offered the remaining budget split evenly over the cubes left.
const GLOBAL_NODES = 80000000;
const MIN_CUBE_BUDGET = 4000000;
const MAX_CUBE_BUDGET = 18000000;

const DIR = dirname(fileURLToPath(import.meta.url));
const wasmBytes = readFileSync(join(DIR, 'solver.wasm'));
const mod = new WebAssembly.Module(wasmBytes);
const inst = new WebAssembly.Instance(mod, {
  env: {
    abort: (msg) => {
      throw new Error('wasm abort ' + msg);
    },
  },
});
const ex = inst.exports;
const mem = ex.memory;
const scratch = ex.scratchPtr();
ex.init();
ex.setPremoves(1);

const MOVE_NAME = [];
for (let f = 0; f < 6; f++) {
  for (const p of ['', '2', "'"]) MOVE_NAME.push('URFDLB'[f] + p);
}

const ids = readdirSync(I)
  .filter((d) => /^i\d{3}$/.test(d))
  .sort();
for (let k = 0; k < ids.length; k++) {
  const id = ids[k];
  const facelets = readFileSync(join(I, id, 'cube.txt'), 'utf8').trim();
  // Refresh the memory view each cube: the module may grow its memory.
  const memU8 = new Uint8Array(mem.buffer);
  for (let i = 0; i < 54; i++) memU8[scratch + i] = facelets.charCodeAt(i);
  const remaining = ids.length - k;
  let budget = Math.floor((GLOBAL_NODES - ex.totalNodes()) / remaining);
  if (budget < MIN_CUBE_BUDGET) budget = MIN_CUBE_BUDGET;
  if (budget > MAX_CUBE_BUDGET) budget = MAX_CUBE_BUDGET;
  const len = ex.solveCube(budget);
  const memU8b = new Uint8Array(mem.buffer);
  const moves = [];
  for (let i = 0; i < len; i++) moves.push(MOVE_NAME[memU8b[scratch + 64 + i]]);
  mkdirSync(join(O, id), { recursive: true });
  writeFileSync(join(O, id, 'solution.txt'), moves.join(' ') + '\n');
}
