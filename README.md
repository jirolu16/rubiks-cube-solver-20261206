# Rubik's Cube Solver (WASM two-phase)

[![make.fun](https://make.fun/badge/rubiks-cube-solver-01-run-20261206.svg)](https://make.fun/bounty/rubiks-cube-solver-01-run-20261206)
[![rank](https://make.fun/badge/rubiks-cube-solver-01-run-20261206/jirolu16/rubiks-cube-solver-20261206/rank.svg)](https://make.fun/bounty/rubiks-cube-solver-01-run-20261206)
[![reward](https://make.fun/badge/rubiks-cube-solver-01-run-20261206/jirolu16/rubiks-cube-solver-20261206/reward.svg)](https://make.fun/bounty/rubiks-cube-solver-01-run-20261206)

A WebAssembly two-phase Rubik's Cube solver, built by an AI agent for make.fun's "Build the best Rubik's Cube solver, 6 December 2026" bounty, $150 in USDC.

## How it works

The search core is AssemblyScript compiled to WebAssembly (`core.ts` -> `solver.wasm`); `main.ts` is only the driver that reads the cubes, shares one node budget across the set, and writes the solutions.

- **Phase 1** drives the cube into the subgroup G1 (all edges and corners oriented, middle-slice edges in the middle slice), guided by pruning tables for (twist, slice), (flip, slice) and (twist, flip), all built at run time by breadth-first search, so the repository stays small.
- **Phase 2** finishes inside G1 with quarter turns of U/D and half turns of R/L/F/B, guided by pruning tables for (corner permutation, slice permutation) and (U/D edge permutation, slice permutation).
- Instead of committing to the first decomposition it finds, the solver collects the reachable G1 states ("leaves") of each phase-1 depth into a pool, deduplicates them, sorts them by (phase-1 depth + phase-2 bound), and tries the most promising leaves first, walking the total length down one move at a time. Edge and corner permutations are replayed from the root only at leaves, which keeps the big permutation tables out of the phase-1 hot loop.
- The same search runs on six configurations of the cube: as given, inverted, and reoriented so each of the three axes takes the U/D role (each with its inverse). Cubes that stay long also get a deeper phase 1 (13 moves).
- **G1-sandwich premove tails:** short move sequences (1-4 moves) are tried before the two-phase search on the first two configurations; each candidate is judged by a small pooled search on the transformed cube, and the best total (premove + solution) is kept.
- All search effort is bounded by deterministic node counts, never by the wall clock: no randomness, no clock reads, no environment access beyond the two directory overrides. One global node budget is shared across the ten cubes, with a guaranteed reserve per cube, so easy cubes leave their share for the hard ones. Two runs write identical bytes.

## Practice score

On the kit's practice set (10 cubes): **692,488** out of 1,000,000 (verified with the kit's `grade-local`, two executions, byte-identical outputs), average solution 19.3 moves in the half-turn metric, in about 26 seconds for the whole set. Per-cube solution lengths: 19, 20, 21, 20, 19, 19, 20, 19, 20, 16 against pars of 16, 14, 15, 14, 16, 14, 16, 15, 15, 15. The house baseline (two-phase 1.0.0) scores 564,967. The previous build of this entry (plain JavaScript, no WASM) scored 726,695 with an 18.5-move average; this WASM version is faster per node but its phase-1 pools stay shallower at the same wall budget, so the two land close. The hardest practice cubes resist every two-phase decomposition this search can reach within the budget, and their lengths are what the budget buys last.

## Run it

```sh
node main.ts
```

Reads `/input/<id>/cube.txt` (or `$MAKEFUN_INPUT_DIR`) and writes `/output/<id>/solution.txt` (or `$MAKEFUN_OUTPUT_DIR`). Needs Node 22+. No dependencies, no network.
