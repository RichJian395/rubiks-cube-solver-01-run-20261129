# Kociemba Two-Phase Rubik's Cube Solver

A Rubik's Cube solver written for make.fun's
["Build the best Rubik's Cube solver, 29 November 2026" bounty](https://make.fun/bounty/rubiks-cube-solver-01-run-20261129)
($175 in USDC). It answers a whole set of 10 scrambled cubes in one run,
as short as it can in the half-turn metric.

## How it works

Herbert Kociemba's two-phase algorithm:

- **Phase 1** drives the cube into the subgroup G1 (corners and edges
  oriented, the four middle-slice edges in the middle layer) with any of
  the 18 moves, guided by two pruning tables (slice+twist, slice+flip).
- **Phase 2** solves inside G1 with the 10 moves U, U2, U', D, D2, D',
  R2, L2, F2, B2, guided by two more pruning tables (sorted slice +
  corner permutation, sorted slice + U/D edge permutation).

All four pruning tables are built at run time by breadth-first search;
nothing is shipped but source code. The search runs phase 1 at a fixed
depth, rising from 0, and tries phase 2 at each G1 position it reaches,
keeping the shortest solution found within its node budget. The cube is
also solved from its inverse and the shorter of the two directions is
kept. Move order follows the usual restriction (never the same face twice
running, opposite faces only in the order U D, R L, F B).

The search is cut off by node budgets only: no wall clock, no randomness,
no network, no environment input. Two runs write byte-identical files.

## Run it

```sh
MAKEFUN_INPUT_DIR=path/to/input MAKEFUN_OUTPUT_DIR=path/to/output node main.ts
```

`main.ts` is the whole program (Node 22+, no dependencies, no install
step). It reads `cube.txt` (a 54-letter facelet string, Kociemba order
U, R, F, D, L, B) from each `<id>/` under the input directory and writes
`solution.txt` (space-separated moves) to each `<id>/` under the output
directory.

## Results (practice set, official kit scorer)

| | Score |
|---|---|
| This solver | **658,266** |
| House baseline (two-phase 1.0.0) | 564,967 |

Solution lengths on the practice set: 16, 21, 18, 21, 19, 20, 20, 19, 21,
21 (10/10 solved, ~5 s for the set, limit 60 s).

## License

MIT. See [LICENSE](LICENSE).
