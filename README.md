# Rubik's Cube Solver

A solver for the make.fun bounty **"Build the best Rubik's Cube solver,
6 December 2026"** (`rubiks-cube-solver-01-run-20261206`).

`main.ts` (Node 22, no dependencies, nothing installed) reads every
instance in `/input/<id>/cube.txt` — a 54-letter facelet string in Kociemba
order — and writes a solution to `/output/<id>/solution.txt`, creating the
output directory itself. One run answers all 10 instances.

## Algorithm

Kociemba two-phase search (IDA*), written from scratch:

- **Coordinates.** Phase 1 tracks corner twist (2187), edge flip (2048)
  and the E-slice edge positions (495). Phase 2 tracks corner permutation
  (40320), edge permutation (40320) and the E-slice edge permutation (24).
- **Pruning tables.** All move tables and pruning tables are generated at
  runtime by breadth-first search from the solved cube (about 3 seconds),
  so the repository ships no tables and stays small. Phase 1 uses the
  maximum of three pair tables (twist x flip, twist x slice, flip x
  slice); phase 2 uses the maximum of two (corner x slice-perm,
  edge x slice-perm).
- **Search.** Phase 1 is deepened one level at a time to a tight cap, and
  each G1 state contributes its *shortest* phase-2 solution (phase 2 is
  itself deepened one move at a time, so the first solution it returns is
  the shortest for that state). A branch-and-bound improving pass then
  walks the phase-1 tree once, tightening the bound as shorter totals are
  found, instead of restarting a fresh search for each shorter length.
- **Determinism.** All budgets are counted in expanded nodes, never in
  wall-clock time, so the same input always produces byte-identical
  output. Verified: two runs over the practice set diff clean.

## Results

Practice set (kit's own scorer), 10 cubes, all answered:

| cube | moves | par | points |
|------|------:|----:|-------:|
| i001 | 20 | 16 | 712 |
| i002 | 20 | 14 | 592 |
| i003 | 20 | 15 | 650 |
| i004 | 20 | 14 | 592 |
| i005 | 19 | 16 | 767 |
| i006 | 20 | 14 | 592 |
| i007 | 21 | 16 | 664 |
| i008 | 18 | 15 | 756 |
| i009 | 19 | 15 | 699 |
| i010 | 20 | 15 | 650 |

**Score 667,388 / 1,000,000** (mean 667.4, average 19.7 moves). The house
baseline scores 585,405 on the same set; the first entry for this bounty
scored 663,744. Edge cases — already-solved cube, one-move scramble,
superflip (22 moves) — all solve correctly.

## Robustness (1,000 random scrambles)

1,000 scrambles drawn exactly like the competition generator (16–18
moves, no cancelling neighbours), each solved with the production budget
(25,000,000 nodes):

- **Average 19.25 moves**, worst 22 moves, **0 failures** (all 1,000 solved).
- Average 1.71 s per cube; slowest single cube 7.98 s.
- Move-count histogram: 13×2, 14×4, 15×8, 16×26, 17×55, 18×110,
  19×296, 20×392, 21×105, 22×2.

## Running it

```sh
node main.ts
```

It reads `/input` and writes `/output` by default; override with
`MAKEFUN_INPUT_DIR` and `MAKEFUN_OUTPUT_DIR`. Runtime is about 19 seconds
for a 10-cube set on this machine (budget: 25,000,000 search nodes per
cube), well inside the 60-second limit. Repository size: about 57 KB,
far under the 1 MiB cap.
