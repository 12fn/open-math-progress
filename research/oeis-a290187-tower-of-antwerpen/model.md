# A290187: rules, model, and how the OEIS terms differ from the minimum

## Rules as stated in the entry (https://oeis.org/A290187/internal, read 2026-12-18)

- Name: "Minimum number of moves to rearrange a Tower of Hanoi puzzle with 3 colors. There are 3 rods
  with n discs in descending sizes. On the first rod there are n red discs, on the 2nd n blue discs and
  on the 3rd n white ones." Offset 1. Keywords nonn,more. Author Bodo Zinser, Jul 23 2017.
- Data: 5, 23, 68, 168, 377, 801, 1657, 3377, 6825, 13729, 27545, 55185.
- Comment: "The task is to rearrange the discs so that red ones go to rod 2, the blue ones to rod 3 and
  the white ones to rod 1. Sequence lists the number of minimum moves needed to rearrange the discs."
  and "I have written a program to find the minimum moves, it might be improved for higher values."
- Zinser's attached note (a290187.txt): "you are not allowed to move to a rod where the highest disc is
  smaller than the disc you want to move", and: "I had no full research and only a helpful algorithm
  (hoping this was the best)".
- Linked cut-the-knot page: "The only restriction for a move is that a bigger disk can't be placed on top
  of a smaller one." Anderson's algorithm page there: "Equal size disks are OK to stack."

So: one disc per move, top to top, never onto a strictly smaller disc, equal sizes may stack, fixed
goal (cyclic shift of the three stacks). The entry's own n = 2 example begins 31, which puts a size-1
disc on a size-1 disc, so equal stacking is intended.

## Model used (scripts/model.py, scripts/bfs.c; details in proof.md §1)

Position = one of 60 arrangements for each size, 60^n positions. A size-s disc moves i → j iff it is the
uppermost size-s disc on i and all smaller discs are on the third rod. This is the model of an earlier survey program
(that program, `tricolor.py`, not included, uses explicit stacks with the test `top size < moved size → illegal`); the two agree.

The mirrored goal (red → rod 3, blue → rod 1, white → rod 2) has the same minimum: swapping rods 2, 3
together with the colours blue, white fixes the start and exchanges the two goals.

## Checks

| check | result |
|---|---|
| both OEIS examples replayed (`oeis_check.py`) | legal, reach the goal, 5 and 23 moves |
| own exhaustive BFS over all 60^n positions (`bfs.c`), n = 1..5 | 5, 22, 62, 150, 334; all positions reachable; eccentricity of the start 5, 22, 66, 155, 340 |
| earlier survey program `tricolor.py` rerun, n ≤ 3 | 5, 22, 62 |
| earlier survey outputs for n = 5, 6 (not included) | 334 (ecc 340, agrees with mine), 710; n = 6 not rerun |
| number of optimal solutions (`count_opt.py`) | 3, 30, 12 for n = 1, 2, 3; the literature gives 3 and 30 (lit.md) |
| explicit 22-move solution for n = 2 | 21 31 32 12 12 12 13 23 23 23 21 21 31 31 31 32 12 12 12 13 21 23 |

n = 6 was not rerun here (my BFS would need ~93 GB); a(6) = 710 now follows from the theorem in proof.md.

## How the OEIS terms differ

| n | OEIS | true minimum | excess |
|---|---|---|---|
| 1 | 5 | 5 | 0 |
| 2 | 23 | 22 | 1 |
| 3 | 68 | 62 | 6 |
| 4 | 168 | 150 | 18 |
| 5 | 377 | 334 | 43 |
| 6 | 801 | 710 | 91 |
| 7 | 1657 | 1470 | 187 |
| 8 | 3377 | 2998 | 379 |
| 9 | 6825 | 6062 | 763 |
| 10 | 13729 | 12198 | 1531 |
| 11 | 27545 | 24478 | 3067 |
| 12 | 55185 | 49046 | 6139 |

- The definition is not ambiguous: name and comments say "minimum". The data are the lengths produced by
  Zinser's heuristic (Zinser's note says so), i.e. upper bounds. Only a(1) is the minimum.
- The OEIS terms equal 27·2^(n−1) − 8n − 15 for n = 2 and for all n from 5 to 12; at n = 3, 4 that expression
  gives 69, 169 against the listed 68, 168. Leading constant 13.5·2^n against the optimal 12·2^n. I did not
  reimplement Zinser's heuristic.
- Anderson's cut-the-knot algorithm (gather, two shifts, spread) is different again and longer:
  18·2^n − 8n − 18 by the subagent's derivation from the page (the page states no count; not replayed here).
