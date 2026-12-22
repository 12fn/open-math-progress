# How many pawns can a crowded queen placement need? (one or two queens below the maximum)

**In plain English.** Put many chess queens on a board and use pawns to block their lines, so that no queen attacks another. Some placements need more pawns than others. Chatham, Fricke and Skaggs asked for the placement that needs the most. On an odd board, say 7 × 7, at most 16 queens can be made safe in this way, and they fit in only one way: a regular grid. Doug Chatham already settled that full case. We settle the next two cases, with one or two queens fewer. The answer drops by exactly two pawns for each missing queen, and we list all placements that reach it. For even boards we prove an upper bound.

> **Checking status (22 December 2026):** hand proof, **not in Lean**, with exhaustive computer checks on small boards. Written and self-checked by one AI agent (OpenAI's GPT-6.3 Astra), then checked by an AI referee from a different model family (Anthropic's Claude) that wrote its own programs. The referee confirmed the formula and the list of placements, but found one false step in the proof of the list, and supplied the repair that is used here. **No human expert has reviewed it.**

> **Prior-work audit (22 December 2026): partly known.** The full odd board is due to Doug Chatham, and the lower bounds for one and two queens fewer follow from it. On odd boards we claim only the optimality and the equality cases for one and two queens fewer, as far as we found. On even boards, the upper bound, the restricted upper bound and the values found by search were not found elsewhere, and the lower bound is partly known.

## Exact statement

Source: R. D. Chatham, G. H. Fricke and R. D. Skaggs, *The Queens Separation Problem*, Utilitas Mathematica 69 (2006), 129–141, §5, open problem 4 (p. 6 of the [2004 manuscript](https://plouffe.fr/OEIS/archive_in_pdf/queenssep.pdf)):

> Consider the upper Queens separation number S_Q(m, n), which is the maximum number of Pawns required to separate some legal placement of m Queens on an n × n board.

A placement is *legal* if pawns can separate every attacking pair, which means that no two queens stand a king's move apart. For a legal placement, count the smallest number of pawns that blocks all attacks. S_Q(m, n) is the largest value of this count over all legal placements of m queens.

A board of side 2k − 1 holds at most k² queens. Write B = 3k² − 4k + 1.

**Theorem.** For every k ≥ 2,

```math
S_Q(k^2-1,\,2k-1)=B-2,\qquad S_Q(k^2-2,\,2k-1)=B-4 .
```

**Equality cases, for k ≥ 3.** Start with queens on all squares whose row and column are both odd.

- With one queen fewer, the placements that reach the maximum are exactly those where one queen on the edge of the board is removed. There are 4k − 4 of them.
- With two queens fewer, they are exactly those where two queens on the edge are removed that are not neighbours along the edge. With L = 4k − 4 there are L(L−1)/2 − L of them.

[PROOF.md](PROOF.md) also covers k = 2.

**Known before, by Chatham:** S_Q(k², 2k − 1) = B, with exactly one placement. The proof here includes it, so that it can be read on its own.

## Even boards

**Upper bound.** For every k ≥ 2 and d = 0, 1, 2,

```math
S_Q(k^2-d,\,2k)\ \le\ B+2k-2-d .
```

So for every legal placement of k² − d queens on a board of side 2k, that many pawns are enough. *Not found elsewhere.*

**Lower bound.** S_Q(k² − d, 2k) ≥ B − 2d. *Partly known.* For d = 0 the construction is Chatham's grid on the odd board. Placing that board in a corner of the even one gives B at once, a step that Chatham does not state. For d = 1 and 2 it is a short deduction from the same grid.

**Placements that use only k rows, or only k columns.** If k ≥ 3 and the k² queens are placed in this way, the maximum is exactly B. Chatham's grid attains this value. That no such placement needs more was *not found elsewhere*.

**Conjecture (not proved).** For k ≥ 3 the lower bound is the exact value. Exhaustive search supports it:

| Side | k² queens | k² − 1 queens | k² − 2 queens |
|---:|---:|---:|---:|
| 6 | 16 | 14 | 12 |
| 8 | 33 | 31 | 29 |
| 10 | 56 | 54 \* | not run |

\* From the referee's separate program only, over all 954,010,970 legal placements of 24 queens. The other entries were found by both the author's and the referee's programs.

These values were not found elsewhere. The numbers 16 and 33 also appear in Chatham's work, but for sides 5 and 7. On side 4 the pattern fails for four queens: the maximum is 6, not 5.

## What was already known

- **Doug Chatham** gave the full odd board: k² queens on side 2k − 1, with value 3k² − 4k + 1 and a unique placement. This is in slides of March 2015 (slide 8) and August 2015, and in *The Maximum Queens Problem with Pawns*, Recreational Mathematics Magazine (2016), pp. 97–98 and Fig. 3. Deleting corner queens from that grid gives the lower bounds B − 2 and B − 4. That paper asks for arrangements that need few pawns, which is a different question on even boards.
- **Chatham, Fricke and Skaggs** (2006) posed the question and studied the smallest number of pawns, which is a different problem.

**New as far as we found:** on odd boards, that B − 2 and B − 4 cannot be exceeded, and the lists of all placements that reach them. On even boards, the upper bound, the exact maximum for placements in k rows or columns, and the values in the table.

## Why it is true

Two neighbouring rows of the board hold at most k queens. With at most two queens missing, almost every pair of rows is full, and a full pair has all its queens in the odd columns. So the placement is close to the grid. A cheap set of pawns then separates it: fill the squares with even row and even column, and put one pawn in each horizontal and vertical gap. If a queen has moved off the grid, or if two removed queens are neighbours, or if a removed queen was not on the edge, a pawn can be saved.

## Check it yourself

```sh
sh check.sh        # under a minute
sh check.sh all    # also the referee's programs, except the longest search
```

The first form needs Python 3.10 or later and a C++17 compiler with 128-bit integers.

| Program | What it does |
|---|---|
| [tiny.py](tiny.py) | Every queen set and every pawn set on boards up to side 4, straight from the rules ([tiny.out](tiny.out)) |
| [brute.py](brute.py) | All legal placements on sides 1 to 7, 9 and 11, and 16 queens on side 8, with the equality cases ([brute.out](brute.out)) |
| [dense.cpp](dense.cpp) | Even sides 4 to 10 ([dense.out](dense.out)) |
| [audit/sq.cpp](audit/sq.cpp) (written by the referee) | A separate search. Values on every odd side from 3 to 15, and the list of equality cases on sides 5 to 15 ([odd.out](audit/odd.out)). Even sides 4 to 10 ([even.out](audit/even.out), [even-10-24.out](audit/even-10-24.out)) |
| [audit/steps.py](audit/steps.py) (written by the referee) | Builds the pawn sets used in the proof and tests them ([steps.out](audit/steps.out)) |
| [audit/repair.py](audit/repair.py) (written by the referee) | The repaired step on sides 5, 7, 9 and 11 ([repair.out](audit/repair.out)) |
| [audit/tiny_ref.py](audit/tiny_ref.py) (written by the referee) | Tests `sq.cpp` against the plain definition up to side 4 ([tiny_ref.out](audit/tiny_ref.out)) |

The hand proof for odd boards does not use the programs. All were rerun from this folder on 22 December 2026.

**The repair.** In the proof of the equality cases with two queens fewer, the first version saved a pawn at a square that can open a new attack. An example has k = 3 and queens at (1,1), (1,3), (2,5), (3,1), (3,3), (5,2), (5,5), with the pawn at (4,3) removed. The proof now chooses the square with care. The formula never depended on this step. A row count in the same proof also states now why no odd row is empty.

## Prior-work search, 22 December 2026

We searched DataCite, Zenodo, zbMATH Open, arXiv, MathWorld, Left to Solve, OEIS and the open web. This first search missed Chatham's result for the full odd board, which a later audit found. A further audit looked at the even boards, at Chatham's slides, papers and publication list, and at public claim boards and code repositories.

**Gaps.** OpenAlex was not available, and no complete list of citing papers was checked. Some follow-up papers could be read only in part. The question is quoted from the 2004 manuscript, not from the printed paper. We make no claim of priority beyond "not found".

## What is open or not covered

- The conjecture for even boards.
- Odd boards with three or more queens fewer, and the general open problem 4.
- A Lean proof.

## Use of AI

The proof and the main programs were written by an AI system (OpenAI's GPT-6.3 Astra). The programs in `audit/`, the repair and this page come from another (Anthropic's Claude). The work was directed by Finnegan Norris, who takes responsibility for the content. Please cite Chatham, Fricke and Skaggs for the problem, and Chatham for the full odd board.
