# Grasshoppers on the corners of an icosahedron

## In short

The **icosahedron** is a solid with 12 corners and 20 equal triangles. If you cut off its corners, you get the pattern of a football. Put a grasshopper on every corner. A grasshopper may **jump over another one**. It lands on the other side, at the same distance. There is no other move. They may jump as often as they like, and they may land anywhere in space.

Can they end up on the corners of a **larger** icosahedron?

- On the corners of a **square** this is impossible: four grasshoppers can never reach a larger square. The same is true for the cube.
- J. Pach and G. Tardos conjectured that it is possible for the icosahedron, and also for the **dodecahedron**, the solid with 20 corners and 12 pentagons.
- **Yes, it is possible.** We give lists of **32 jumps** for the icosahedron and **43 jumps** for the dodecahedron. In both cases the new solid is 2 + √5 = 4.236… times as large, and one grasshopper never moves.
- **No smaller enlargement is possible.** The factors that can occur are exactly 4.236…, its square, its third power, and so on.

The conjecture itself follows in a line from a theorem of Pach and Tardos, once one makes the right observation, so it may have been noticed before. What we add is the best factor and the short lists.

![Left, the icosahedron with its corners numbered from 0 to 11. Right, the small icosahedron at the start and the large one at the end, with corner 0 in common](figure/icosahedron.svg)

**Status.** Draft. The proofs are by hand, the lists are checked by a small program with exact numbers. The conjecture and both theorems are also proved in Lean 4 ([lean/](lean)). No peer review, no human expert. Details are [below](#status).

## An example by hand

Three grasshoppers sit on a line, at 0, at 1 and at p = 1.618…, the **golden ratio**. It has the property p · p = p + 1.

| Jump | a | b | c |
|---|---|---|---|
| start | 0 | 1 | 1.618 |
| b over a | 0 | −1 | 1.618 |
| b over c | 0 | **4.236** | 1.618 |
| c over b | 0 | 4.236 | **6.854** |

To jump over a neighbour, double the place of the neighbour and subtract your own place: 2 · 1.618 + 1 = 4.236, and 2 · 4.236 − 1.618 = 6.854. Now compare the start and the end: 4.236 / 1 = 6.854 / 1.618 = 4.236. So **three jumps have enlarged the whole picture by the factor 4.236**, which is p · p · p = 2 + √5.

In the regular pentagon, and so also in our two solids, the golden ratio is everywhere: a diagonal of a regular pentagon is p times as long as a side. That is why the same thing works there.

**Why it does not work for the square:** if the grasshoppers start on the crossings of a square grid, they always stay on crossings. Every jump can be undone by the same jump. So if they could reach a larger square, they could also reach a smaller one from there. But on the crossings there is no square smaller than one cell.

## The two lists

Here p = 1.618… is the golden ratio and q = 1/p = p − 1 = 0.618… "8 over 6" means that grasshopper 8 jumps over grasshopper 6. Each grasshopper keeps its number. Grasshopper 0 never jumps. No grasshopper lands on a place where another one sits. We do not claim that the lists are the shortest.

### Icosahedron, 32 jumps

<!-- list icosahedron -->

Start positions:

| | | | |
|---|---|---|---|
| 0 = (0, 1, p) | 1 = (p, 0, 1) | 2 = (1, p, 0) | 3 = (0, 1, -p) |
| 4 = (-p, 0, 1) | 5 = (1, -p, 0) | 6 = (0, -1, p) | 7 = (p, 0, -1) |
| 8 = (-1, p, 0) | 9 = (0, -1, -p) | 10 = (-p, 0, -1) | 11 = (-1, -p, 0) |

Jumps, row by row from left to right:

| No. | | | | | | | | |
|---|---|---|---|---|---|---|---|---|
| 1–8 | 8 over 6 | 6 over 2 | 8 over 10 | 2 over 4 | 6 over 5 | 9 over 1 | 9 over 3 | 2 over 3 |
| 9–16 | 3 over 7 | 3 over 10 | 3 over 9 | 9 over 4 | 9 over 5 | 1 over 4 | 1 over 5 | 4 over 10 |
| 17–24 | 4 over 7 | 4 over 11 | 7 over 0 | 9 over 0 | 9 over 11 | 7 over 8 | 7 over 3 | 5 over 0 |
| 25–32 | 5 over 2 | 5 over 7 | 11 over 0 | 10 over 0 | 10 over 6 | 11 over 1 | 11 over 5 | 10 over 11 |

<!-- end of list -->

The first jump takes grasshopper 8 from (−1, p, 0) over (0, −1, p) to (1, −2 − p, 2p).

### Dodecahedron, 43 jumps

<!-- list dodecahedron -->

Start positions:

| | | | |
|---|---|---|---|
| 0 = (1, 1, 1) | 1 = (1, -1, 1) | 2 = (1, 1, -1) | 3 = (1, -1, -1) |
| 4 = (-1, 1, 1) | 5 = (-1, -1, 1) | 6 = (-1, 1, -1) | 7 = (-1, -1, -1) |
| 8 = (0, p, q) | 9 = (p, q, 0) | 10 = (q, 0, p) | 11 = (0, -p, q) |
| 12 = (-p, q, 0) | 13 = (q, 0, -p) | 14 = (0, p, -q) | 15 = (p, -q, 0) |
| 16 = (-q, 0, p) | 17 = (0, -p, -q) | 18 = (-p, -q, 0) | 19 = (-q, 0, -p) |

Jumps, row by row from left to right:

| No. | | | | | | | | |
|---|---|---|---|---|---|---|---|---|
| 1–8 | 2 over 10 | 2 over 13 | 10 over 8 | 6 over 4 | 10 over 16 | 15 over 0 | 6 over 17 | 15 over 19 |
| 9–16 | 4 over 9 | 4 over 12 | 16 over 9 | 16 over 5 | 14 over 1 | 14 over 19 | 1 over 8 | 1 over 11 |
| 17–24 | 13 over 7 | 13 over 15 | 7 over 5 | 7 over 9 | 7 over 15 | 15 over 6 | 9 over 5 | 9 over 17 |
| 25–32 | 5 over 12 | 5 over 3 | 12 over 8 | 12 over 11 | 5 over 12 | 8 over 11 | 8 over 18 | 11 over 12 |
| 33–40 | 12 over 0 | 12 over 8 | 3 over 6 | 6 over 0 | 6 over 8 | 19 over 15 | 19 over 3 | 17 over 2 |
| 41–43 | 17 over 13 | 18 over 14 | 18 over 6 |  |  |  |  |  |

<!-- end of list -->

## Replay them yourself

```sh
python3 replay.py                # both lists, short
python3 replay.py icosahedron    # every jump, and all places at the end
```

Python 3 is enough. The program calculates without rounding: a number a + b·p is stored as the two whole numbers a and b.

## How the proof works

1. **Only the differences count.** Take all arrows from one corner to another, and everything that you get by adding and subtracting them. Call this collection L. A jump does not change L. It moves a grasshopper by twice an arrow of L.
2. **The golden ratio fits.** If all arrows of L are made p times as long, the result is L again, because a side of a pentagon becomes a diagonal.
3. **Why 4.236.** The number p · p · p = 1 + 2p is 1 plus twice something. So the enlargement by this factor moves every corner by twice an arrow of L, which is just what jumps can do. A lemma of Pach and Tardos says that such a change can really be made by jumps.
4. **Why not less.** A factor that can occur must be a power of p. Sort the corners by what stays the same in every jump, that is, their place up to twice an arrow of L. The arrow from a corner to the opposite corner plays a special role in this sorting, and it has to be kept. The first and the second power of p do not keep it, the third does.

## Files

| Path | Contents |
|---|---|
| [paper/paper.pdf](paper/paper.pdf) | The draft paper, 5 pages. **Start here.** Section 2 has the enlargement, Section 3 the proof that no other factor is possible |
| [lists/](lists) | The two lists as text files: [icosahedron.txt](lists/icosahedron.txt), [dodecahedron.txt](lists/dodecahedron.txt) |
| [replay.py](replay.py) | Replays the lists |
| [check/run.sh](check/run.sh) | Runs all checks and compares with the stored output [check/logs/check.log](check/logs/check.log) |
| [check/check.py](check/check.py) | Checks the lists with separate code, and tests the steps of the proofs. It also notices planted errors |
| [lean/](lean) | The proof in Lean 4, with its own check |
| [figure/figure.py](figure/figure.py) | Draws the picture |

## Check it yourself

```sh
sh check/run.sh        # a few seconds, should end with ALL CHECKS PASS
cd paper && tectonic -X compile paper.tex
```

This needs Python 3.9 or later and no packages. The variable `PYTHON` selects the Python program. If something is wrong, the script stops with a line `CHECKS FAILED` and a non-zero exit code. It checks:

- that the start positions are really the corners of the two solids, and that the jumps lead to the enlarged solid, corner by corner. Every list with one jump left out, turned round, doubled or changed is noticed as wrong,
- the description of L in the paper, the sorting of the corners, and the possible powers of p up to the twelfth,
- the proof of the enlargement, carried out step by step. This gives longer lists, of 95 and 471 jumps,
- that the tables on this page and in the paper agree with the lists.

**The proof that no other factor is possible does not depend on any program.**

## Credit and prior work

- **The game, the method and the conjecture:** J. Pach, G. Tardos, *Where have all the grasshoppers gone?*, Amer. Math. Monthly 131(3) (2024), 204–212, [doi:10.1080/00029890.2023.2284611](https://doi.org/10.1080/00029890.2023.2284611), [arXiv:2211.03870](https://arxiv.org/abs/2211.03870). On page 10 of version 2: "Problem 5.3. For which Platonic solids T can we start the above game at the vertices of T and arrive at a similar but larger configuration, using legal moves?" and "We conjecture that starting from the vertices of either of the remaining two Platonic solids, the dodecahedron or the icosahedron, one can arrive to a similar but larger configuration by a series of legal moves."
- **How close the conjecture is to their own theorem:** Theorem 1.2 of that paper says when a larger copy can be reached. Together with point 2 above it gives the conjecture in a line. Their proof even leads to the factor 2 + √5. What we add is the proof that no smaller factor is possible, and the short lists.
- **The pentagon:** the same paper enlarges the regular pentagon by 2 + √5 with 14 jumps. Our paper shows that this factor is the smallest possible there, too. The authors thank F. Brunck for the question about the pentagon. The question for regular polygons was also a problem of the 2022 Miklós Schweitzer Competition. Its published solution does not mention solids.
- **A later paper on the same game:** J. Pach, G. Tardos, *Is the space of reachable particle configurations dense?*, 2025, [arXiv:2507.22471](https://arxiv.org/abs/2507.22471). It shows when the grasshoppers can come as close as one likes to every arrangement. On our two solids they can, so they can come close to a solid of any size. But the conjecture asks for an exact copy, and exact copies exist only for the factors named above. The later paper does not mention the Platonic solids or the conjecture.
- **The square:** a problem of A. K. Kovaldzhi from the Moscow Mathematics Olympiad 1994.
- **The paper of Pach and Tardos in Lean 4:** Google DeepMind, [formal-papers-2022](https://github.com/google-deepmind/formal-papers-2022), folder `arxiv/2211.03870`. It states the conjecture as open.

**What we have not read** for this work: the version printed in the Monthly, which may differ from version 2 on arXiv; and the Lean files of Google DeepMind, of which we have read only the description.

**What the searches found.** On 23 December 2026 DataCite, zbMATH and the web were searched, with few queries. No proof of the conjecture was found. arXiv was not searched systematically, Crossref was not searched, and we have no list of papers that cite Pach and Tardos. We make no claim to be the first. If you know of earlier work, please open an issue.

**What stays open here:** the smallest number of jumps.

## Status

- **First version:** an AI session found lists of 14148 and 7064 jumps for the factor 17.94…, the sixth power of the golden ratio.
- **Second version:** another AI session, asked to check the first one, found the two theorems and the short lists. A third session replayed the lists.
- **When the paper was written,** every step was proved again from the beginning. No step failed. A count by computer in the second proof was replaced by a proof by hand.
- **The text of the paper was refereed by another AI session.** It read every proof, replayed both lists from the printed tables with its own program, and found no gap. It corrected a side remark and asked for changes in the wording and in the references.
- **Lean:** the conjecture for both solids and both theorems are proved in Lean 4 with Mathlib, with the three standard axioms only. For the second theorem the Lean proof goes another way than the paper. Details are in [lean/README.md](lean/README.md).
- No peer review, no human expert.

## Use of AI

The proofs, the programs, the search for prior work and the writing were done by Claude models (Anthropic).

## Cite

See [CITATION.cff](CITATION.cff). Please also cite Pach and Tardos for the game, the method and the conjecture.

## Licence

Code, lists, figure files and logs: Apache 2.0 ([LICENSE](LICENSE)). Paper: CC BY 4.0 ([LICENSE-paper](LICENSE-paper)).
