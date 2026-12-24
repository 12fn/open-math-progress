# Which pairs of points have these distances?

## In short

Our cells have **two copies of each chromosome.** There are experiments that count how often two pieces of chromosomes touch each other. Pieces that are close together touch often. So from the counts one can try to find out how the chromosomes lie in space. But the two copies are nearly the same, and usually the experiment cannot tell them apart. For the pieces number 1 and number 2 it gives only one number, the total for all four combinations of a copy of piece 1 and a copy of piece 2.

As a question of geometry: there are n **pairs of points** in space. For any two pairs we know only one number, a sum of four terms, one for each distance between a point of the first pair and a point of the second. **Do these sums determine where the points are?** Of course one can move or mirror the whole picture, and the two points of a pair can change their names. We do not count these as different.

D. Cifuentes, J. Draisma, O. Henriksson, A. Korchmaros and K. Kubjas asked this question. They showed for the most common formula, in which each term is 1/(distance)², that 12 pairs in general position leave only **finitely many** possibilities. They asked what happens if the square is replaced by another power. Our answers, for points in general position:

| Number of pairs | What the sums tell |
|---|---|
| 11 or fewer | There are always infinitely many possibilities |
| 12 or more | Only finitely many, for **every** power, with two exceptions |
| 12 | **Sometimes two or more.** Proved for 1/(distance)², distance, (distance)³ and (distance)⁴ |
| 13 or more | **Exactly one,** for 1/(distance)² and for every power that is not one of 0, 2, 4, 6, 8, … |
| 14 or more | **Exactly one,** for **every** power, with the same two exceptions |

The two exceptions are the powers 0 and 2. There the sums never determine the points, however many pairs there are.

![Above, two different sets of twelve pairs of points. Below, a chart of the distance between the two points of each pair, which differs between the two sets](figure/two-solutions.svg)

*Two different solutions for 12 pairs in space, seen from one side. With the formula 1/(distance)² all 66 sums are the same. But for example the points of pair 7 are much farther apart in the second picture, and pair 3 lies in another direction. The chart shows the distances inside the pairs, which the sums do not contain.*

**This is mathematics about ideal data without noise: it does not say how well a reconstruction works with real measurements.**

**Status.** Draft, computer-assisted. **The proofs, and then the text of the paper, were refereed by two other AI sessions, which found no gap in the theorems.** Not in Lean. No peer review, no human expert. Details are [below](#status).

## A tiny example

Two pairs in the plane. The first pair is always (−1, 0) and (1, 0). The second pair has its centre at (3, 0). It stands upright, (3, 1) and (3, −1), or it lies flat, (2, 0) and (4, 0).

| Second pair | The four squared distances | Sum of the squares | Sum of 1/square |
|---|---|---|---|
| upright | 17, 17, 5, 5 | **44** | 2/17 + 2/5 = 0.518 |
| flat | 9, 25, 1, 9 | **44** | 1/9 + 1/25 + 1 + 1/9 = 1.262 |

If we add the squares, we get 44 both times. With squares one can turn each pair around its centre and no sum changes, so no number of pairs is enough. This is the exceptional power 2. With 1/square the two positions give different sums.

One sum does not tell much, of course. But 12 pairs give 66 sums, and up to motions of the whole picture 12 pairs in space are described by exactly 66 numbers.

## Is the second solution real?

The file [check/data/second_solutions.txt](check/data/second_solutions.txt) contains the points for four powers. The first configuration is given exactly, with three decimals. The second is given with 30 digits, and the program proves with exact bounds for all rounding errors that a true solution lies within 10⁻¹² of these numbers. If the points of the first configuration are moved a little, a second solution still exists. So this is not a rare accident. We do not know whether every configuration of 12 pairs has a second solution.

## How the proofs work

1. **Finitely many.** Let the two points of each pair come very close together. Then the problem becomes a system of linear equations in which the power appears in the simplest way possible, only to the first degree. An exact calculation modulo a prime number then settles all powers at once. For 22 pairs or more there is also a proof without a computer.
2. **Exactly one.** Take 12 of the pairs as a frame. The frame has finitely many possible shapes. Each further pair is then determined by the frame, and this gives a map from true positions to possible other positions. The sums for two further pairs, or the places where a term becomes infinite or has a corner, show that this map is a rigid motion. For the power −2 with 13 pairs we use some algebraic geometry.
3. **Not exactly one for 12 pairs.** The computer found second solutions, and interval arithmetic proves that they are real.

The paper has the same results for all dimensions from 2 on, with other numbers.

**When some points are known.** In the last section some points of the picture are already known, and one looks for a single pair. In space six known points leave finitely many positions for the pair. The authors of the question proved this for negative rational powers, and for powers above 2 they gave a sketch. We add the powers between 0 and 2, which they had left open. For the power 2 it is false. That *seven* known points leave only one position was conjectured by the authors and **proved by A. Korchmaros in 2024** for the power −2 ([arXiv:2403.00407](https://arxiv.org/abs/2403.00407)). For more powers it was proved **by Zixuan He** ([preprint of 3 December 2026](https://doi.org/10.5281/zenodo.24766715)) **and by Adam Henriksson** ([preprint of 4 December 2026](https://doi.org/10.5281/zenodo.24809997)). That is not our result. (Adam Henriksson and O. Henriksson, one of the authors of the question, are different names.)

## Files

| Path | Contents |
|---|---|
| [paper/paper.pdf](paper/paper.pdf) | The draft paper, 11 pages. **Start here.** The results are on the first two pages |
| [check/run.sh](check/run.sh) | Runs all checks and compares with the stored output [check/logs/check.log](check/logs/check.log) |
| [check/ranks.py](check/ranks.py) | The exact calculation modulo a prime, for the dimensions 2 to 8 |
| [check/second_solutions.py](check/second_solutions.py) | The proof with intervals that the second solutions exist |
| [check/data/second_solutions.txt](check/data/second_solutions.txt) | The points of the second solutions |
| [figure/figure.py](figure/figure.py) | Draws the picture |

## Check it yourself

```sh
sh check/run.sh        # less than a minute, should end with ALL CHECKS PASS
cd paper && tectonic -X compile paper.tex
```

This needs Python 3.9 or later and no packages. The variable `PYTHON` selects the Python program. If something is wrong, the script stops with the line `CHECKS FAILED` and a non-zero exit code. The programs are also given wrong data on purpose, which they have to refuse. **Two statements of the paper depend on these programs:** that 12 pairs are enough for finiteness (so also the numbers 13 and 14, and the numbers in the other dimensions up to 8), and that second solutions exist. The rest is proved by hand.

## Credit and prior work

- **The question, the model, and the case 1/(distance)² of finiteness with 12 pairs:** D. Cifuentes, J. Draisma, O. Henriksson, A. Korchmaros, K. Kubjas, *3D genome reconstruction from partially phased Hi-C data*, Bull. Math. Biol. 86 (2024), article 33, [doi:10.1007/s11538-024-01263-7](https://doi.org/10.1007/s11538-024-01263-7), [arXiv:2301.11764](https://arxiv.org/abs/2301.11764). With a short extra argument, their Theorem 2 already gives finiteness with 12 pairs for all powers outside *some* finite set. What we add to this is that the set consists of exactly 0 and 2, and the other dimensions. Their paper also has the theorem on six known points for negative powers.
- **The power 2 fails:** A. Belyaeva, K. Kubjas, L. J. Sun, C. Uhler, *Identifying 3D genome organization in diploid organisms via Euclidean distance geometry*, SIAM J. Math. Data Sci. 4 (2022), 204–228.
- **Six and seven known points, the power −2:** A. Korchmaros, *Configurations in the Euclidean space related to the 3D genome reconstruction problem from partially phased data*, [arXiv:2403.00407](https://arxiv.org/abs/2403.00407), March 2024 (version 2 has the title *System of equations and configurations in the Euclidean space*). The paper proves that six known points leave finitely many positions under two explicit conditions: no four of the known points lie in a plane, and no four of six certain spheres around them have a common point. It has an example with infinitely many positions for six points on a circle, and one with four solutions. It also proves the conjecture on seven known points. We read the statements and the examples of version 2, and did not check the proofs.
- **Seven known points, more powers:** Zixuan He, *Seven generic anchor readings determine the ambiguous unordered pair*, Zenodo, 3 December 2026, [doi:10.5281/zenodo.24766715](https://doi.org/10.5281/zenodo.24766715), for the power −2 and all rational powers below 0 or above 2 (we have read only the abstract); Adam Henriksson, Zenodo, 4 December 2026, [doi:10.5281/zenodo.24809997](https://doi.org/10.5281/zenodo.24809997), for all rational powers except 0 and 2.
- **The method of counting in the last section** is a case of the Finite Witness Theorem: T. Amir, S. J. Gortler, I. Avni, R. Ravina, N. Dym, NeurIPS 2023, [arXiv:2306.06529](https://arxiv.org/abs/2306.06529).
- **The paper of the question in Lean 4:** Google DeepMind, [formal-papers-2023](https://github.com/google-deepmind/formal-papers-2023), folder `arxiv/2301.11764`. By its description it contains the finiteness theorems of the paper, and it states the conjecture on seven known points as open.

**A general theory:** J. Cruickshank, F. Mohammadi, A. Nixon, S. Tanigawa, *Identifiability of points and rigidity of hypergraphs under algebraic constraints*, [arXiv:2305.18990](https://arxiv.org/abs/2305.18990). For the powers 4, 6, 8, … our sums are a case of their general setting, and there they show that finiteness is a question of the rank of a matrix, but they do not compute this rank for our sums. Their criteria for uniqueness are for measurements of other forms, so we do not see how to get our results from them.

**What we have not read:** the arXiv versions of the paper of the question, also the later ones; we used the journal version. The paper of Belyaeva and others, which we cite from there. Of the Lean version we have read only the description, and of the preprint of Zixuan He only the abstract. Two more preprints of Adam Henriksson, [10.5281/zenodo.25138119](https://doi.org/10.5281/zenodo.25138119) and [10.5281/zenodo.25367756](https://doi.org/10.5281/zenodo.25367756), were looked at. They are about other questions: rational distances to nine points, and drawings of planar graphs.

**What the searches found.** On 23 December 2026 DataCite, zbMATH, a list of citing papers and the web were searched, with few queries. Nothing was found on other powers or on uniqueness if no points are known. arXiv and Crossref could not be searched on that day. We make no claim to be the first. If you know of earlier work, please open an issue.

**What stays open here:** in space, uniqueness for 12 pairs and powers that are not close to −2, 1, 3 or 4, and for 13 pairs and the powers 4, 6, 8, …

## Status

- **The notes** behind the paper were refereed line by line by a second AI session with its own programs. It found no gap in the theorems and asked for small additions, which are included. It also found the second solutions for 12 pairs.
- **The second solutions** for the powers −2 and 1 were checked once more by a third session with another method (Newton's method with 60 digits): the 66 sums agree, and the distances inside the pairs differ.
- **When the paper was written,** every step was proved again, and the programs were written new. No step failed.
- **The text of the paper** was then refereed by a further AI session. It checked every proof line by line, found no gap, and asked for small additions, which are included. With its own programs it computed the ranks in space modulo two other primes, and proved the second solutions for the powers −2 and 4 again with exact fractions.
- Nothing is checked in Lean. No peer review, no human expert.

## Use of AI

The proofs, the programs, the search for prior work and the writing were done by Claude models (Anthropic).

## Cite

See [CITATION.cff](CITATION.cff). Please also cite Cifuentes, Draisma, Henriksson, Korchmaros and Kubjas for the question.

## Licence

Code, data, figure files and logs: Apache 2.0 ([LICENSE](LICENSE)). Paper: CC BY 4.0 ([LICENSE-paper](LICENSE-paper)).
