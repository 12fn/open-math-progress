# Candy Nim: splitting the smallest pile can hurt the loser

**In plain English.** Candy Nim is Nim in which the players also want candies. Winning comes first, then collecting as many candies as possible. The value of a game is the loser's haul minus the winner's. Mani, Nelakanti, Rubinstein-Salzedo and Tholen asked whether the smallest of three piles can always be split, without carries, so that the value does not drop. If a "split" may include an empty pile, the answer is trivially yes. If the pile must really be split, the answer is **no**. The piles 12, 20, 24 have value 38, and the only possible split, 4 + 8, brings it down to 36.

> **Checking status (22 December 2026):** exact finite computation plus short paper arguments, by an AI agent. **Not checked in Lean.** A blind AI referee confirmed the counterexample by unrestricted search of all moves and the full table with its own program. It asked for fixes to the write-up. That referee was a separate session of the same AI model as the author. A second AI referee, from a different model family, worked without opening the first referee's report and wrote its own programs before opening ours. It found the mathematics sound and reproduced the full table. **No human expert has reviewed it.**

> **Prior-work audit (22 December 2026): partly known.** The paper already has one failing split. A game in which every genuine split fails was not found elsewhere, but priority is uncertain. The search of citing papers is incomplete, because OpenAlex refused the queries, and one 2022 work citing the preprint could not be identified.

**Source.** N. Mani, R. Nelakanti, S. Rubinstein-Salzedo, A. Tholen, "P play in Candy Nim", *Games of No Chance 6*, MSRI Publications 71 (2025), [Question 10.2, p. 430](https://library.slmath.org/books/Book71/files/GONC6-17.pdf#page=26).

> Suppose $G=[a,b,c]$ with $`a<b<c`$. Then for some $j>1$, do there exist $a_1,\ldots,a_j$ with
> ```math
> a=a_1+\cdots+a_j=a_1\oplus\cdots\oplus a_j
> ```
> such that the game
> ```math
> H=[a_1,a_2,\ldots,a_j,b,c]
> ```
> satisfies $V(H)\ge V(G)$?

## Exact statement

- **Empty piles allowed: yes, trivially.** The paper's Definition 2.7 permits empty piles. Then a = a + 0 works and changes nothing.
- **At least two nonempty parts: no.** A power of two cannot be split this way at all. Even when a genuine split exists, and even when the second player wins (the paper's main setting), [12, 20, 24] is a counterexample: V([12, 20, 24]) = 38 and V([4, 8, 20, 24]) = 36.

We tried every a < b < c ≤ 63 and every genuine split. A "failure" means that *every* genuine split lowers the value.

| Starting position | Splittable | Failures |
|---|---:|---:|
| Second player wins | 522 | 3 |
| First player wins, a > 0 | 30,726 | 264 |

The three failures where the second player wins are these.

| Piles | Only split | Value before | Value after |
|---|---|---:|---:|
| 12, 20, 24 | 4 + 8 | 38 | 36 |
| 24, 40, 48 | 8 + 16 | 90 | 80 |
| 24, 41, 49 | 8 + 16 | 90 | 88 |

If the first player may win, there are infinitely many failures. For example [12, 20, c] fails by 2 for every c ≥ 32. The first move there is forced and leads to [12, 20, 24], so this is the same counterexample again. We found no infinite family among second-player wins and do not predict one. For first-player wins we keep the same payoff, loser minus winner, although the paper concentrates on second-player wins.

## What was already known

- The [paper](https://library.slmath.org/books/Book71/files/GONC6-17.pdf#page=26) defines the game value and poses the question. **Its Remark 10.3 already gives a single split that fails:** [31, 42, 53] drops from 96 to 94 when 31 is split into 1 + 2 + 4 + 8 + 16. Other splits of 31 do better (15 + 16 gives 102), so that example leaves the question open.
- Proposition 10.1 shows that splitting 3 as 1 + 2 never lowers the value for [3, 4m, 4m+3] and [3, 4m+1, 4m+2].
- The authors' own repository [nmani2/candynim](https://github.com/nmani2/candynim) (`OptCandy` in `CandyNimAmount.py`) computes the winner's haul for any game. Checking the counterexample takes two evaluations of it.
- Candy Nim was introduced by Michael Albert (2004). The rule for who wins is Bouton's.

**Not found elsewhere:** a game in which *every* genuine split fails, the complete list of failures up to pile size 63, and, as an easy consequence, infinite families where the first player wins. **Priority is uncertain.** One 2022 work citing the preprint could not be identified, so we cannot rule out that it has this.

## Why it is true

Full account in [PROOF.md](PROOF.md). Sum equals XOR exactly when no binary digit is used twice, so genuine splits are the ways of dividing the binary digits of a into groups. Since 12 = 8 + 4 has only two, there is one split to test. The values 38 and 36 come from exact recursion over all positions. PROOF.md contains a short Python program that does this from the raw rules.

## Checks

| Check | Result |
|---|---|
| [raw.py](raw.py) | Raw rules, every legal move, no Nim theory: ten positions, including all three counterexamples above ([raw.txt](raw.txt)) |
| [candy.cpp](candy.cpp) | Computes the full table: 41,664 triples, 158,193 splits |
| [verify.cpp](verify.cpp) | Second program. Checks all 356,357 stored positions and every row of the table |
| [summary.py](summary.py) | Makes [summary.txt](summary.txt) and the list of failures [failures.csv](failures.csv) |
| [audit/review_nim.cpp](audit/review_nim.cpp) (written by the referee) | A third solver for the full table, plus raw play on 2,921 positions ([audit/nim.log](audit/nim.log)) |
| [audit/compare.py](audit/compare.py), [audit/stress.py](audit/stress.py) (referee) | Both tables agree entry by entry. The infinite families' forced first move is tested |

The two large tables, about 9 MB together, are regenerated by the programs and not stored here.

**Referee fixes applied.** The recursion now states its value when no candies are left. The inline program says that empty piles must be deleted first. A sentence separates first-player wins from the paper's conventions. All files the write-up mentions are now supplied or regenerated. The referee did not see verify.cpp or summary.py. It asked human reviewers to look first at what the question means by a split.

**Rerun.** `sh check.sh` takes under a minute on one core. It needs Python 3.10 or later and a C++17 compiler.

## Prior-work search, 22 December 2026

We searched the arXiv API, zbMATH Open, Zenodo, Crossref, OpenCitations, Left to Solve and the indexed web, and found no earlier answer. A [MathDB problem](https://mathdb.com/p/339279/the-extremal-windsor-move-conjecture-for-candy-nim-games) on Candy Nim concerns a different question. **Searches of citing papers were incomplete because OpenAlex refused the queries.** One 2022 citation of the preprint could not be identified. Semantic Scholar did not have the chapter's DOI and refused the preprint lookup. Crossref and OpenCitations showed no citations, which can miss preprints. We make no claim of priority.

## What is open

- Whether infinitely many second-player wins fail, and a description of all failures.
- Whether some condition on a (for example, at least four binary digits equal to one) guarantees a good split. We saw no failure of that kind up to 63.

## Use of AI

The result and programs were produced by an OpenAI GPT agent. A second session of the same model was the first referee. It refereed them blind and wrote the programs in `audit/`. The second referee was a separate Anthropic Claude agent. Another Claude agent applied the referees' fixes, split the referee's joint test script by topic, reran everything and wrote this page.
