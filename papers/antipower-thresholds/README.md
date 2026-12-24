# Thresholds for powers and antipowers in binary words

## In short

Write a long string of 0s and 1s and look at neighbouring blocks of equal length. Two extremes are of interest.

- A **power** is one block repeated. `010101` is `01·01·01`, a 3-power.
- An **antipower** is a row of blocks that are all different. `00011011` is `00·01·10·11`, a 4-antipower.

A long string cannot avoid both. Let N(k,r) be the least length at which every string of 0s and 1s contains k equal neighbouring blocks or r neighbouring blocks that are all different. In a 2019 master's thesis, Samin Riasat conjectured that for each fixed r > 2 the answer is (2r−4)k, up to an error that does not grow with k.

**For six or more blocks the conjecture is false, and one short explicit string shows it. For five blocks it is true.** For large r, the correct multiple of k is close to r², not 2r.

- **Source:** S. Riasat, "Powers and Anti-Powers in Binary Words", [University of Waterloo, 2019](https://uwspace.uwaterloo.ca/handle/10012/14974), Conjecture 6.3. The thesis credits the early conjectures to Jeffrey Shallit.
- **Already known:** r = 3 (Riasat), r = 4 for k ≥ 11 (Daniel Liao, computer-assisted), and the lower bound (2r−4)k (Fleischer, Riasat and Shallit).
- **Status:** hand proofs, plus an exact computation for one table. An independent AI referee checked an earlier write-up step by step with its own programs and found no mathematical error. A second AI referee read the present paper line by line and found no mathematical error either. Its corrections to the wording are made. Not checked in Lean, not peer reviewed. No human expert has reviewed it.

## The results

1. **False for every fixed r ≥ 6.** N(k,r) ≥ ⌊r²/4⌋·k − ⌈r/2⌉ + 1 for all k ≥ r−1. For six blocks this is 9k − 2, against the conjectured 8k plus a constant.
2. **The multiple of k grows like r².** The lower limit of N(k,r)/k, as k grows, is at least r² − O(r^(3/2)·√log r) for large r. The table gives explicit values for small r.
3. **True for r = 5.** N(k,5) ≤ 6k + 18000 for all k ≥ 2. The constant is not optimized. For r = 4 the same method gives N(k,4) ≤ 4k + 4320, a hand proof of a weaker form of Liao's result.
4. **An upper bound for each r ≥ 6.** The upper limit of N(k,r)/k is at most (r−1)(r−3).
5. **The diagonal.** N(k,k) ≥ k·⌊k²/4⌋ for k ≥ 6, and N(k,k) ≥ k³ − O(k^(5/2)·√log k).

Bounds for the lower and upper limits of N(k,r)/k:

| r | 6 | 7 | 8 | 9 | 10 | 11 | 12 | 13 | 14 | 15 |
|---|---|---|---|---|---|---|---|---|---|---|
| Conjectured, 2r−4 | 8 | 10 | 12 | 14 | 16 | 18 | 20 | 22 | 24 | 26 |
| Lower bound | 10.5 | 18.4 | 20.8 | 30 | 36 | 56 | 64 | 72 | 81.25 | 120 |
| Upper bound, (r−1)(r−3) | 15 | 24 | 35 | 48 | 63 | 80 | 99 | 120 | 143 | 168 |

## Why it fails for six blocks

Take the string `001` repeated k−1 times, followed by `00`. Write it three times in a row. There are two places where copies meet.

- **No six different blocks.** At most two of six neighbouring blocks contain a meeting place. The other four lie inside a copy, where everything repeats with step 3. So a block there can begin in only three ways, and two of the four are equal.
- **No k equal blocks.** At most four zeros stand in a row, fewer than k when k ≥ 5, so the repeated block contains a one. Each copy has only k−1 ones, so k equal blocks would have to cross a meeting place. There the gap between ones is unusual (5 instead of 3). In a k-fold repetition each gap occurs at least k−1 times, but this one occurs only twice.

The string has length 9k − 3. Larger r works in the same way.

## Guide

| Path | Contents |
|---|---|
| [paper/paper.pdf](paper/paper.pdf) | The draft paper, 12 pages. **Start here**: the disproof is complete on the first two pages |
| [check/certificates.py](check/certificates.py) | Exact check of the table for r = 6 to 15 (Theorem 11) |
| [check/maxima.py](check/maxima.py) | For r = 6 to 13, no better value exists within the test of Section 3 |
| [check/brute.py](check/brute.py) | Builds 149 strings and tests every block in them directly |
| [check/referee/](check/referee/) | The first referee's own programs, described below |
| [check/run.sh](check/run.sh) | Runs everything and compares the output with the `.log` files |

The first referee's programs, each with its output in a `.log` file of the same name:

| Program | What it does |
|---|---|
| `words.cpp` (with `chk.hpp`) | Tests 1036 constructed strings for both patterns, and 4000 random variants for powers |
| `cells.cpp` | Recomputes the table and its optimality with separate code |
| `lemmas.py` | Builds the antipowers used in Lemmas 12 and 13 and tests Lemma 14 |
| `runs.cpp` | Tests the counting argument for five blocks |
| `prob.py` | Tests the probability bound and the constants behind the results for large r |
| `ext.cpp`, `adv.cpp` | Random searches for strings that would contradict the upper bounds. None was found. For r = 6 this is weak evidence, because the search did not even find strings as long as the constructed ones |
| `exact.cpp` | Exact values of N(k,r) for small k and r. `exact6.log` has N(5,6) = 84 and N(6,6) = 92 |

Only comments, two output labels and one test in `brute.py` were changed after the referee's report. That test now uses the full length of the strings, as the referee asked.

## Check it yourself

```sh
sh check/run.sh         # about two minutes on one core, should end with ALL CHECKS PASS
sh check/run.sh all     # also N(5,6) and N(6,6), about eight minutes in total
cd paper && tectonic -X compile paper.tex
```

This needs Python 3.10 or later and a C++20 compiler, and no packages. The table (Theorem 11) rests on `certificates.py` and `maxima.py`. All other results are proved by hand and do not depend on the programs.

## Credit and prior work

- **Conjecture and table of small values:** Riasat's thesis. It credits the early conjectures to Shallit (unpublished).
- **r = 3:** Riasat proved N(k,3) = 2k for k ≥ 7.
- **r = 4:** Daniel Liao, [Zenodo 21506338](https://doi.org/10.5281/zenodo.21506338), proved N(k,4) = 4k for k ≥ 11 with computer assistance. We did not rerun that proof.
- **Lower bounds (2r−4)k, and 6k+4 or 6k+5 for r = 5:** L. Fleischer, S. Riasat and J. Shallit, [arXiv:1912.08147](https://arxiv.org/abs/1912.08147).
- **Earlier diagonal bound 2k² − 2k:** A. Burcroff, [Electronic Journal of Combinatorics 25(4) (2018), P4.41](https://www.combinatorics.org/ojs/index.php/eljc/article/view/v25i4p41), Theorem 27, and [arXiv:1807.07945](https://arxiv.org/abs/1807.07945), Theorem 5.1.
- **N(6,6) = 92:** Tyler B. Hughes, [Zenodo 25155946](https://doi.org/10.5281/zenodo.25155946).
- **Antipowers and the existence of N(k,r):** G. Fici, A. Restivo, M. Silva and L. Q. Zamboni, [arXiv:1606.02868](https://arxiv.org/abs/1606.02868).
- **A different problem:** L. Eriksson, [Zenodo 24641744](https://doi.org/10.5281/zenodo.24641744), treats *abelian* antipowers, where blocks count as different only if their letter counts differ.

**What the searches found.** Three searches on 22 December 2026, one by us and two by separate AI sessions, covered DataCite, Zenodo, arXiv, zbMATH Open, OEIS, Semantic Scholar, citation indexes, and public lists of open problems and AI-assisted results.

- *Lower bounds, r ≥ 6:* the best published multiple of k that we found is 2r−4. We found no larger one for any fixed r ≥ 6, and no earlier disproof of Conjecture 6.3.
- *Five blocks:* the matching lower bound is Theorem 15 of Fleischer, Riasat and Shallit. We found no published upper bound with multiple 6, and no other proof of the conjecture for r = 5. The smallest multiple that we found stated in print is in Riasat's bound 200k + 250. The deduction in the next item also applies to five blocks and gives 15.
- *Upper bounds, r ≥ 6:* the published bounds have multiple r²(r−1)²/2. Existing arguments (Fici et al., Riasat's Lemma 3.2, and Liao's Theorem 6 once it is extended from four blocks to r) give r(r−2), a short deduction that we did not find stated anywhere. The bound here is (r−1)(r−3).
- *The diagonal:* the best published lower bound that we found is Burcroff's 2k² − 2k.

**The searches have limits.** Queries for citing works were rate-limited, and four citing works could not be identified (three for Fici et al., one for Burcroff). Work that is not indexed, or that mentions the subject only inside the text, can be missed. That we found nothing does not prove priority. If you know of earlier work, please open an issue.

## What is still open

- Whether N(k,r)/k has a limit for r ≥ 6, and its value. For r = 6 we know only that the lower and upper limits lie between 10.5 and 15.
- The order of N(k,k). The lower bound here is cubic, and the best upper bound we know (Burcroff) has order k⁵.
- The exact value for five blocks (Riasat's Conjecture 6.2). The bound here does not decide it, and our searches found no published proof. A computer-assisted proof, checked by AI referees only, is planned as a companion paper in the repository `five-block-antipower-threshold`.
- Larger alphabets. The lower bounds carry over. We make no claim about upper bounds, or about Burcroff's conjecture that N(k,k) does not depend on the alphabet.
- A Lean formalisation.

## Use of AI

The target was found, and the proofs, programs and text were written, by AI systems (Anthropic's Claude models and OpenAI's GPT-6.3 Astra) under the direction of Finnegan Norris.

## Cite

See [CITATION.cff](CITATION.cff). Please also cite Riasat's thesis for the conjecture, and Fleischer, Riasat and Shallit for the earlier lower bounds.

## Licence

Code and logs: Apache 2.0 ([LICENSE](LICENSE)). Paper: CC BY 4.0 ([LICENSE-paper](LICENSE-paper)).
