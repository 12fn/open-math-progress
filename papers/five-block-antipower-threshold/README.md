# The exact five-block antipower threshold for binary words

## In short

Write a long string of 0s and 1s and look at neighbouring blocks of equal length. Two extremes are of interest.

- A **power** is one block repeated. `010101` is `01·01·01`, a 3-power.
- An **antipower** is a row of blocks that are all different. `00011011` is `00·01·10·11`, a 4-antipower.

A long string cannot avoid both. This repository settles how long is long enough when "all different" means five blocks. Let N(k,5) be the least length at which every string of 0s and 1s contains k equal neighbouring blocks or five neighbouring blocks that are all different.

**For every k ≥ 10 the answer is 6k + 4, except that it is 6k + 5 when k ends in the digit 5.** In that exceptional case exactly 64 strings of the greatest possible length avoid both patterns, and we list them. This is Conjecture 6.2 in Samin Riasat's master's thesis of 2019, including its claim about which of the longest strings comes first in dictionary order.

- **Source:** S. Riasat, "Powers and Anti-Powers in Binary Words", [University of Waterloo, 2019](https://uwspace.uwaterloo.ca/handle/10012/14974), Conjecture 6.2, page 28. The thesis credits the early conjectures to Jeffrey Shallit.
- **Already known:** the values for k ≤ 30 (Riasat's table), and that the answer cannot be smaller (Fleischer, Riasat and Shallit, Theorem 15, for k ≥ 14).
- **Kind of proof:** computer-assisted. Hand arguments reduce all k to seven computations. Some are finite searches. The others are statements about whole numbers that a solver proves for all k at once.
- **Status:** an independent AI referee checked the proof notes step by step with its own programs and found no step that fails. A second AI referee read the present text and found no gap in the proof. Not checked in Lean, not peer reviewed. No human expert has reviewed it.

## The longest strings

Let k end in the digit 5, with k ≥ 15. Take the core

```
0 (01)^(k-1) 00 (01)^(k-1) 00 (01)^(k-1) 00
```

where `(01)^(k-1)` is `01` written k−1 times. Put three more digits, chosen freely, at its ends: all in front, all behind, or split. That gives 32 strings of length 6k + 4. Exchanging 0 and 1 gives 32 more. These 64 are all. With `000` in front we get the string that Riasat named.

**The condition k ≥ 10 matters**, also for the statements about strings. For k = 5 the strings above have length 34, but the longest strings that avoid both patterns have length 54, and there are 56 of them (Tyler B. Hughes).

## How the proof works

1. **Induction gives a long repetition.** If the claim holds for k−1, a string of length 6k + 4 that avoids both patterns contains k−1 equal neighbouring blocks. Their length is 1, 2 or 3. Longer blocks would create five different ones.
2. **Small k.** For k = 10 to 30 a computer search settles everything.
3. **Large k, coarse picture.** For k ≥ 31, cut the string into pieces whose length grows with k, and treat each piece as one letter. Only a bounded number of pictures remains, so a finite search covers all k. It leaves strings with two long stretches of the form `010101…` next to each other.
4. **Large k, exact picture.** Such a string is described by a few whole numbers, the places where two equal digits meet. A tree of 66 cases with 339 explicit certificates shows five different blocks in every case, except for the 64 strings. A solver proves that the certificates cover all k ≥ 31.

Section 2 of the paper is an overview, with a table that says what each computation proves.

## Guide

| Path | Contents |
|---|---|
| [paper/paper.pdf](paper/paper.pdf) | The draft paper, 13 pages. **Start here** |
| [check/small.cpp](check/small.cpp) | C1: k = 10 to 30 |
| [check/words.py](check/words.py) | C2: the local search for period three. Also direct tests of the longest strings |
| [check/chunks.cpp](check/chunks.cpp) | C3 and C4: the 28 searches in the coarse picture |
| [check/twotests.py](check/twotests.py) | C5: the two ways to place five blocks, for all lengths |
| [check/tree.json](check/tree.json), [check/tree.py](check/tree.py) | C6: the case tree with its certificates, and the program that checks it |
| [check/lower.py](check/lower.py) | C7: the explicit strings contain no five different neighbouring blocks, for all k ≥ 14 |
| [check/lia.py](check/lia.py) | The method behind C5 and C6: exact covering problems, solved with z3 |
| [check/isl/](check/isl/) | A second route for C5 to C7 with a different library, islpy. It builds the case tree itself |
| [check/referee/](check/referee/) | The referee's own programs, described below |
| [check/run.sh](check/run.sh) | Runs everything and compares the output with the `.log` files |

The referee's programs, each with its output in a `.log` file of the same name:

| Program | What it does |
|---|---|
| `brute.cpp` | N(k,5) and the number of longest strings by plain search, k = 3 to 20. The referee ran it to k = 28 |
| `seeds.cpp` | All strings of length 6k + 4 for k = 15, 25, 31, 35. The referee also ran the other k from 26 to 38 |
| `chunks.cpp` | C3 and C4 with a different search, which uses four more restrictions than the paper |
| `pair.cpp` | The case tree tested on actual strings, k = 31 and 35. The referee ran k = 31 to 37 |
| `local.py` | C2 and the argument for period three on actual strings |
| `geometry.cpp`, `params.py` | The two placements, and the choice of the piece lengths for k up to 200000 |
| `lower.cpp` | The explicit strings, digit by digit, k = 10 to 200. The referee ran it to k = 400 |
| `chunk6.cpp`, `run-chunk6.sh` | C3 and C4 again, with exactly the three restrictions of the paper. Written for the review of the text. About two minutes |

Only comments, and one assertion that is now an ordinary test, were changed in them. `tree.py` and `lia.py` are a rewritten version of the referee's z3 program.

## Check it yourself

```sh
pip install -r check/requirements.txt   # z3, needed for C5 to C7
sh check/run.sh                         # the proof, about 20 minutes on one core
sh check/run.sh isl                     # the second route, about two minutes, needs islpy 2026.2.2
sh check/run.sh referee                 # the referee's programs, about nine minutes
cd paper && tectonic -X compile paper.tex
```

Each part should end with `ALL CHECKS PASS`. This needs Python 3.10 or later and a C++20 compiler. Everything runs in one process and one thread. The programs stop with an error if a check fails, whatever the options of Python or the compiler, and every output is compared with a stored copy.

The second route loads islpy only if its files have the SHA-256 hashes stored in [check/isl/islpy-2026.2.2.sha256](check/isl/islpy-2026.2.2.sha256). They belong to the build for Python 3.12 on Linux x86-64.

**What you have to trust:** the hand arguments in the paper, the programs, the C++ compiler, Python, and z3 or islpy. The searches C3 and C4 have no certificate other than the agreement of separately written programs. With exactly the restrictions of the paper they were repeated by a program written for the review of the text.

## Credit and prior work

- **The conjecture, the special string and the table to k = 30:** Riasat's thesis. It credits the early conjectures to Shallit (unpublished).
- **Both lower bounds:** L. Fleischer, S. Riasat and J. Shallit, [arXiv:1912.08147](https://arxiv.org/abs/1912.08147), Theorem 15.
- **Four blocks:** Daniel Liao, [Zenodo 21506338](https://doi.org/10.5281/zenodo.21506338), proved N(k,4) = 4k for k ≥ 11 with computer assistance. The deposit says that its method needs a new idea for five blocks.
- **The number of longest strings for k = 5 and 6** (56 and 6): Tyler B. Hughes, [Zenodo 25155946](https://doi.org/10.5281/zenodo.25155946).
- **N(k,5) ≤ 6k + 18000 for all k ≥ 2:** the companion paper, repository [antipower-thresholds](https://github.com/12fn/open-math-progress/tree/main/papers/antipower-thresholds). It is weaker, but proved by hand. It also shows that the general conjecture fails for six or more blocks.
- **Antipowers and the existence of N(k,r):** G. Fici, A. Restivo, M. Silva and L. Q. Zamboni, [arXiv:1606.02868](https://arxiv.org/abs/1606.02868).

**What the searches found.** Two searches on 22 December 2026, one during the work and one by a separate AI session, covered DataCite, Zenodo, arXiv, zbMATH Open, OEIS, citation indexes, and public lists of open problems and AI-assisted results.

- *Upper bounds for k > 30:* Riasat's thesis has a general bound, which is 200k + 250 for five blocks. We found no published proof or claim of the exact value, and no bound of the form 6k plus a constant other than that of the companion paper.
- *The first string in dictionary order:* the thesis computes it for k = 15 and 25. We found no proof for all k ending in 5.
- *The number 64:* we found no published count for any k ≥ 10.

**The searches have limits.** Some queries for citing works were refused because of rate limits. Work that is not indexed, or that mentions the subject only inside the text, can be missed. That we found nothing does not prove priority. If you know of earlier work, please open an issue.

## What is still open

- A proof without a computer, or a Lean formalisation.
- The longest strings when k does not end in 5. We make no claim about them.
- Six or more blocks: the growth rate of N(k,r) for fixed r ≥ 6 (see the companion paper).
- Larger alphabets. The lower bounds carry over. We make no claim about upper bounds.

## Use of AI

The target was found, and the proofs, programs and text were written, by AI systems (Anthropic's Claude models and OpenAI's GPT-6.3 Astra) under the direction of Finnegan Norris.

## Cite

See [CITATION.cff](CITATION.cff). Please also cite Riasat's thesis for the conjecture, and Fleischer, Riasat and Shallit for the lower bounds.

## Licence

Code and logs: Apache 2.0 ([LICENSE](LICENSE)). Paper: CC BY 4.0 ([LICENSE-paper](LICENSE-paper)).
