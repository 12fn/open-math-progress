# On the integrity of Kneser graphs

## In short

Take n people and form **all committees of k people**. Two committees are linked if they share nobody. This network is the Kneser graph K(n, k).

**How cheaply can it be broken into small pieces?** We delete some committees. The cost is the number of deleted committees plus the size of the largest connected piece that is left. The smallest possible cost is called the **integrity** of the network.

One good way is to keep only the committees with one fixed person. Any two of them share this person, so nothing is linked any more, and the largest piece has size 1. M.J.P. Reinders conjectured in 2023, in a bachelor's thesis at Delft, that nothing is cheaper if k ≥ 2 and n ≥ 2k + 2:

```math
\text{integrity of }K(n,k)\;=\;\binom nk-\binom{n-1}{k-1}+1 .
```

- **For large n this is right.** It holds for all k ≥ 2 and n ≥ 8k.
- **For k = 2 and k = 3 it is always right.**
- **For n close to 2k it is false.** It fails for n = 2k + 2 and every k ≥ 4. The smallest counterexample is 10 people and committees of 4: the cost is at most **123**, and the conjecture says 127.
- **In between it is open.** The smallest open case is 11 people and committees of 4.

![For each k from 2 to 10 a bar along n. Black: the conjecture is false, for example n = 10 for k = 4 and n = 22 to 26 for k = 10. White: open, for example n = 11 to 17 for k = 4. Grey: true, from n = 6, 8, 18, 23 for k = 2, 3, 4, 5 and from 8k for larger k](figure/regions.svg)

The grey bars start earlier for k ≤ 5 because small cases were settled by a computer.

## The example by hand

Ten people, committees of 4. There are 210 committees. Call the people 1 to 6 the *insiders*.

**Keep every committee with at least three insiders.**

| Kept committees | How many |
|---|---:|
| exactly three insiders and one of 7, 8, 9, 10 | 20 · 4 = 80 |
| four insiders | 15 |
| together | **95** |

So 115 committees are deleted. When do two kept committees share nobody? Both have at least three of the six insiders. So both have exactly three, and the two triples together are all six insiders. For example, {1, 2, 3} goes only with {4, 5, 6}. Such a pair of triples belongs to 4 + 4 = 8 committees, and no piece can be larger. The cost is at most

```math
115+8=123<127 .
```

The same idea, "at least 3 of 6 people" or "at least 2 of 4 people", gives more counterexamples:

| n, k | "2 of 4" | "3 of 6" | conjecture |
|---|---:|---:|---:|
| 10, 4 | 125 | **123** | 127 |
| 12, 5 | 448 | **426** | 463 |
| 14, 6 | 1638 | **1526** | 1717 |
| 15, 6 | 2970 | **2898** | 3004 |

These numbers are upper bounds for the integrity. The true integrity of K(10, 4) is not known. We only know that it lies between 85 and 123.

## What is proved

| Statement | Proof |
|---|---|
| False if $`(n-3)(k-1)\ge(n-k-1)(n-k-2)`$, so for n = 2k + 2 and k ≥ 4, and for n = 2k + 3 and k ≥ 6 | by hand |
| For every c < 2.6902… false for all large k and 2k + 2 ≤ n ≤ ck | by hand |
| **True for all k ≥ 2 and n ≥ 8k** | by hand |
| True for k = 2 and all n ≥ 6 | by hand |
| True for k = 3 and all n ≥ 8 | by hand from n = 17, computer for 8 to 16 |
| True for k = 4 and all n ≥ 18 | by hand from n = 32, computer for 18 to 31 |
| True for k = 5 and all n ≥ 23 | by hand from n = 40, computer for 23 to 39 |

The computer parts use whole numbers and exact fractions only. A remark in the paper improves 8k to 7.4k; its last inequalities are also proved by a computer with exact fractions.

**The idea for n ≥ 8k.** Suppose that some other choice is cheaper. The eigenvalues of the network then show that the kept committees contain more than half of all committees with some fixed person. So few committees of this person are missing, but there must be even more kept committees without this person. These have so many links to the committees of this person that the largest piece becomes too large. The last step uses the theorem of Kruskal and Katona.

## The table in the thesis

The thesis has a table of integrity values computed with an integer program. All entries for k = 2 and k = 3 in the range of the conjecture agree with the theorem above. Two entries are upper bounds that can be improved: for (10, 4) from 127 to at most 123, and for (9, 4) from 57 to at most 56. The second one lies outside the conjecture. The thesis gives no solver log, and we do not know the cause. The entry 211 for (11, 4) is the conjectured value, and it is open whether it is right.

## Status

Draft. The notes behind the paper were refereed once by a separate AI session with its own programs. It found the proofs correct after one repair in a program, and its improvements are included. A second separate AI session then refereed the whole text of the paper, with the parts that were new in it: the remark on 7.4k, the case k = 5, the short form of one computer proof, the stored multipliers of the other one, and the short proof of the lower bound 85. It found no error in a proof, and its corrections of the wording are included. It confirmed the case k = 5 for all n from 23 to 39 with a second program, which uses floating-point numbers in one part. Nothing is checked in Lean. No peer review, no human expert.

## Guide

| Path | Contents |
|---|---|
| [paper/paper.pdf](paper/paper.pdf) | The draft paper, 7 pages. **Start here.** Section 2 has the example, Section 3 the other counterexamples, Section 4 the proof for n ≥ 8k, Section 5 small k, Section 6 a table and the open questions |
| [check/example.py](check/example.py) | The examples, by listing all committees and searching the pieces |
| [check/families.py](check/families.py) | The range of the counterexamples and the number 2.6902 |
| [check/proof.py](check/proof.py) | Tests of the formulas and numbers in the proof for n ≥ 8k. **Part of a proof:** the remark on 7.4k |
| [check/groups.py](check/groups.py) | **Part of a proof:** k = 3, n = 13 to 16; k = 4, n = 18 to 31; k = 5, n = 23 to 39 |
| [check/k3.py](check/k3.py), [check/k3.json](check/k3.json) | **Part of a proof:** k = 3, n = 8 to 12, with the stored multipliers |
| [check/logs/](check/logs/) | Stored outputs |
| [search/k3.py](search/k3.py) | How the multipliers were found. It needs numpy and scipy, and it is not needed for the proof |
| [figure/figure.py](figure/figure.py) | Draws the picture on this page |

## Check it yourself

```sh
sh check/run.sh        # about 15 seconds on one core, should end with ALL CHECKS PASS
cd paper && tectonic -X compile paper.tex
```

The checks need Python 3.10 or later and no packages. The variable `PYTHON` selects the Python program.

## What is still open

- Is the conjecture true for K(11, 4)?
- Where does it start to be true? For large k the answer lies between 2.69k and 7.4k.
- What is the integrity of K(10, 4), and which choices are best near n = 2k?

## Credit and prior work

- **The conjecture:** M.J.P. Reinders, *A Note on Integrity*, bachelor's thesis, Delft University of Technology, 2023, Conjecture 6.3 on page 36, in the [TU Delft repository](https://repository.tudelft.nl/). The upper bound is Corollary 5.34 there.
- **Integrity of graphs:** C. A. Barefoot, R. Entringer and H. Swart (1987).
- **Tools:** the theorems of Erdős, Ko and Rado, of Kruskal and Katona, and Hoffman's eigenvalue bound. The families "at least j of 2j" are close relatives of families of P. Frankl.
- **Neighbouring questions on Kneser graphs**, none of which covers integrity:
  - disjoint cross-intersecting families: P. Frankl and A. Kupavskii, [arXiv:1905.08123](https://arxiv.org/abs/1905.08123)
  - toughness: D. Park and others, [arXiv:2008.08183](https://arxiv.org/abs/2008.08183), and G. Li and W. Zhang, [arXiv:2611.32376](https://arxiv.org/abs/2611.32376)
  - dissociation number: B. Brešar and T. Dravec, [arXiv:2108.10801](https://arxiv.org/abs/2108.10801)

**What the searches found.** Web searches and DataCite on 23 December 2026 gave no paper on the integrity of Kneser graphs apart from the thesis. GitHub issues and pull requests were searched by topic on the same day, and nothing was found. zbMATH and Crossref could not be searched. Work that is not indexed, or that uses other terms, can be missed. If you know of earlier work, please open an issue.

## Use of AI

The proofs, the programs, the refereeing, the prior-work audit and the writing were done by Claude models (Anthropic).

## Cite

See [CITATION.cff](CITATION.cff). Please also cite the thesis of Reinders for the conjecture.

## Licence

Code, figure files, data and logs: Apache 2.0 ([LICENSE](LICENSE)). Paper: CC BY 4.0 ([LICENSE-paper](LICENSE-paper)).
