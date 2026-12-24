# Does it always settle down? Stable equilibria and eight-cycles

## In short

Start with two positive numbers and make each new number from the last two with one fixed rule. Suppose the rule has a *resting point*: a number that repeats for ever once it appears twice in a row. Suppose also that the sequence settles down at the resting point whenever you start **close** to it. **Does it then settle down from every start?**

In 2016 A. M. Amleh and E. Drymonis conjectured: yes, for seven types of such rules. This is a natural thing to expect, and in most experiments it is what you see. **We show that it is true for one of the seven types, and that it can fail for the other six.** Here is a rule where it fails:

```math
x_{n+1}=\frac{(2000\,x_n+x_{n-1})\,x_n}{x_n\,x_{n-1}+200\,x_{n-1}}
```

Its resting point is 1801. Sequences that start close to 1801 settle down there. But the sequence that starts with 2 and 100 never does. It ends up repeating eight numbers:

**1.578, 7.379, 332.7, 56 332, 337 394, 11 973, 70.79, 3.353**, and again 1.578, …

![Two sequences made by the rule above, on a logarithmic scale. Left, the first 25 steps: both go up and down. Right, from step 40 000 on: the sequence that starts with 2, 100 repeats eight numbers between 1.6 and 337 394; the sequence that starts with 1000, 1000 stays at 1801](figure/cycles.svg)

The paper also settles two more conjectures of the same authors, one of them after a small change, and answers two open problems.

## The example by hand

Divide the top and the bottom of the rule by $`x_{n-1}`$. With x for the last number and y for the one before it, the rule is

```math
\text{new}=\frac{x\,(2000\,x/y+1)}{x+200} .
```

| y | x | x/y | new number |
|---:|---:|---:|---|
| 2 | 100 | 50 | 100 · 100 001 / 300 = 33 333.7 |
| 100 | 33 333.7 | 333.34 | 662 698 |
| 33 333.7 | 662 698 | 19.881 | 39 750.5 |
| 662 698 | 39 750.5 | 0.05998 | 120.36 |
| 39 750.5 | 120.36 | 0.003028 | 2.651 |
| 120.36 | 2.651 | 0.02203 | 0.5893 |
| **1801** | **1801** | **1** | 1801 · 2001 / 2001 = **1801** |

In a spreadsheet you see the eight numbers to about two digits after some 500 steps. Settling down at 1801 is much slower: near 1801 the distance falls by a factor of 10 only about every 9200 steps.

With 3000 in place of 2000 there are three possible ends: the resting point 2801, a cycle of **seven** numbers (start 2, 3), and a cycle of **eight** numbers (start 5, 500).

## The answers

All these rules have the form

```math
x_{n+1}=\frac{(\alpha x_n+\beta x_nx_{n-1}+\gamma x_{n-1})\,x_n}{Ax_n+Bx_nx_{n-1}+Cx_{n-1}}
```

with parameters ≥ 0 and positive starting numbers. The types have numbers: #13, for example, has β = A = 0 and the other four parameters positive. Source: *Eventual monotonicity in nonlinear difference equations*, International Journal of Difference Equations 11(2) (2016), 123–137, page 134.

| Question | Answer |
|---|---|
| **Conjecture 4.1:** if the resting point attracts all close starts, it attracts all starts (#13, #14, #22, #23, #24, #25, #27) | **True for #22**, and for #24 and #27 whenever αC ≤ γA and βC ≤ γB. **False for the other six types** for some parameters, each with an attracting cycle of eight numbers |
| **Conjecture 4.2:** if the resting point is a saddle, every sequence converges to it *monotonically*, or finally decreases to 0 or increases to infinity (#10, #21, #25, #27) | **True exactly for A ≤ α.** For A > α some sequences converge while they jump from side to side. **Without the word "monotonically" it is true for all parameters** |
| **Conjecture 4.3:** if every number is a resting point, every sequence has a finite limit (#14, #23, #25) | **True.** The limit can be 0 |
| **Open Problem 4.4:** what happens if there is no resting point? (#22, #23, #25, #27) | All sequences tend to 0, or all tend to infinity. **The start has no influence.** 0 if α + γ ≤ A + C and β ≤ B; infinity if both are reversed |
| **Open Problem 17.2** of Amleh, Camouzis and Ladas (2008): when does $`x_{n+1}=\frac{\alpha+\beta x_nx_{n-1}+x_{n-1}}{A+x_{n-1}}`$ have unbounded solutions? | Exactly if β > 1, or β = 1 and A ≤ 1. Only β = 1 was left by the authors |

## Why there are cycles

If β, γ and A are all 0, the rule is a known model from biology, *May's host-parasitoid equation*. In logarithmic coordinates it preserves area. Its resting point is not attracting: sequences near it circle around it. Among them are cycles that nearby sequences circle around in the same way, at least in the linear approximation.

Small positive β, γ or A make areas shrink a little. Then the resting point starts to attract, and **so do such cycles, for the same reason**. This is why the conjecture is natural and still can fail, and why, as far as we can see, it fails only in thin regions, close to May's equation. For #22 the limit is a different equation without such cycles, and the conjecture is true.

The cycles of May's equation are not our discovery. W. S. Sizer (2009) reports cycles of every length from 7 on, and none of the lengths 2 to 6. Which lengths occur seems to depend on α. We know that paper only from search results.

## What is proved, and how

- **By computer, with integer interval arithmetic:** the cycles, and that they attract. The six eight-cycles, and seven more cycles of lengths 7 to 10, are proved by two programs that were written separately and use different tests. In all 13 cases one of the programs also proves that the printed start leads to the cycle.
- **By hand:** everything else.
- **Status.** The notes behind the paper were refereed by a separate AI session with programs of its own. Then the paper and its programs were refereed by another AI session, which proved all 13 cycles, the cycle for Proposition 1 and the ends of all printed starts again by other methods. Neither found a gap in the proofs. Both asked for corrections, which are made; the last corrections were not refereed again. Nothing is checked in Lean, nothing is peer reviewed, and no human expert has read it.

## Guide

| Path | Contents |
|---|---|
| [paper/paper.pdf](paper/paper.pdf) | The draft paper, 11 pages. **Start here.** Section 4 has the cycles, Section 5 the reason |
| [check/disc.py](check/disc.py) | Program 1 for the cycles: a disc that is mapped into itself. It also follows the printed starts |
| [check/krawczyk.py](check/krawczyk.py) | Program 2 for the cycles: Krawczyk's test, trace and determinant. It also proves the cycle of May's equation that Proposition 1 needs |
| [check/identities.py](check/identities.py) | The identities of the paper, with exact fractions at random points |
| [check/orbits.py](check/orbits.py) | Tests of all theorems in floating point, the example, and how far the eight-cycles reach |
| [check/logs/](check/logs/) | Stored outputs, with all numbers of the cycles |
| [figure/figure.py](figure/figure.py) | Draws the picture |

## Check it yourself

```sh
sh check/run.sh        # about 20 seconds on one core, should end with ALL CHECKS PASS
cd paper && tectonic -X compile paper.tex
```

This needs Python 3.9 or later and no packages. The variable `PYTHON` selects the Python program. The proofs of the cycles depend on `disc.py` and `krawczyk.py`. The other two programs are tests, and no proof depends on them. They and the picture use floating point, so on another system a last digit can differ and `run.sh` then stops there, after the proofs.

## What is still open

- **How large can β, γ and A be** if there is an attracting cycle? In floating point the eight-cycles for α = 6, B = C = 1 disappear when these parameters reach about 1/1760 (#27) to 1/235 (#13).
- **Which lengths occur?** We have attracting cycles of 7, 8, 9 and 10 numbers.
- **For which parameters is Conjecture 4.1 true** for the six types?

## Credit and prior work

- **The equation, its types, the conjectures and Open Problem 4.4:** A. M. Amleh, E. Drymonis, [*Eventual monotonicity in nonlinear difference equations*](https://campus.mst.edu/ijde/contents/v11n2p1.pdf), Int. J. Difference Equ. 11(2) (2016), 123–137, and E. Drymonis, *On the global character of the difference equation, Part 1*, Comm. Appl. Nonlinear Anal. 21(4) (2014), 1–15. The proof of Conjecture 4.2 for A ≤ α uses the method of Theorem 2.1 of the first paper.
- **Open Problem 17.2:** A. M. Amleh, E. Camouzis, G. Ladas, [*On the dynamics of a rational difference equation, Part 2*](https://campus.mst.edu/ijde/contents/v3n2p1.pdf), Int. J. Difference Equ. 3(2) (2008), 195–225, page 218.
- **Cycles of May's equation:** W. S. Sizer, *Periodicity in the May's host parasitoid equation*, Adv. Stud. Pure Math. 53 (2009), 333–337, [doi:10.2969/aspm/05310333](https://doi.org/10.2969/aspm/05310333). Known to us from search results and a review only, so we may not report it exactly. There is a sequel: *Further instances of periodicity in May's host parasitoid equation*, Fasc. Math. 44 (2010), 115–121, of which we saw only a review.
- **A neighbouring equation:** for $`z_{n+1}=\frac{a+bz_n+cz_{n-1}}{A+Bz_n+Cz_{n-1}}`$ the answer to the question at the top is yes, according to the record of a Lean proof by Keito Takeyama ([Zenodo, December 2026](https://doi.org/10.5281/zenodo.25543073)). We read only the record.
- **Our draft on a neighbouring family:** [rational-recurrences-finite-limits](https://github.com/12fn/open-math-progress/tree/main/papers/rational-recurrences-finite-limits).

**What the searches found.** We found no earlier answer to these questions. The web, DataCite, Zenodo and arXiv were searched on 23 December 2026. Code and issues on GitHub were searched by the authors' names on the same day: nothing found. **Crossref and zbMATH could not be searched.**

**Not seen:** the 2014 paper of E. Drymonis, which settles some ranges of the parameters; the text of Sizer's paper; lists of papers that cite the two sources. An earlier answer could be there. If you know of one, please open an issue.

## Use of AI

The proofs, the programs, the refereeing, the prior-work audit and the writing were done by Claude models (Anthropic).

## Cite

See [CITATION.cff](CITATION.cff). Please also cite Amleh and Drymonis for the equation and the conjectures.

## Licence

Code, figure and logs: Apache 2.0 ([LICENSE](LICENSE)). Paper: CC BY 4.0 ([LICENSE-paper](LICENSE-paper)).
