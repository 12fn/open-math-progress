# Constrained-degree percolation on regular trees: exact critical time and monotonicity

## In short

Think of an endless network of water pipes. Every pipe tries to open once, at a random time between 0 and 1. But every junction allows at most **k** open pipes. If a pipe tries to open at a junction that is already full, it stays closed for ever.

At first only small groups of pipes are connected. After some **critical time** there can be an endless connected system of open pipes. We look at networks shaped like a tree, in which every junction has one pipe up and **d** pipes down. **When is the critical time, and how does it depend on k and d?** (For k = 1 and 2 there is never an endless system. So let k be at least 3.)

Szymon Urban studied this in a bachelor's thesis (Groningen, 2024) and ended with two conjectures.

- **If k or d gets larger, the critical time gets smaller: yes.** This is Conjecture 2 of the thesis. We prove it for all 3 ≤ k ≤ d. This is the main result.
- **For a fixed k and very large d, the limit k no longer matters, so that d times the critical time tends to 1: no.** This is Conjecture 1. For each fixed k ≥ 3 this number grows from 1 to a constant that is larger than 1. For k = 3 the constant is 1.24378…

**The constants are not new.** They, a way to compute them, and their size for large k are due to Balázs Ráth, Márton Szőke and Lutz Warnke ([arXiv:2409.11747](https://arxiv.org/abs/2409.11747)), whose paper appeared a few months after the thesis. From there, the answer to Conjecture 1 is a short step.

![Left: two drawings of a small tree with eight numbered pipes. With at most 2 open pipes per junction, pipe 8 is open. With at most 3, pipes 5 and 6 open and pipe 8 is closed. Right: d times the critical time against d, for k = 3, 4 and 5. The three curves rise to the dashed limits 1.2438, 1.0411 and 1.0073](figure/percolation.svg)

**Status.** Draft. The notes behind the paper were refereed once, by a separate AI session with its own programs. The text of the paper was then refereed once by another AI session, again with its own programs. Nothing is checked in Lean. No peer review, no human expert.

## A small example: more room can close a pipe

It seems clear that a larger limit helps. But look at the eight pipes on the left of the picture. The numbers are the order in which they try to open.

| Pipe | At most 2 open pipes per junction | At most 3 open pipes per junction |
|---:|---|---|
| 1, 2, 3, 4 | open | open |
| 5 | closed, its lower end already has the pipes 1 and 2 | open |
| 6 | closed, its lower end already has the pipes 3 and 4 | open |
| 7 | open | open |
| 8 | **open** | **closed**, its lower end already has the pipes 5, 6 and 7 |

So the open pipes for the smaller limit are not simply a part of those for the larger limit. That is why the first statement above needs a proof. Figure 2 of the thesis has another example of this kind.

## The numbers

d times the critical time. The digits are cut off, and they are certain (interval arithmetic). Without a limit on the junctions the value is 1 for every d.

| d | k = 3 | k = 4 | k = 5 | k = 6 |
|---:|---:|---:|---:|---:|
| 3 | 1.06578303 | 1 | 1 | 1 |
| 4 | 1.10431964 | 1.00639255 | 1 | 1 |
| 5 | 1.12927960 | 1.01165267 | 1.00053459 | 1 |
| 6 | 1.14670508 | 1.01567622 | 1.00114466 | 1.00003675 |
| 10 | 1.18349863 | 1.02484660 | 1.00299116 | 1.00026674 |
| 20 | 1.21285393 | 1.03262942 | 1.00492136 | 1.00062284 |
| 100 | 1.23746927 | 1.03937525 | 1.00679440 | 1.00104351 |
| 1000 | 1.24315015 | 1.04095430 | 1.00725531 | 1.00115609 |
| **limit** | **1.24378463** | **1.04113111** | **1.00730741** | **1.00116901** |

## What is proved

Let $`t_c(d,k)`$ be the critical time.

| Statement | Range |
|---|---|
| An exact equation for $`t_c(d,k)`$, and no endless open system at the time $`t_c`$ itself | 3 ≤ k ≤ d + 1 |
| $`t_c(d,k+1)\lt t_c(d,k)`$ and $`t_c(d+1,k)\lt t_c(d,k)`$ | 3 ≤ k ≤ d |
| $`d\,t_c(d,k)`$ increases strictly in d, from 1 at d = k − 1 to a limit $`c_k\gt 1`$ | every k ≥ 3 |
| Upper and lower bounds for $`d\,t_c(d,k)-1`$ that hold for all d at once | lower bound for 3 ≤ k ≤ d, upper bound for 4 ≤ k ≤ d |
| The critical time of the random d-process is larger than 1/2, see below | every d ≥ 3 |

**The equation.** Write $`B(n,j,p)`$ for the probability of at most $`j`$ successes in $`n`$ independent trials with success probability $`p`$. Solve

```math
G'=B(d,k-1,G),\qquad h=B(d-1,k-2,G),\qquad P'=R+d\,h\,P,\qquad R'=-d\,h\,P'
```

from $`G=P=0`$, $`R=1`$. The critical time is the moment at which $`R`$ reaches 0. In Python:

```python
from math import comb

def scaled(d, k, n=4000):
    "d * t_c(T_d, k) for 3 <= k <= d + 1"
    low = lambda m, j, p: sum(comb(m, i) * p**i * (1 - p) ** (m - i) for i in range(j + 1))

    def slope(y, P, R):
        h = low(d - 1, k - 2, y / d)
        return low(d, k - 1, y / d), R + h * P, -h * (R + h * P)

    s, x, z = 1.28 / n, 0.0, (0.0, 0.0, 1.0)
    while z[2] > 0:
        middle = [a + s / 2 * b for a, b in zip(z, slope(*z))]
        old, x, z = z[2], x + s, [a + s * b for a, b in zip(z, slope(*middle))]
    return x + s * z[2] / (old - z[2])
```

This is [check/short.py](check/short.py). It uses the time multiplied by d, so the factor d in front of h is gone. `scaled(3, 3)` gives 1.06578.

**The idea of the proofs.** Follow the open pipes downwards from a junction. They form a family tree in which the type of a member is its opening time. The family can go on for ever exactly if the mean numbers of children, written as an operator, have largest eigenvalue above 1. For the first result we show that a larger k or d makes this operator larger at all times up to the old critical time. For the second we show that, after rescaling time by d, a larger d makes it smaller.

## The random d-process

Take n points and add connections between them in random order, but never more than d at one point. After about $`t_c(d)\cdot n`$ connections a giant connected piece appears. Without the limit d this happens at n/2 connections. In a draft of 2022 Lutz Warnke and Nick Wormald wrote that "it might be insightful to first prove" that $`t_c(d)\gt 1/2`$ for d ≥ 3. Ráth, Szőke and Warnke proved it for large d. The last section of the paper adds a short estimate that covers every d ≥ 3. **It depends on their results, and through them on a theorem in the draft of Warnke and Wormald.** The values start with 0.57719…, 0.51546…, 0.50293…, 0.50048… for d = 3, 4, 5, 6.

A remark in that section extends this to random limits at the points.

## Guide

| Path | Contents |
|---|---|
| [paper/paper.pdf](paper/paper.pdf) | The draft paper, 8 pages. **Start here.** Section 2 has the exact critical time, Section 3 the main result, Section 4 fixed k, Section 5 the size of the gap, Section 6 the random d-process |
| [check/short.py](check/short.py) | The critical time in a few lines, floating point |
| [check/critical.py](check/critical.py) | The critical times with certain error bounds, and the statements for all 3 ≤ k ≤ d ≤ 13 compared with them |
| [check/constants.py](check/constants.py) | The numbers used in the proofs with exact fractions, and tests of the inequalities on grids |
| [check/simulate.py](check/simulate.py) | A simulation from the definition, and the example above |
| [check/logs/](check/logs/) | Stored outputs |
| [figure/figure.py](figure/figure.py) | Draws the picture for this page and for the paper |

## Check it yourself

```sh
sh check/run.sh        # about 20 seconds on one core, should end with ALL CHECKS PASS
cd paper && tectonic -X compile paper.tex
```

This needs Python 3.10 or later and no packages. The variable `PYTHON` selects the Python program. **The proofs do not depend on the programs.** The programs give the digits in the tables, and they test the statements on examples.

## What is still open

- **The lattice.** Ivailo Hartarsky and Bernardo de Lima ask the same questions for the grid in d dimensions (Questions 4.1 and 4.4 and Conjecture 4.2 of [arXiv:2010.08955](https://arxiv.org/abs/2010.08955)). Our proofs use the tree and do not carry over.
- **The probability.** Does the chance that a given junction belongs to an endless open system also grow with k and with d, at every time? We only treat the critical time.
- **The random d-process.** Does its critical time always decrease in d? This is our question. It is true for d from 3 to 10 (interval arithmetic) and for all large d (Ráth, Szőke and Warnke).

## Credit and prior work

- **The conjectures:** S. Urban, *Constrained-degree percolation on d-ary trees*, bachelor's thesis, University of Groningen, 2024, [fse.studenttheses.ub.rug.nl/32909](https://fse.studenttheses.ub.rug.nl/32909/). It also has the first bounds of the right size for the critical time, and a careful numerical check of Conjecture 2 up to d = 100.
- **The model:** R. Teodoro, Ph.D. thesis, IMPA, 2014. On trees: B. N. B. de Lima, R. Sanchis, D. C. dos Santos, V. Sidoravicius, R. Teodoro, *The constrained-degree percolation model*, Stochastic Processes and their Applications 130 (2020), 5492–5509, [arXiv:2003.12813](https://arxiv.org/abs/2003.12813).
- **The constants, the spectral criterion in the limit, and the random d-process:** B. Ráth, M. Szőke, L. Warnke, *Local limit of the random degree constrained process*, Electronic Journal of Probability 31 (2026), [doi:10.1214/25-EJP1471](https://doi.org/10.1214/25-EJP1471), [arXiv:2409.11747](https://arxiv.org/abs/2409.11747). Our description of the open pipes as a family tree is of the same kind as theirs.
- **The giant piece in the random d-process:** L. Warnke, N. Wormald, *Phase transition in evolving random graphs with bounded degrees*, draft of 1 June 2022.

**What the searches found.** Searches of zbMATH, DataCite, Zenodo, the arXiv listing and the web on 23 December 2026 found no earlier proof or refutation of the two conjectures, and no proof for every d ≥ 3 of the statement on the random d-process. GitHub issues and pull requests were searched by topic on the same day, and nothing was found. Work that is not indexed, or that uses other terms, can be missed. If you know of earlier work, please open an issue.

## Use of AI

The proofs, the programs, the refereeing, the prior-work audit and the writing were done by Claude models (Anthropic).

## Cite

See [CITATION.cff](CITATION.cff). Please also cite Urban for the conjectures, and Ráth, Szőke and Warnke for the constants.

## Licence

Code, figure files and logs: Apache 2.0 ([LICENSE](LICENSE)). Paper: CC BY 4.0 ([LICENSE-paper](LICENSE-paper)).
