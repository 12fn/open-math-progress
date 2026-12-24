# First-fit deposition on finite graphs: the average density of a multilayer parking model

## In short

Cars arrive at random at a few parking sites in a row. A car needs its own site, and both neighbouring sites must be empty. If there is no room on the ground, it goes to the next layer above, and so on: **always to the lowest layer where it fits**. After a long time every low layer is full, in the sense that no further car fits in.

**How full are the high layers?** Two neighbours are never in the same layer, so on average they can be used at most half of the time each. Sjoert Fleurke and Aernout van Enter proved in 2013 that for three sites the centre site is used in half of the high layers. They conjectured the same for every finite number of sites, at least two.

- **On average over the layers: yes.** For every number of sites from 2 on, and for every site, the share of the first L layers in which this site is occupied tends to 1/2.
- **Layer by layer: still open** for five or more sites in a row, as far as we know. It could happen that the density keeps going up and down for ever, with the mean 1/2.
- **Four sites: solved exactly.** An inner site is occupied in layer r with probability 1/2 − C(2r, r)/4^(r+1). This is 3/8, 13/32, 27/64, … and it increases to 1/2.

![Left: eight numbered cars on four sites, stacked in five layers. Right: the density of the centre site against the layer. The exact curves for 3 and 4 sites rise to 1/2. The simulated curve for 5 sites first falls and then rises. The simulated curve for 25 sites stays near 0.44 for hundreds of layers and then rises](figure/first-fit.svg)

**Two texts were not available to us and must be compared with this work:** the thesis of Sjoert Fleurke (Groningen, 2011), and S. Fleurke and A. C. D. van Enter, *Time-dependent particle densities in finite particle deposition systems*, Int. J. Math. Comput. Methods 1 (2016), 268–275. They may contain some of the results.

**Status.** Draft. Two separate AI sessions refereed the notes behind the paper, each with its own programs. The present proof of the main theorem comes from the second of these sessions. A third session refereed the text of the paper, with its own programs. It found no error in the proofs and asked for changes in wording and in credit. The changed sentences have not been refereed again. Nothing is checked in Lean. No peer review, no human expert.

## An example by hand

Four sites. The cars arrive at the sites 2, 3, 1, 4, 1, 4, 2, 3, as in the left picture.

| Car | Site | What happens | Layer |
|---:|---:|---|---:|
| 1 | 2 | everything is free | 1 |
| 2 | 3 | layer 1 has a car at the neighbour 2 | 2 |
| 3 | 1 | layer 1 has a car at 2, but layer 2 only has one at 3 | 2 |
| 4 | 4 | layer 1 only has a car at 2, so there is room at the bottom | 1 |
| 5 | 1 | blocked in layers 1 and 2 | 3 |
| 6 | 4 | blocked in layers 1 and 2, but not by the car at 1 in layer 3 | 3 |
| 7 | 2 | blocked in layers 1, 2 and 3 | 4 |
| 8 | 3 | blocked in layers 1 to 4 | 5 |

A full layer on four sites is {1,3}, {2,4} or {1,4}. **There is a simple rule for when it is {1,4}.** List the cars at 1 and 2 in their order of arrival: 2, 1, 1, 2. List the cars at 3 and 4 in the same way: 3, 4, 4, 3. Go through both lists together. Add 1 for each car at 1, and subtract 1 for each car at 3. The totals are −1, 0, 1, 0. Layer r is {1,4} exactly if the r-th total is larger than all earlier ones and larger than 0. Here this happens only for r = 3, and layer 3 is indeed {1,4}. The totals form a random walk, and this gives the exact density of an inner site in layer $`r`$:

```math
\frac12-\frac1{4^{r+1}}\binom{2r}{r} .
```

## What is proved

| Setting | Result |
|---|---|
| Any finite graph with **local pooling**, cars arriving at given rates | The number of layers grows linearly, and its speed is the weighted fractional chromatic number |
| **Chordal graphs** (paths, trees, …) | They satisfy the condition. The speed is the largest total rate of a clique |
| Path with n ≥ 2 sites, equal rates | Speed 2, average density 1/2 at every site |
| Path with 4 sites | Exact density of every layer |
| Star: one hub and m ≥ 2 leaves | The hub density in every single layer tends to 1/2, with an explicit bound |
| Random points on an interval, no two closer than 2δ in one layer, no single point with positive probability | The number of layers divided by the number of points tends to an explicit constant, for uniform points 2δ |

**The idea.** Look at the sites whose highest car is at the very top. While the top moves up, the new layers contain only cars at these sites, and each new layer is full with respect to them. So every new layer costs a fixed weight of cars, and cars arrive at a known rate. This argument is close to one of Antonis Dimakis and Jean Walrand (2006) for the scheduling of queues, and the condition "local pooling" is theirs. For the limits we only use that a monotone function has a derivative almost everywhere.

## The conjectures of Fleurke and Dehling

Sjoert Fleurke and Herold Dehling studied the same rule in 2007 for random points, as a model for radio frequencies. Let F be the number of layers after n points on the interval from 0 to 1.

- **Law of large numbers, their formula (5).** True for points on an interval, if no single point has positive probability. The constant is explicit.
- **Their formula (6)** says that the constant, divided by 2δ, tends to a number above 1 as δ → 0. If n → ∞ comes first, for a fixed δ, as the formula is printed, the ratio is exactly 1. **If δ → 0 comes first, a number above 1 is plausible, and the authors may be right in that reading.** Their simulated value 1.31 is close to a long plateau near 1.3 that we see in our simulations. We do not decide this case.
- **Their formula (7)** is a central limit theorem centred at n times the constant. It fails for uniform points. If 1/(2δ) is a whole number k, this is the pigeonhole principle: cut the interval into k windows of length 2δ. One window has at least n/k points, and they all need different layers. So F is never below 2δn, and F − 2δn cannot be symmetric around 0. With another centring the question stays open for uniform points.

The densities need not grow from each layer to the next. The authors show this themselves in their Figure 4 for five sites, and they wrote "generally". So this is not a counterexample to their conjecture.

## Guide

| Path | Contents |
|---|---|
| [paper/paper.pdf](paper/paper.pdf) | The draft paper, 9 pages. **Start here.** Section 2 has the main theorem, Section 3 four sites and stars, Section 4 points on an interval, Section 5 the open questions |
| [check/exact.py](check/exact.py) | Densities of the first layers with exact fractions, compared with the formulas and with a printed table |
| [check/pathwise.py](check/pathwise.py) | The rule for four sites, for all orders of 9 cars and for long random orders |
| [check/pooling.py](check/pooling.py) | The hypothesis of the main theorem, for all chordal graphs on five labelled sites and for cycles |
| [check/height.py](check/height.py) | Short simulations as a test of the theorems |
| [check/logs/](check/logs/) | Stored outputs |
| [long/](long/) | The program for the long simulations, a script that runs all of them, and the stored outputs |
| [figure/figure.py](figure/figure.py) | Draws the picture for this page and for the paper |

## Check it yourself

```sh
sh check/run.sh                # a few seconds on one core, should end with ALL CHECKS PASS
sh long/run.sh some/directory  # a few minutes and 1 GB of memory, writes new outputs to compare with long/logs
cd paper && tectonic -X compile paper.tex
```

The checks need Python 3.10 or later and no packages. The variable `PYTHON` selects the Python program. The long simulations need a C++17 compiler. **The proofs do not depend on any program.**

## What is still open

- **Single layers** for five or more sites in a row.
- **Long even cycles.** The condition fails there. In our simulations (four runs each, no error bars) the density stays near 0.464, 0.452 and 0.449 for 10, 12 and 40 sites in a circle, and not near 1/2. We have no proof.
- **The plateau.** On long rows the density stays near 0.45 for a long time before it rises to 1/2. We do not know what happens on an infinite row.
- **Points on an interval** when δ → 0 comes first.

## Credit and prior work

- **The parking model and the question:** S. Fleurke, A. C. D. van Enter, *Analytical results for a small multiple-layer parking system*, [arXiv:1306.1054](https://arxiv.org/abs/1306.1054).
- **Points and frequencies:** S. Fleurke, H. Dehling, *The sequential frequency assignment process*, 12th WSEAS Conference on Applied Mathematics, Cairo 2007, 280–285.
- **Local pooling:** A. Dimakis, J. Walrand, *Sufficient conditions for stability of longest-queue-first scheduling*, Advances in Applied Probability 38 (2006), 505–521, [doi:10.1239/aap/1151337082](https://doi.org/10.1239/aap/1151337082). Section 4.9 there notes it for trees, and so for paths. Other papers from the same field treat further classes of graphs, see the paper.
- **Models with screening:** S. R. Fleurke, M. Formentin, C. Külske, [arXiv:1003.4599](https://arxiv.org/abs/1003.4599). S. Fleurke and A. C. D. van Enter, *Multiple-layer parking with screening*, [arXiv:1508.05351](https://arxiv.org/abs/1508.05351), compute the densities for three sites with screening.

**What the searches found.** Searches of the web, Crossref, zbMATH and DataCite on 23 December 2026 found no proof of these statements. GitHub was searched by name and topic, code and issues, on the same day, and nothing on this question was found. Two Lean projects there treat other questions on sequential parking. Work that is not indexed, or that uses other terms, can be missed. If you know of earlier work, please open an issue.

## Use of AI

The proofs, the programs, the refereeing, the prior-work audit and the writing were done by Claude models (Anthropic).

## Cite

See [CITATION.cff](CITATION.cff). Please also cite the authors of the models and of the condition, as listed there.

## Licence

Code, figure files and logs: Apache 2.0 ([LICENSE](LICENSE)). Paper: CC BY 4.0 ([LICENSE-paper](LICENSE-paper)).
