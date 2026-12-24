# Correlation of paths in random orientations of G(n,p)

## In short

A town has n places. Between every two places there is, with chance p, a **one-way street** (otherwise none), and a coin decides its direction. Pick three places a, s and b. Somebody tells you that there is a route from a to s. **Does this make a route from s to b more likely?**

One reason says no: a street that leads into s does not lead out of s. Another reason says yes: a route from a to s is a sign of a town with many streets that are well connected. In 2010 Sven Erick Alm, Svante Janson and Svante Linusson proved which reason wins in very large towns, computed the chances for small ones, and stated conjectures. **We prove two of them, with the help of a computer:**

- **If every second street exists (p = 1/2), the answer is yes for every town with 6 or more places.** For 3, 4 and 5 places it is no.
- **For 8 or more places and every p, the effect is always larger than its limit for very large towns,** which is (2p − 1)/3 in the right unit (see below). For 7 places this is false.

![Left: the relative covariance for p = 1/2 against n. It is negative for n = 3, 4, 5, positive from 6 on, largest at 12 and then falls to 0. Right: the relative covariance against p for n = 3, 5, 8, 12, 30 with the dashed line (2p-1)/3. The curves for 8, 12 and 30 are above the line, those for 3 and 5 cross it](figure/covariance.svg)

**Try it by hand: three places and all three streets (p = 1).** There are 8 ways to choose the directions:

| a–s | s–b | a–b | route a to s? | route s to b? |
|---|---|---|:---:|:---:|
| a→s | s→b | a→b | yes | yes |
| a→s | s→b | b→a | yes | yes |
| a→s | b→s | a→b | yes | no |
| a→s | b→s | b→a | yes | no |
| s→a | s→b | a→b | no | yes |
| s→a | s→b | b→a | no | yes |
| s→a | b→s | a→b | yes | yes |
| s→a | b→s | b→a | no | no |

A route from s to b exists in 5 of 8 cases, which is 62.5%. If there is a route from a to s, which also happens in 5 cases, it exists in 3 of 5 cases, which is 60%. So here the answer is *slightly less likely*. For p = 1/2 the chance of a route from s to b is:

| places | 3 | 4 | 5 | 6 | 7 | 8 | 10 | 12 |
|---|---:|---:|---:|---:|---:|---:|---:|---:|
| without knowing anything | 29.7% | 35.4% | 42.1% | 49.7% | 57.9% | 66.0% | 80.1% | 89.4% |
| if there is a route from a to s | 26.3% | 33.5% | 41.6% | **50.3%** | **59.0%** | **67.2%** | **80.9%** | **89.7%** |

([check/example.py](check/example.py) computes both tables.)

- **What "proved" means here.** The proof is *computer-assisted*. The structure and the case of large n·p are proved by hand. The rest are exact polynomials for n ≤ 75, a grid with proved rounding, and interval arithmetic that covers all larger n at once. There are two programs for each of these parts. They rest on the same lemmas, and the two programs for the grid use the same recursion (Section 8 of the paper says how independent they are). It is **not formally verified**.
- **What is not ours.** The key comparison with undirected percolation follows in one line from a lemma of Svante Linusson (2009).
- **Status.** The notes behind the paper were refereed once by a separate AI session with programs of its own. It found no error in the theorems and asked for corrections, which are made. The text of the paper and all programs were then refereed by another AI session, also with programs of its own. It found no error in the theorems and asked for small corrections, which are made. Nothing is checked in Lean, nothing is peer reviewed, and no human expert has read it.

## What is proved

Let $`a\nrightarrow s`$ mean that there is no directed path from a to s. The *relative covariance* of the source paper is

```math
R_n(p)=\frac{P(a\nrightarrow s,\ s\nrightarrow b)-P(a\nrightarrow s)\,P(s\nrightarrow b)}{P(a\nrightarrow s,\ s\nrightarrow b)} .
```

It is divided by the chance that *both* routes are absent. It is positive exactly when a route from a to s makes a route from s to b more likely. The authors proved that it tends to (2p − 1)/3 for every fixed p > 0.

1. **Conjecture 6.4** of [arXiv:0906.0720](https://arxiv.org/abs/0906.0720) is true: $`R_n(p)>(2p-1)/3`$ for all n ≥ 8 and all p from 0 to 1. For n = 7 it fails, exactly for p between about 0.6166 and 0.7890. For n = 3 to 6 it fails from about p = 0.47 to 0.52 on.
2. **Conjecture 6.5** is true: $`R_n(1/2)>0`$ for all n ≥ 6. At n = 3, 4, 5 the covariance is −0.01001, −0.00667 and −0.00223.
3. For every n ≥ 6 the covariance is positive **for all p from 1/2 to 1**.

## Why it is true

*Step 1: forget the directions.* Colour each pair of places "open" with chance p/2, without directions. The set of places that can be reached from a has the same law as the connected component of a (McDiarmid 1981). Linusson's lemma extends this to two disjoint sets, and it gives

```math
P(a\nrightarrow s,\ s\nrightarrow b)\ \ge\ t_n=P(a,s,b\text{ are in three different components}).
```

This is true for every finite graph. So it is enough to prove an inequality on undirected percolation,

```math
4y\,t_n>3f_n^2,\qquad y=1-\frac p2,\qquad f_n=P(a\nrightarrow s),
```

and this holds for all n ≥ 11 and all p. (For n = 8, 9, 10 the exact chances are used instead.)

*Step 2: the main terms cancel.* For large n·p two places are separated mostly because one of them has no open pair. So $`f_n\approx2y^{n-1}`$ and $`t_n\approx3y^{2n-3}`$, and both sides of the inequality are $`12y^{2n-2}`$, for every p. What is left is

```math
4y\,t_n-3f_n^2\approx y^{3n-6}\bigl[4-40u+(24n-36)u^2\bigr],\qquad u=\frac p2 .
```

At p = 1 the bracket is 6n − 25. For n = 30 the two sides differ only by a factor of about 1.0000002. So the proof keeps the cancelling part as an exact sum of positive terms and estimates only the rest.

*Step 3: all cases.* With $`x=-n\ln y`$ (about np/2) Table 1 of the paper lists which pairs (n, x) are proved by hand, by exact polynomials, by the grid, and by bounds for all large n at once, and shows that there is no gap.

## Guide

| Path | Contents |
|---|---|
| [paper/paper.pdf](paper/paper.pdf) | The draft paper, 9 pages. **Start here.** Section 2 has the comparison, Section 3 the cancellation, Section 6 the hand proof, Section 7 the table of cases |
| [check/exact.py](check/exact.py) | Exact polynomials for n ≤ 75, and all statements about n ≤ 10 |
| [check/second/sturm.py](check/second/sturm.py) | Second program for n ≤ 10, with another recursion and Sturm's theorem |
| [check/grid.cpp](check/grid.cpp) | The grid, with rounding down and up |
| [check/second/grid.cpp](check/second/grid.cpp) | Second program for the grid from n = 76 on, by the AI referee |
| [check/second/pieces.py](check/second/pieces.py) | Together with `grid.cpp` and the hand proof: a second way for n = 11 to 75 |
| [check/regions.py](check/regions.py), [check/second/regions.py](check/second/regions.py) | The bounds for all large n at once: two programs with different arithmetic and partly different estimates |
| [check/hand.py](check/hand.py) | The constants of the hand proof |
| [check/lemmas.py](check/lemmas.py) | Tests of all lemmas against exact values. Not a part of the proof |
| [check/logs/](check/logs/) | Stored outputs |
| [figure/figure.py](figure/figure.py) | Draws the picture. The numbers are in [figure/data.txt](figure/data.txt) |

## Check it yourself

```sh
sh check/run.sh         # about 1 minute on one core, should end with ALL CHECKS PASS
sh check/run.sh full    # about 2 minutes: also the exact polynomials up to n = 75 and the second grid
cd paper && tectonic -X compile paper.tex
```

This needs g++ with C++17, and Python 3.9 or later with mpmath and numpy. The variable `PYTHON` selects the Python program. The grid needs a `long double` with a 64-bit mantissa, as on x86 processors. **Do not compile with `-ffast-math`.** The programs refuse to compile in both cases.

**What the short check covers.** At least one program for every part of the proof. For n ≤ 45, and for the bounds for all large n, it runs both.

**What the programs do not show.** They verify inequalities. That these imply the theorems is proved in the paper. The compiler, the processor and the interval arithmetic of mpmath are trusted. Everything ran on one machine.

## Credit and prior work

- **The question, the limit and the conjectures:** S. E. Alm, S. Janson and S. Linusson, "Correlations for paths in random orientations of G(n,p) and G(n,m)", Random Structures & Algorithms 39 (2011), 486–506, [doi:10.1002/rsa.20358](https://doi.org/10.1002/rsa.20358), [arXiv:0906.0720](https://arxiv.org/abs/0906.0720). The conjectures are quoted from pages 13 and 14 of the second arXiv version. The journal version was not compared.
- **The case p = 1:** S. E. Alm and S. Linusson, "A counter-intuitive correlation in a random tournament", [arXiv:0906.0240](https://arxiv.org/abs/0906.0240).
- **The comparison with percolation:** S. Linusson, "A note on correlations in randomly oriented graphs", [arXiv:0905.2881](https://arxiv.org/abs/0905.2881), Lemma 2.2, which extends a lemma of C. McDiarmid (1981).
- **Small p:** S. E. Alm, S. Janson and S. Linusson, "First critical probability for a problem on random orientations in G(n,p)", [arXiv:1304.2016](https://arxiv.org/abs/1304.2016).
- **Another pair of events:** for any graph, the events that s reaches a and that s reaches b are positively correlated: B. Narayanan, *Connections in randomly oriented graphs*, Combin. Probab. Comput. 27 (2018), 667–671, [arXiv:1609.01003](https://arxiv.org/abs/1609.01003). A stronger form is due to F. Bienvenu, [arXiv:1711.08815](https://arxiv.org/abs/1711.08815). We read only the abstracts.

**What the searches found.** AI sessions searched arXiv, zbMATH, DataCite, Zenodo and the web on 23 December 2026 and found no proof of the two conjectures. Issues and pull requests on GitHub were searched for the arXiv number on the same day: nothing found. On 24 December, zbMATH and OpenCitations each listed one paper that cites the source, the one of Narayanan. Papers that are not in these lists are not covered. If you know of earlier work, please open an issue.

## What is still open

- **Conjectures 6.1 and 6.2:** for n ≥ 27 the sign changes exactly three times as p grows, and the first two changes are near c₁/n and c₂/n. (For large n the first one is known, by the 2013 paper of the same authors.)
- **Conjecture 6.3** says that the third change is below p = 1/2. By point 3 above this follows for each n for which the third change exists.
- A proof without a computer.

## Use of AI

The proofs, the programs, the refereeing, the prior-work audit and the writing were done by Claude models (Anthropic).

## Cite

See [CITATION.cff](CITATION.cff). Please also cite Alm, Janson and Linusson for the question and the conjectures, and Linusson for the lemma.

## Licence

Code, figures and logs: Apache 2.0 ([LICENSE](LICENSE)). Paper: CC BY 4.0 ([LICENSE-paper](LICENSE-paper)).
