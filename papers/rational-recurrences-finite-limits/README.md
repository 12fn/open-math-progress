# Do these sequences settle down? Nine conjectures on rational recurrences

## In short

Start with two positive numbers. Make the next number from the last two with one fixed rule, and go on like this. For example

```math
x_{n+1}=\frac{12+x_{n-1}}{1+x_n\,x_{n-1}+x_{n-1}} .
```

From 3 and 2 you get 3/2, 7/3, 9/4, 172/103, … The numbers go up and down. **Do they settle down to one number in the end, whatever the two starting numbers are?**

In 2008 A. M. Amleh, E. Camouzis and G. Ladas studied 30 types of such rules. For most of the types that they could not decide they conjectured: yes, every solution, or every positive solution, has a finite limit. **Nine of these conjectures were still open, as far as we could find. All nine are true, and they are proved here for all values of the parameters.** The proof of convergence is written out by hand, and it is also checked by computer in Lean 4.

![Left: two sequences made by the rule above, one from 5 and 1/2, one from 1 and 2. Both jump up and down and settle at 2. Right: the energy V of neighbouring numbers falls in every step in both sequences, from 34.4 and from 23, towards 20](figure/orbits.svg)

**The idea.** A ball that rolls in a bowl and loses energy all the time must come to rest. For most of these rules we give an "energy" V, computed from two neighbouring numbers, that falls in every step. The numbers jump up and down, but V only goes down.

## An example by hand

For the rule above, the energy of two neighbours x and y is

```math
V=xy+x+y+\frac{12}x+\frac{12}y .
```

| Neighbours | V | |
|---|---|---|
| 3, 2 | 6 + 5 + 4 + 6 | = 21 |
| 2, 3/2 | 3 + 7/2 + 6 + 8 | = 20.5 |
| 3/2, 7/3 | 7/2 + 23/6 + 8 + 36/7 | = 20.476… |
| 7/3, 9/4 | 21/4 + 55/12 + 36/7 + 16/3 | = 20.309… |
| at rest: 2, 2 | 4 + 4 + 6 + 6 | = 20 |

If the new number is t times the number two places before it, V falls by exactly $`(t-1)^2/t`$. In the first step t = (3/2)/3 = 1/2, and V falls by 1/2. So V stops falling only when every number equals the one two places before it. A short calculation shows that then all numbers are equal.

## The nine conjectures

Source: *On the dynamics of a rational difference equation, Part 2*, International Journal of Difference Equations 3 (2008), 195–225. All printed parameters are positive.

| Conjecture | Type | The rule for the next number | Proved before for |
|---|---|---|---|
| 2.3, p. 198 | #13 | $`\frac{\alpha+x_nx_{n-1}}{(A+x_n)x_{n-1}}`$ | α ≤ A |
| 4.3, p. 202 | #15 | $`\frac{\alpha+x_{n-1}}{(1+Bx_n)x_{n-1}}`$ | αB ≤ 1 |
| 7.1, p. 211 | #18 | $`\frac{\alpha}{1+x_nx_{n-1}+Cx_{n-1}}`$ | (α − C)² ≤ 4 |
| 13.1, p. 216 | #24 | $`\frac{\alpha+\beta x_nx_{n-1}}{1+Bx_nx_{n-1}+x_{n-1}}`$ | parameters with three inequalities (Anisimova and Bula 2014) |
| 14.1, p. 216 | #25 | $`\frac{\alpha+\gamma x_{n-1}}{1+Bx_nx_{n-1}+x_{n-1}}`$ | γ ≤ α and (αB − 1 − γ)² < 4B(1 + γ) (Anisimova and Bula 2014) |
| 15.1, p. 217 | #26 | $`\frac{\beta x_nx_{n-1}+\gamma x_{n-1}}{1+Bx_nx_{n-1}+x_{n-1}}`$ | γB ≤ β |
| 16.1, p. 218 | #27 | $`\frac{\alpha+\beta x_nx_{n-1}+x_{n-1}}{A+x_nx_{n-1}}`$ | |
| 18.1, p. 219 | #29 | $`\frac{\alpha+\beta x_nx_{n-1}+x_{n-1}}{Bx_nx_{n-1}+x_{n-1}}`$ | |
| 19.1, p. 219 | #30 | $`\frac{\alpha+\beta x_nx_{n-1}+x_{n-1}}{A+Bx_nx_{n-1}+x_{n-1}}`$ | |

Where nobody is named, the earlier result is from the source itself. The first three conjectures speak of "every solution", the other six of "every positive solution".

## What is proved

All nine are special cases of two theorems on the rule

```math
x_{n+1}=\frac{\alpha+\beta x_nx_{n-1}+\gamma x_{n-1}}{A+Bx_nx_{n-1}+Cx_{n-1}}
```

with parameters ≥ 0:

1. **β = 0, α, B > 0, A + γ > 0.** All solutions tend to the same number, the only positive equilibrium. It is stable.
2. **β > 0, B > 0.** Every positive solution has a finite limit. There can be several equilibria, and then the limit can depend on the start. For example, #24 with α = 6/11, β = 17/11, B = 1/11 has the equilibria 1, 2 and 3.

For α > 0 the starting values may also be 0, if no denominator is 0. For α = 0 they may not: #26 with one starting value 0 can repeat 0, γ − 1, 0, γ − 1, … for ever. This is in the source.

**How the second proof works.** Let b = β/B. The signs of αB − βA and γB − βC tell which old numbers give a next number above b, and this gives four cases. In one case the energy works as in the example. In two cases no energy is needed: larger old numbers push the next number in a fixed direction, at least from some step on, and this is enough. In the last case the energy has to be changed for large numbers, and one inequality needs real work. It is the claim (∗) in Section 6 of the paper.

## Status

- **Checked in Lean 4:** the convergence in both theorems, and all nine conjectures, with the three standard axioms only. **Not in Lean:** the stability in the first theorem, starting values 0 except in 2.3, 4.3 and 7.1, and the number of equilibria.
- **The hand proof for β = 0** was refereed twice, by separate AI sessions. The first one found an error in one step, which is corrected.
- **The hand proof for β > 0** was refereed once, by a separate AI session with its own programs. It found no gap, and its corrections are included. After that, parts of Cases I and II were rewritten in a shorter form that comes from the Lean proof.
- **The text of the paper** was refereed once, by a separate AI session. It found no gap in the proofs, and its corrections are included. No peer review, no human expert.

## Guide

| Path | Contents |
|---|---|
| [paper/paper.pdf](paper/paper.pdf) | The draft paper, 10 pages. **Start here.** Section 3 has the case β = 0, Sections 4 to 6 the case β > 0 |
| [lean/](lean/README.md) | The Lean proof, with a table of what it covers |
| [check/identities.py](check/identities.py) | The identities of the paper, with exact fractions at random points |
| [check/star.py](check/star.py) | The claim (∗) at 60,000 random points, with exact fractions |
| [check/orbits.py](check/orbits.py) | 80 solutions of each of the nine equations, the example above, and the other examples of the paper |
| [check/logs/](check/logs/) | Stored outputs |
| [figure/figure.py](figure/figure.py) | Draws the picture for this page and for the paper |

## Check it yourself

```sh
sh check/run.sh        # about 15 seconds on one core, should end with ALL CHECKS PASS
cd paper && tectonic -X compile paper.tex
```

This needs Python 3.10 or later and no packages. The variable `PYTHON` selects the Python program. **The programs are tests. No proof depends on them.**

The Lean file was compiled with Lean 4.33.1 and Mathlib v4.33.1 (commit `0df444a360eaa60ab8c11dca51a86af692955474`):

```sh
export FC=/path/to/project   # a Lean 4.33.1 project with a built Mathlib in .lake/packages
lean/check.sh                # about half a minute, should end with LEAN CHECK PASSED
```

## What is still open

- **How fast** the solutions converge. It can be very slow: for #13 with α = 1,000,000 and A = 1, the distance to the limit falls by a factor of 10 in about 460 steps.
- **Which equilibrium attracts which start,** if there are several.
- **No product in the denominator** (B = 0, β > 0). There solutions can grow without bound. Open Problem 17.2 of the source asks when this happens for #28.

## Credit and prior work

- **The equations, the conjectures, many partial results:** A. M. Amleh, E. Camouzis, G. Ladas, *On the dynamics of a rational difference equation*, [Part 1](https://campus.mst.edu/ijde/contents/v3n1p1.pdf) and [Part 2](https://campus.mst.edu/ijde/contents/v3n2p1.pdf), Int. J. Difference Equ. 3 (2008), 1–35 and 195–225. **The first part of V is not new:** for #2 they give the invariant $`x_{n-1}+x_n+x_{n-1}x_n+\alpha(1/x_{n-1}+1/x_n)`$ and refer for a more general case to E. A. Grove, E. J. Janowski, C. M. Kent and G. Ladas (1994).
- **Proofs for #1, #7, #11, #14 and #22:** M. R. S. Kulenović, M. Mehuljić, [*Global behavior of some rational second order difference equations*](https://campus.mst.edu/ijde/contents/v7n2p3.pdf), Int. J. Difference Equ. 7 (2012), 153–162. For #1 and #11 they credit others with proofs by different methods. #14 and #22 are further conjectures of Part 2.
- **#1, and five types with periodic coefficients:** E. Drymonis, Y. Kostrov, Z. Kudlak, *On rational difference equations with nonnegative periodic coefficients*, Int. J. Difference Equ. 7 (2012), 19–34. With periodic coefficients #15 can have unbounded solutions.
- **Parts of #24 and #25:** A. Anisimova, I. Bula, *Some problems of second-order rational difference equations with quadratic terms*, Int. J. Difference Equ. 9 (2014), 11–21. Their Lemma 3.2(1) says that #24 has a unique positive equilibrium; the example above has three.
- **A neighbour of #15:** Y. Kostrov, Z. Kudlak, *On a second-order rational difference equation with a quadratic term*, Int. J. Difference Equ. 11 (2016), 179–202. For B = 0 their equation would be #15, up to scale, but they assume B > 0.
- **Related Lean proofs and methods, on other equations:** Keito Takeyama, Conjectures 4, 5 and 7 of G. Ladas, G. Lugo and F. J. Palladino, Zenodo, December 2026 ([25543072](https://doi.org/10.5281/zenodo.25543072), [25543084](https://doi.org/10.5281/zenodo.25543084), [25543093](https://doi.org/10.5281/zenodo.25543093)), judging by the records on equations without the product $`x_nx_{n-1}`$. Rob Hamilton, [verified-analysis-and-dynamics](https://github.com/Rob1Ham/verified-analysis-and-dynamics), mostly on equations of third order; we read only its catalogue and two descriptions. George Spahn and Doron Zeilberger, [arXiv:2306.11929](https://arxiv.org/abs/2306.11929), who by the abstract prove conjectures of Amleh and Ladas from 2000; we have not read the paper itself.

**What the searches found.** We found no earlier proof of the nine conjectures. The web, zbMATH, DataCite, Crossref, Zenodo and arXiv were searched on 23 December 2026, and GitHub issues and code were searched by topic and by the authors' names on the same day. For the six conjectures with β > 0 the search was partly by author names only.

**Not seen or not checked:**

- C. M. Kent and H. Sedaghat, two papers on global attractivity in rational difference equations with quadratic terms and delay, J. Difference Equ. Appl. 15 (2009), 913–925, and 17 (2011), 457–466. By a summary of the second one, the denominators there are linear in the two old numbers. The denominators here contain their product, so these are other equations.
- four more papers with close titles, which may contain special cases: H. Sedaghat, *Global behaviours of rational difference equations of orders two and three with quadratic terms*, J. Difference Equ. Appl. 15 (2009), [doi:10.1080/10236190802054126](https://doi.org/10.1080/10236190802054126); M. Dehghan, C. M. Kent, R. Mazrooei-Sebdani, N. Ortiz and H. Sedaghat, *Dynamics of rational difference equations containing quadratic terms*, J. Difference Equ. Appl. 14 (2008), [doi:10.1080/10236190701565636](https://doi.org/10.1080/10236190701565636); Y. Kostrov and Z. Kudlak, *On a second-order rational difference equation with quadratic terms. II* (2020); L.-X. Hu and H.-M. Xia, Appl. Math. Comput. 233 (2014), 377–382
- the book of Camouzis and Ladas, *Dynamics of third-order rational difference equations with open problems and conjectures* (2008), and its open problems
- a paper of E. Drymonis of 2014, by its review on another equation
- lists of papers that cite the source, and MathSciNet
- older general results on attractivity by Kocic and Ladas (1993, 1995), whose hypotheses were not compared
- the literature on the planar system from which the source derives its equation

An earlier proof could be in one of these places. If you know of one, please open an issue.

## Use of AI

The proofs, the Lean proof, the programs, the refereeing, the prior-work audit and the writing were done by Claude models (Anthropic).

## Cite

See [CITATION.cff](CITATION.cff). Please also cite Amleh, Camouzis and Ladas for the equations and the conjectures.

## Licence

Code, Lean file, figure and logs: Apache 2.0 ([LICENSE](LICENSE)). Paper: CC BY 4.0 ([LICENSE-paper](LICENSE-paper)).
