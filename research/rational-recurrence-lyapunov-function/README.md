# One function that settles three conjectures on rational recurrences

**In short.** Start with two positive numbers and make a sequence: each new number is computed from the two before it, always by the same fraction. For example

```math
x_{n+1}=\frac{12+x_{n-1}}{1+x_nx_{n-1}+x_{n-1}} .
```

From 3 and 2 one gets 3/2, 7/3, 9/4, 172/103, … The numbers go up and down. Do they settle down in the end, whatever the two starting numbers are?

In 2008 A. M. Amleh, E. Camouzis and G. Ladas studied 30 types of such rules. They proved many results and left conjectures for the types that they could not decide. **Three of these conjectures, numbers 4.3, 7.1 and 14.1 of their Part 2, are proved here for all parameters: every solution settles down to one number, which does not depend on the start.**

**Six more conjectures of the same paper** (2.3, 13.1, 15.1, 16.1, 18.1 and 19.1, with a product term in the numerator) are true as well. Their proof is longer. It is complete in the [Lean file](lean/README.md) of this page, and a paper that explains it is in preparation. The rest of this page is about the first three.

**The idea.** Think of a ball that rolls in a bowl and loses energy all the time. It must come to rest at the lowest point. For the recurrence we give an "energy" V that is computed from two neighbouring terms. It goes down in every step, unless the new term is equal to the term two places before it. One formula for V works for all three rules, and for three others for which the answer was known.

**An example you can check by hand.** For the rule above the energy is

```math
V=xy+x+y+\frac{12}x+\frac{12}y\qquad(x\text{ and }y\text{ are neighbouring terms}).
```

| neighbouring terms | V | |
|---|---|---|
| 3, 2 | 6 + 5 + 4 + 6 | = 21 |
| 2, 3/2 | 3 + 7/2 + 6 + 8 | = 20.5 |
| 3/2, 7/3 | 7/2 + 23/6 + 8 + 36/7 | = 20.476… |
| 7/3, 9/4 | 21/4 + 55/12 + 36/7 + 16/3 | = 20.309… |
| 9/4, 172/103 | | = 20.196… |
| at rest: 2, 2 | 4 + 4 + 6 + 6 | = 20 |

If the new term is t times the term two places before it, then V falls by exactly $`(t-1)^2/t`$. In the first step t = (3/2)/3 = 1/2, and V falls by 1/2. The sequence tends to 2. For these numbers (α = 12, γ = B = 1 in Conjecture 14.1) the results that we found in print do not give the limit.

> **Checking status (23 December 2026):** short hand proof, with exact and high-precision tests. The notes behind this page were refereed once, by a separate AI session with its own programs. **That session found an error in one step of the proof:** two equations about the limit were written down wrongly. The conclusion of the step was right, but the reason was not. The step is corrected here, and every step was worked through again when this page was written. The text of this page was then refereed once, by another AI session, against the text of the sources and with its own programs. It found no error in the proof. Its corrections, mostly about earlier work, are included. **The convergence and the three conjectures, and the six for β > 0, are also proved in Lean 4** ([lean/](lean/README.md)). The stability of the equilibrium is not. The Lean part was added after the text was refereed. There has been no peer review, and no human expert has checked it.

> **Prior work (23 December 2026):** we found no earlier proof of the three conjectures. Close work exists, and some of it we could not see, above all a list of papers that cite the source. GitHub issues were searched by name and topic on the same day, with nothing relevant. See [audit/PRIOR_WORK.md](audit/PRIOR_WORK.md).

## The source

A. M. Amleh, E. Camouzis and G. Ladas, *On the dynamics of a rational difference equation*, [Part 1](https://campus.mst.edu/ijde/contents/v3n1p1.pdf), International Journal of Difference Equations 3 (2008), no. 1, 1–35, and [Part 2](https://campus.mst.edu/ijde/contents/v3n2p1.pdf), 3 (2008), no. 2, 195–225. The general equation is

```math
x_{n+1}=\frac{\alpha+\beta x_nx_{n-1}+\gamma x_{n-1}}{A+Bx_nx_{n-1}+Cx_{n-1}},\qquad n=0,1,\dots,
```

"with nonnegative parameters and with arbitrary nonnegative initial conditions such that the denominator is always positive" (Part 2, p. 196). The conjectures in Part 2 are:

| | equation | the conjecture, as printed |
|---|---|---|
| p. 202 (#15) | $`x_{n+1}=\frac{\alpha+x_{n-1}}{(1+Bx_n)x_{n-1}}`$ | "*Conjecture* 4.3. Every solution of Eq. (4.1) has a finite limit." |
| p. 211 (#18) | $`x_{n+1}=\frac{\alpha}{1+x_nx_{n-1}+Cx_{n-1}}`$ | "*Conjecture* 7.1. Every solution of Eq. (7.1) has a finite limit." |
| p. 216 (#25) | $`x_{n+1}=\frac{\alpha+\gamma x_{n-1}}{1+Bx_nx_{n-1}+x_{n-1}}`$ | "*Conjecture* 14.1. Every positive solution of Eq. (14.1) has a finite limit." |

In the table on p. 224 the third one is stated for every solution, not only for positive ones. On p. 210 the authors write about #18:

> For this equation we conjecture that every solution converges to the equilibrium but we can only confirm it (by using [1, Theorem 1.2] of Part 1) when $`(\alpha-C)^2\le4`$.

**What stands.** Everything. The three conjectures were right.

## What is proved

**Theorem.** Let α, B > 0, let γ, A, C ≥ 0, and let A + γ > 0. Then every positive solution of

```math
x_{n+1}=\frac{\alpha+\gamma x_{n-1}}{A+Bx_nx_{n-1}+Cx_{n-1}}
```

converges to the unique positive equilibrium $`\bar x`$, and $`\bar x`$ is globally asymptotically stable. (This means: all solutions tend to $`\bar x`$, and a solution that starts close to $`\bar x`$ stays close.)

**Starting values 0 are allowed too,** if the denominators are positive. After two steps all terms are positive.

With β = 0 and α, B > 0, six of the authors' 30 equations are covered:

| equation | positive among A, C, γ | the limit was proved before by |
|---|---|---|
| #1 | A | Kulenović and Mehuljić (2012), who mention an earlier proof by another method |
| #9 | γ | Amleh, Camouzis and Ladas (2008) |
| #14 | A, γ | Kulenović and Mehuljić (2012) |
| **#15, Conjecture 4.3** | C, γ | for αB ≤ 1: Amleh, Camouzis and Ladas |
| **#18, Conjecture 7.1** | A, C | for (α − C)² ≤ 4: Amleh, Camouzis and Ladas |
| **#25, Conjecture 14.1** | A, C, γ | for γ ≤ α and (αB − 1 − γ)² < 4B(1 + γ): Anisimova and Bula (2014) |

The proof is about one page. It is in [PROOF.md](PROOF.md).

## How the proof works

The function is

```math
V(x,y)=Bxy+C(x+y)+\alpha\Bigl(\frac1x+\frac1y\Bigr)+(A-\gamma)\ln(xy).
```

Let y, x, z be three terms in a row and let t = z/y. Then

```math
V(z,x)-V(x,y)=A\,(1-t+\ln t)+\gamma\Bigl(1-\frac1t-\ln t\Bigr).
```

Both brackets are negative, except for t = 1, where they are 0. This is the well-known inequality ln t ≤ t − 1, used for t and for 1/t. So V falls until, in the limit, every term equals the term two places before it: p, q, p, q, … Then p and q are both positive roots of the same equation Cr² + Kr = α, with the same number K. It has only one positive root, because α > 0 and C ≥ 0. So p = q.

## What is not proved

- **The equations with β > 0 for which the paper has conjectures** (#13, #24, #26, #27, #29 and #30). They are not explained on this page. The proof that their solutions converge is in the Lean file only.
- **The cases α = 0 and B = 0** are not covered, so this is not the whole case β = 0. For α = 0 the statement can fail: with γ = 2, A = B = 1, C = 0 the numbers 2, 1/2, 2, 1/2, … repeat for ever. For B = 0 every second term follows a rule of its own, with one variable.
- **A = γ = 0** is a real exception. Then V stays constant, and the solutions do not converge, except the constant one. For C > 0 this is equation #2, see below.
- We say nothing about how fast the solutions converge.

## What was known, and by whom

- **Amleh, Camouzis and Ladas (2008):** the equations, the conjectures, the partial results in the table, and the local stability of the equilibrium for all parameters in the three equations.
- **The first part of V is not new.** For #2, $`x_{n+1}=\alpha/((1+x_n)x_{n-1})`$, the authors give the invariant $`x_{n-1}+x_n+x_{n-1}x_n+\alpha(1/x_{n-1}+1/x_n)`$ (Part 1, p. 8). They refer for a more general case to E. A. Grove, E. J. Janowski, C. M. Kent and G. Ladas (1994). V is this invariant with coefficients and with one more term, (A − γ) ln(xy).
- **M. R. S. Kulenović and M. Mehuljić,** [*Global behavior of some rational second order difference equations*](https://campus.mst.edu/ijde/contents/v7n2p3.pdf), Int. J. Difference Equ. 7 (2012), 153–162: proofs for #1, #7, #11, #14 and #22, by a different method. For #1 they say that the result "was first obtained" elsewhere (Remark 2.1). For #2 they prove that no solution converges, except the constant one (Theorem 1.5).
- **A. Anisimova and I. Bula,** *Some problems of second-order rational difference equations with quadratic terms*, Int. J. Difference Equ. 9 (2014), 11–21: for #25 they show that there is no positive solution of prime period two and prove the limit for a part of the parameters. They repeat Conjecture 14.1 as open. They also have results on #24.
- **Y. Kostrov and Z. Kudlak,** *On a second-order rational difference equation with a quadratic term*, Int. J. Difference Equ. 11 (2016), 179–202: for $`x_{n+1}=(\alpha+\gamma x_{n-1})/(Bx_n+Dx_nx_{n-1}+x_{n-1})`$ with positive coefficients they prove that every solution tends to the equilibrium, if B is at most an explicit bound, and to a solution of period two or to the equilibrium, if B is larger. For B = 0 this would be #15, up to scale. But the authors assume B > 0, and their upper bound for the solutions does not work for B = 0.
- **Other equations, but close in spirit:** Keito Takeyama published Lean proofs of Conjectures 4, 5 and 7 of G. Ladas, G. Lugo and F. J. Palladino on Zenodo in December 2026 ([25543072](https://doi.org/10.5281/zenodo.25543072), [25543084](https://doi.org/10.5281/zenodo.25543084), [25543093](https://doi.org/10.5281/zenodo.25543093)). Judging by their records, none of them treats the equations on this page. Rob Hamilton's repository [verified-analysis-and-dynamics](https://github.com/Rob1Ham/verified-analysis-and-dynamics) (December 2026) has Lean proofs on other rational recurrences, mostly of third order. George Spahn and Doron Zeilberger ([arXiv:2306.11929](https://arxiv.org/abs/2306.11929)) prove a conjecture of Amleh and Ladas on $`y_{n+3}=y_{n+1}/(y_{n+1}+y_n)`$ with a quadratic function in the same spirit.

## Check it yourself

```sh
sh check.sh        # a few seconds, needs Python 3.9
```

Set `PYTHON` to choose an interpreter.

[check.py](check.py) checks the example and the formula for the change of V with exact fractions. For each of the three conjectures it follows 60 solutions with random parameters outside the ranges that were proved before, over 1200 steps with 40 digits ([check.out](check.out)). The programs test finitely many cases. The theorem rests on the proof. The Lean file and how to compile it are in [lean/](lean/README.md).

## Not checked

- **Not seen:** the book of Camouzis and Ladas, *Dynamics of third-order rational difference equations with open problems and conjectures* (2008); the text of a paper of E. Drymonis of 2014, which by its review is about a different equation; and any list of papers that cite the source. An earlier proof could be there.
- The three conjectures were compared with the page images. The other quotations were compared with the text extracted from the PDF files.

## Use of AI

The notes, the programs, the Lean proof, the refereeing, the search for prior work and the text of this page were made by Claude models (Anthropic). The work was directed by Finnegan Norris. Please cite Amleh, Camouzis and Ladas for the question and the conjectures.
