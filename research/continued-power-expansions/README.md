# Continued fractions with a power: up to which exponent do they work?

**In plain English.** Every number has a continued fraction. Take off the whole part, turn the rest upside down, and repeat. The whole parts are the *digits*. For π they are 3, 7, 15, 1, 292, …:

```math
\pi=3+\cfrac{1}{7+\cfrac{1}{15+\cfrac{1}{1+\cdots}}}
```

This works perfectly. Every number has its own digits, the digits lead back to the number, and *every* endless sequence of positive whole numbers occurs.

Now change one thing. Fix an exponent α > 0 and use $`1/t^{\alpha}`$ in place of $`1/t`$. With α = 2 the digits of π are 3, 2, 1, 2, 3, 1, 2, …:

```math
\pi=3+\cfrac{1}{\Bigl(2+\cfrac{1}{\bigl(1+\cfrac{1}{(2+\cdots)^2}\bigr)^2}\Bigr)^2}
```

**For which exponents α does everything still work?** For α = 1 it is the ordinary continued fraction. In 2004 Greg Martin found by computer that something breaks at

```math
\alpha_0=4.1410415\ldots,\qquad\text{the solution of } y^y=(y-1)^{y+1},
```

and conjectured that everything works for all α below it. **We prove this, show that it also works at $`\alpha_0`$ itself, and describe exactly what goes wrong above.**

**Try it with a pocket calculator (α = 2).** Take off the whole part, then press √ and 1/x:

| | π | | | | | |
|---|---:|---:|---:|---:|---:|---:|
| number | 3.14159 | 2.6575 | 1.2332 | 2.0707 | 3.7605 | 1.1467 |
| digit | **3** | **2** | **1** | **2** | **3** | **1** |
| rest | 0.14159 | 0.6575 | 0.2332 | 0.0707 | 0.7605 | 0.1467 |

Use all the decimals that the calculator has. And back again: the first digits give 3, then 3 + 1/2² = 3.25, then 3 + 1/(2 + 1/1²)² = 3.1111, and so on:

3, 3.25, 3.11111, 3.14348, 3.14058, 3.14180, 3.14147, …

**What breaks above $`\alpha_0`$.** Take the digits 1, 1, 1, 1, … and stop after more and more of them. The table shows two neighbouring values each time, after n and after n + 1 steps. In every second row each tenth digit is changed to a 2.

| α | digits | n = 20 | n = 200 | n = 20,000 | limit? |
|---:|---|---|---|---|---|
| 3 | all 1 | 1.37097, 1.38808 | 1.38028, 1.38028 | 1.38028, 1.38028 | yes |
| 3 | every tenth is 2 | 1.44737, 1.44774 | 1.44761, 1.44761 | 1.44761, 1.44761 | yes |
| 4.14 | all 1 | 1.17665, 1.50995 | 1.26587, 1.37680 | 1.31762, 1.31920 | yes, very slowly |
| 4.14 | every tenth is 2 | 1.60331, 1.60363 | 1.60358, 1.60358 | 1.60358, 1.60358 | yes |
| 4.2 | all 1 | 1.16479, 1.52694 | 1.22323, 1.42900 | 1.22483, 1.42666 | **no** |
| 4.2 | every tenth is 2 | 1.61474, 1.61502 | 1.61498, 1.61498 | 1.61498, 1.61498 | yes |
| 6 | all 1 | 1.02332, 1.87080 | 1.02333, 1.87079 | 1.02333, 1.87079 | **no** |
| 6 | every tenth is 2 | 1.87271, 1.87271 | 1.87271, 1.87271 | 1.87271, 1.87271 | yes |

Above $`\alpha_0`$ the values for 1, 1, 1, … jump between two numbers for ever. A 2 now and then, however rarely, repairs this. That is the general rule: **the only sequences that fail are those that consist of ones from some place on.**

**This is a small result, and much of it was known or nearly known:**

1. **The failure above $`\alpha_0`$ is already in Martin's paper,** and so is the number $`\alpha_0`$ with its equation.
2. **Most of the convergence below $`\alpha_0`$ is one sentence away from a paper of Dixon J. Jones (2025),** Proposition 6.5(i). Jones does not draw the conclusion and does not mention the conjecture. The sentence is in [PROOF.md, Section 6](PROOF.md#6-how-close-this-is-to-earlier-work).
3. **For α < 2 convergence was known.** Lutz W. Schönefuss (1992), as quoted by Jones, has a theorem that covers all sequences for 1 < α < 2, and also the threshold for constant digits. The case α = 1 is classical. For α < 1 there are a simple criterion of Detlef Laugwitz (1990) and an earlier paper of Jones. So what was left of the conjecture is 2 ≤ α < α₀, which is the range of point 2.
4. **Christian Beck, Ugur Tirnakli and Constantino Tsallis (2024) found the same number numerically** for a related map, as $`1/\alpha_0=0.24148514\ldots`$.
5. **Two older texts could not be read:** Schönefuss 1992 itself (Mitt. Math. Sem. Giessen 207, 110 pages), and Detlef Laugwitz and Lutz Schönefuss, *Convergence of continued operations* (Grazer Math. Ber. 339, 1999, 243–250). **They may contain part of this.** So we make no claim of priority. We found no earlier proof in the sources that we could read.
6. **What we did not find elsewhere:** the end point $`\alpha=\alpha_0`$ for all sequences, and the exact statement for $`\alpha>\alpha_0`$.
7. **The proof is short and uses only calculus.** Below α₀ it is about a page, and the central inequality is one line.

> **Checking status (22 December 2026):** hand proof, with interval arithmetic as a check of the constants. **Nothing is checked in Lean.** The proof notes were written by one AI agent and checked by a separate AI referee with its own programs. That referee found no error and suggested improvements, which are made here. A second AI referee then checked the text of this page and of PROOF.md line by line, also with its own programs. It found no error in the mathematics and asked for corrections, mainly to the credits, which are made here too. **The corrected sentences have not been checked again.** A third AI session, on our other machine, then read both proofs line by line, agreed with them, and tested the bounds with its own short program. It did not compare the credits with the sources. All these agents are Anthropic's Claude. **There has been no peer review, and no human expert has checked it.**

> **Prior-work search (22 December 2026):** two AI searches, one of them a separate audit, looked for an earlier proof in arXiv, zbMATH, DataCite, citation lists and the web. We found none, with the reservations above. The audit was made before the statement for $`\alpha>\alpha_0`$ was written down, so that part rests on one search only. The same day GitHub was searched in files for the title of Martin's paper, with no hit. GitHub search does not cover everything.

## The source

Greg Martin, *The unreasonable effectualness of continued function expansions*, Journal of the Australian Mathematical Society 77 (2004), 305–320 ([DOI](https://doi.org/10.1017/S1446788700014452), [arXiv:math/0206166](https://arxiv.org/abs/math/0206166)). Page numbers are those of the arXiv version. The paper is mainly about other functions than powers. On [pp. 9–10](https://arxiv.org/pdf/math/0206166#page=9) Martin writes, for $`f_\alpha(x)=x^{-\alpha}`$ (spelling as in the original):

> Computationally, we find that there is a threshhold number $`\alpha_0=4.1410415\ldots`$ with the property that $`[1;1,1,1,\dots]_{f_\alpha}`$ converges for all $`0<\alpha<\alpha_0`$ (which we refer to as "small α") but diverges for all $`\alpha>\alpha_0`$ ("large α"). In fact, $`\alpha_0`$ is the unique positive solution of the equation $`y^y=(y-1)^{y+1}`$.

And on [p. 10](https://arxiv.org/pdf/math/0206166#page=10):

> Computational evidence suggests that periodic sequences of longer period never undergo bifurcations either. We are thus led to conjecture that $`f_\alpha`$ is faithful for all $`0<\alpha<\alpha_0`$.

**Faithful** (p. 2) means that everything works as for continued fractions: every sequence of digits converges, and going from a number to its digits and going from digits to the number are inverse to each other. Digits are whole numbers, at least 1 except the first, which can be any integer. A finite sequence of two or more digits must not end in 1.

## The result

**Theorem A.** $`x^{-\alpha}`$ is faithful **if and only if** $`0<\alpha\le\alpha_0`$.

**How fast.** After n digits, not counting the first, and with $`k=\lfloor n/2\rfloor`$, the error is at most

| Exponent | Bound for every sequence of digits |
|---|---|
| $`0<\alpha\le2`$ | $`(\alpha^2/2^{\alpha+1})^k`$, which is at most $`2^{-k}`$ |
| $`2\le\alpha<\alpha_0`$ | $`\lambda^k`$ with $`\lambda=\left((\alpha-1)^{\alpha+1}/\alpha^{\alpha}\right)^{(\alpha-1)/\alpha}<1`$ |
| $`\alpha=\alpha_0`$ | $`(1+k/15)^{-1/2}`$ |

For example, λ is about 0.706 for α = 3 and 0.9997 for α = 4.14. At $`\alpha_0`$ the square root is really needed: for the digits 1, 1, 1, … the gap between two neighbouring values is about $`1.60723/\sqrt n`$. This constant is $`2(\alpha_0-1)^{1/\alpha_0}\sqrt{6/(\alpha_0^2-1)}`$.

**Theorem B.** Let $`\alpha>\alpha_0`$, and let the digits be whole numbers as above.

1. An endless sequence of digits converges **if and only if infinitely many of its digits are at least 2.**
2. Every sequence of digits, finite or endless, still belongs to some number. It belongs to exactly one, unless it consists of ones from some place on. Then it belongs to a whole interval of numbers, ends included.

For α = 5 the interval for [1; 1, 1, 1, …] is the one that Martin gives, from 1.06377 to 1.73411. Theorems A and B together confirm what the computer suggested to Martin: every periodic sequence except 1, 1, 1, … converges for every α > 0.

**How the proof works.** Two steps together are the map $`x\mapsto(a+(b+x)^{-\alpha})^{-\alpha}`$ on $`[0,1]`$. With $`y=b+x`$ its slope is at most

```math
\alpha^2\,(y+y^{1-\alpha})^{-(\alpha+1)} .
```

For α ≤ 1 this is clearly below 1. For α > 1 the inequality between the arithmetic and the geometric mean gives its largest value over all y > 0. It is at most 1 exactly when $`(\alpha-1)^{\alpha+1}\le\alpha^\alpha`$, which is Martin's equation. So below $`\alpha_0`$ two steps shrink every interval by a fixed factor. At $`\alpha_0`$ the slope is 1 at a single point, and an interval of length h still loses at least $`h^3/30`$. Above $`\alpha_0`$ a digit that is at least 2 pushes everything to one side of the unstable point, and there two steps shrink again. The full proof is in [PROOF.md](PROOF.md).

## What is ours and what is not

**Not ours:**

- **Greg Martin (2004):** the question, the conjecture, the number $`\alpha_0`$ and its equation, the behaviour of 1, 1, 1, … on both sides, the interval of numbers with these digits, and the general theory of faithful functions.
- **Dixon J. Jones,** *Divergence conditions for continued reciprocal powers*, Aust. J. Math. Anal. Appl. 22 (2025), no. 2, Art. 15: the slope of the two-step map and its largest value, formulas (6.3) to (6.5), and Proposition 6.5.
- **Lutz W. Schönefuss (1992),** as quoted there on p. 4: Corollary 2.4 (constant terms) and Theorem 2.6 (which gives 1 < α < 2).
- **α < 1, and digits that are all at least 2:** here a single step already shrinks. Martin points to a theorem of Kakeya (1924) for α < 1. Both cases follow from Korollar 2 in Detlef Laugwitz, [*Kettenwurzeln und Kettenoperationen*](https://doi.org/10.5169/seals-42415), Elem. Math. 45 (1990), 89–98. For α < 1 and positive terms, Dixon J. Jones, [*Continued reciprocal roots*](https://doi.org/10.1007/s11139-014-9594-3), Ramanujan J. 38 (2015), 435–454, has a necessary and sufficient condition. The thesis named below uses it to prove convergence for α < 1 (Theorem 5.1, p. 28).
- **Christian Beck, Ugur Tirnakli and Constantino Tsallis,** *Generalization of the Gauss map: a jump into chaos with universal features*, Phys. Rev. E 110 (2024), 064213 ([arXiv:2411.13629](https://arxiv.org/abs/2411.13629)): the same number for the map that sends x to the fractional part of $`x^{-a}`$, with $`a=1/\alpha`$. This map produces our digits.

**Not found elsewhere, in the sources that we could read:** the end point for all sequences, and Theorem B, except for one half of its first part. That sequences which end in ones diverge above $`\alpha_0`$ follows at once from Martin's observation, because convergence depends only on a tail (Jones 2025, Proposition 2.1). The step from Jones to the conjecture is short, and we wrote it down.

**A related conjecture.** Conjecture 5.2 in a bachelor's thesis, [*Continued Root Fractions*](https://www.math.ru.nl/~bosma/Students/RutgerSnijdervanWissenkerkeBSc.pdf) (Nijmegen 2020, p. 28), which expects convergence for all exponents $`-\alpha\le-1`$ and was left there as an open problem, holds down to $`-\alpha_0`$ and fails beyond it by the same threshold, for instance for the exponent −5, which is the example in Martin's paper.

## What stays open

- **The two unread texts.** Whoever has access to Schönefuss 1992 (the chapter on decreasing functions, from about p. 22) or to Laugwitz and Schönefuss 1999 can settle how much was known.
- **Digits that are not whole numbers.** Theorem B uses that a digit is 1 or at least 2. We did not study real digits between 1 and 2 above $`\alpha_0`$. [PROOF.md, Section 5](PROOF.md#5-two-remarks), has a sufficient condition for real digits.
- **Single numbers.** Martin quotes a remark of Kevin O'Bryant (p. 9) that for α = 1/2 the expansion of 3/4 does not seem to stop, and adds: "but we do not know how to prove this." Our result does not help with this.

## Check it yourself

```sh
sh check.sh        # about ten seconds, needs Python 3.9 with mpmath
sh check.sh all    # also the referee's programs, about 20 seconds in all, needs SymPy
```

Set `PYTHON` to choose an interpreter. We used Python 3.12 with mpmath 1.4.1.

| Program | What it does |
|---|---|
| [example.py](example.py) | The digits of π and the table on this page. Needs only plain Python ([example.out](example.out)) |
| [intervals.py](intervals.py) | Interval arithmetic: the value of $`\alpha_0`$, the constants at the end point, the slope below 1 for 1 ≤ α ≤ 4.1405 without the formula for its maximum, and the situation above the threshold for 11 exponents up to 200 ([intervals.out](intervals.out)) |
| [bounds.py](bounds.py) | Tests all bounds on extreme sequences (all ones, a single 2, rare 2s, digits up to 10¹², random), goes from digits to numbers and back, and recomputes numbers printed by Martin ([bounds.out](bounds.out)) |
| [audit/key.py](audit/key.py) (by the first referee, like all in `audit/`) | The central inequality with SymPy, and interval checks ([audit/key.out](audit/key.out)) |
| [audit/attack.py](audit/attack.py) | An attack on both theorems, also very close to $`\alpha_0`$ on both sides ([audit/attack.out](audit/attack.out)) |
| [audit/repairs.py](audit/repairs.py) | The simpler factor for α ≤ 2 and the constant 1.60723 ([audit/repairs.out](audit/repairs.out)) |

The programs test finitely many cases. The statements for all exponents and all sequences rest on the proof.

**Suggestions of the first referee, applied.** The central inequality now has a one-line proof. For α ≤ 2 there is a simpler and better bound. The constant 1.60723 at the end point is proved, where the notes had only numerical values. Theorem B says that the digits are whole numbers. Sequences that end in ones after another beginning are named as failing too.

## Not checked

- **Not checked again:** the sentences that were corrected after the second referee's report. They concern the credits, the status notes and a few wordings, not the proofs.
- **Not read:** Schönefuss 1992 and Laugwitz and Schönefuss 1999, as said above, Jones's *Continued reciprocal roots*, and Kakeya 1924. What we say about Schönefuss comes from Jones. What we say about Jones's earlier paper comes from its zbMATH summary and from the thesis. What we say about Kakeya comes from Martin, except for the year.
- We compared the quotations with the arXiv version of Martin's paper, not with the journal's own pages. The volume number of Jones's paper is 22 by the journal's file name, while the page header of our copy prints "Vol. 15".
- The searches cover what was public and findable on 22 December 2026. MathSciNet and Google Scholar were not used. Recent or unindexed work may be missing.
- We did not ask any of the authors.

## Use of AI

The proofs, the programs, the refereeing, the prior-work audit and the writing were done by Claude models (Anthropic). The two referees and the audit were separate agents. In the first referee's programs (the folder `audit/`) only the header lines, one label, one timing output and the file names were changed. The work was directed by Finnegan Norris. Please cite Martin for the question and the conjecture, and Jones and Schönefuss for the estimates that come closest.
