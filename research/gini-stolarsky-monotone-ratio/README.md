# When is the ratio of a Gini mean and a Stolarsky mean monotone?

**In short.** There are many ways to form a mean of two numbers. Two large families are the *Gini means* $`G_{s,t}`$ and the *extended means of Stolarsky* $`E_{p,q}`$. For the numbers x and 1 they are

```math
G_{s,t}(x)=\left(\frac{x^s+1}{x^t+1}\right)^{1/(s-t)},\qquad
E_{p,q}(x)=\left(\frac{q}{p}\cdot\frac{x^p-1}{x^q-1}\right)^{1/(p-q)} .
```

(If two parameters are equal or a parameter is 0, one takes the limit.) For example $`G_{1,0}`$ and $`E_{2,1}`$ are both the ordinary average (x + 1)/2.

In 2002 Peter A. Hästö asked when the **ratio** $`G_{s,t}(x)/E_{p,q}(x)`$ increases for x ≥ 1. This says more than $`G_{s,t}\ge E_{p,q}`$, and it gives sharp constants. If p + q > 3(s + t), the ratio does not increase. **On the critical line p + q = 3(s + t) we give the exact condition:**

```math
\text{the ratio increases on } [1,\infty)\quad\Longleftrightarrow\quad s^2+t^2-18st\le(p-q)^2 .
```

This holds for all s, t ≥ 0 that are not both 0, and for all real p and q on the line. That the condition is necessary is due to Hästö. That it is sufficient is what is proved here.

**A consequence, and a correction of two constants.** For which s and t does the ratio increase for *all* p and q on the line? The worst case is p = q. Then the condition is s² + t² ≤ 18st, that is

```math
9-4\sqrt5=0.0557\ldots\ \le\ \frac st\ \le\ 9+4\sqrt5=17.94\ldots
```

Remark 5.10 of the paper suggests such a statement from numerical evidence, but prints the bounds $`(\sqrt5-2)/4=0.0590\ldots`$ and $`4(\sqrt5+2)=16.94\ldots`$. **The suggestion is right once the two numbers are corrected.**

**Check it by hand, with the formula from the paper.** In the proof of Lemma 5.8 the paper finds, for s + t = 1 and p + q = 3, that the ratio can increase only if

```math
(p-1)(p-2)+5st\ \ge\ 0 .
```

(There it is written with s(1 − s), which is st.) Take **s/t = 17,** so s = 17/18 and t = 1/18. This is beyond the printed bound 16.94. The smallest value of (p − 1)(p − 2) is −1/4, at p = 3/2, and 5st = 85/324. As 85/324 − 81/324 = 1/81 > 0, **the condition holds for every p.** So the lemma does not exclude s/t = 17, and by the theorem the ratio really increases. For s/t = 18 and p = q we get 5 · 18/361 − 1/4 = −1/1444 < 0, so 18 is excluded.

How the printed numbers may have come about: the lemma itself contains the correct number, as the condition t/s ≤ 9 − 4√5. The remark then uses 9 − 4√5 as the value of t when s + t = 1, which leads to t/s = (√5 − 2)/4.

> **Checking status (23 December 2026):** hand proof, with exact and numerical tests. The notes behind this page were refereed once, by a separate AI session with its own programs. The verdict was "sound with fixes", and the fixes are made here. The extension to negative p or q comes from that session. Its short proof was checked again for this page. A second referee, also a separate AI session, then read all proofs and the text of this page. The corrections are made here. Nothing is checked in Lean. There has been no peer review, and no human expert has checked it.

> **Prior work (23 December 2026):** we found no earlier answer. One survey of 2025 and one paper of 2006 that could contain a part could not be read. GitHub was searched by name and key phrase on the same day, with no hit. See [audit/PRIOR_WORK.md](audit/PRIOR_WORK.md).

## The source

Peter A. Hästö, *A monotonicity property of ratios of symmetric homogeneous means*, Journal of Inequalities in Pure and Applied Mathematics 3 (2002), no. 5, Article 71. There $`G_{s,t}\succeq E_{p,q}`$ ("strongly greater than or equal") means that the ratio of the traces is increasing. "Increasing" is meant weakly, here and there. On p. 18:

> **Remark 5.10.** It follows from the previous lemma that $`G_{s,t}\succeq E_{p,q}`$ does not hold for every $`p,q\in\mathbb R^+`$ with p + q = 3(s + t) unless
>
> (5.3)   $`\frac{\sqrt5-2}{4}=\frac{9-4\sqrt5}{4\sqrt5-8}\le s/t\le4(\sqrt5+2).`$
>
> Moreover, numerical evidence suggests that this bound is also sharp, that is to say that $`G_{s,t}\succeq E_{p,q}`$ would hold if and only if s and t satisfy (5.3).

**What stands.** Nothing here contradicts a theorem or a lemma of the paper. Only the two numbers in (5.3) and what is built on them change.

## What is proved

**Theorem 1.** Let s, t ≥ 0, not both 0, and let p, q be real numbers with p + q = 3(s + t). Then $`G_{s,t}/E_{p,q}`$ is increasing on [1, ∞) if and only if s² + t² − 18st ≤ (p − q)².

**Corollary 2.** It is increasing for all real p, q with p + q = 3(s + t) if and only if $`9-4\sqrt5\le s/t\le9+4\sqrt5`$.

**Corollary 3 (below the critical line).** Let s + t = 1, p, q ≥ 0 and p + q ≤ 3. If

```math
\min(p,q)\le\tfrac12\Bigl(3-\sqrt{\max(0,\;1-20st)}\Bigr),
```

then the ratio is increasing. In particular p + q ≤ 2 is always enough. This condition is sufficient, not necessary. Numerically, for s − t = 0.95 it allows p = q up to 1.142, but p = q works up to about 1.486.

**How this compares with the paper** (on the line p + q = 3(s + t), with s ≥ t and p ≥ q ≥ 0):

| Range of t/s | the paper proves that the ratio increases for | Theorem 1 |
|---|---|---|
| from 1/3 to 1 | all p, q (Theorem 1.6) | all p, q |
| from 1/9 to 1/3 | q/p ≤ 7/8 (Corollary 5.7) | all p, q |
| from 0.0557 to 1/9 | q/p ≤ 1/2 (Theorem 1.5) | all p, q |
| from 0 to 0.0557 | q/p ≤ 1/2 (Theorem 1.5) | exactly for (p − q)² ≥ s² + t² − 18st |

**Remark 5.3 of the paper.** It says (p. 14), after a lemma on the quantity $`g_{1+d,1-d}(x)`$, which is x times the logarithmic derivative of $`G_{1+d,1-d}`$, minus 1:

> However, numerical evidence does suggest that $`\partial g_d(x)/\partial d`$ has character − or −|+, hence we would have a certain monotonicity property for large x also. Unfortunately the author has not been able to prove this fact.

The remark does not say in which variable the change of sign is meant.

- **As a statement in x, for fixed d, it is true** (Theorem 4 in [PROOF.md](PROOF.md)): for 0 < d < 1 the derivative is negative up to one point and positive after it, and for d = 1 it is negative. These are exactly the two patterns in the remark.
- **As a statement in d, for fixed x, it would not hold.** For x = 100 the derivative is positive at d = 0.1 and d = 0.5 and negative at d = 0.7 and d = 0.9.

## How the proof works

Put $`x=e^{2W}`$. After a reduction the claim says that a certain sum of products of hyperbolic functions of W is never negative. Its power series has simple coefficients $`a_n`$. The first two vanish, and the third is a positive multiple of (p − q)² − (s² + t² − 18st). So the condition is necessary. For the other direction, a theorem of the paper on Stolarsky means allows us to take |p − q| as small as the condition permits. For this value we show that no further coefficient is negative. In the main case $`a_n`$ is, as a function of n, a sum of seven exponential terms with three changes of sign. It can have at most three zeros (Descartes' rule of signs), and 1, 3 and 5 are three.

## What is not proved

- The exact region below the critical line, for p + q < 3(s + t). Corollary 3 gives only a part.
- Negative s or t. They are outside the range of the paper too. Numerically, for st < 0 the ratio seems to increase on the critical line exactly if |p − q| ≥ 3|s − t|.

## What was known, and by whom

- **Hästö (2002):** the question, that the condition is necessary for p, q ≥ 0 (Lemma 5.8), the cases in the table, and the comparison of Stolarsky means with each other (Theorem 1.1), which we use.
- **The ordinary inequality** $`G_{s,t}\ge E_{p,q}`$ was studied later by E. Neuman and Zs. Páles, *On comparison of Stolarsky and Gini means*, J. Math. Anal. Appl. 278 (2003), 274–284, and by P. Czinder and Zs. Páles, *Some comparison inequalities for Gini and Stolarsky means*, Math. Inequal. Appl. 9 (2006), 607–616. A monotone ratio implies the ordinary inequality, not the other way round.
- **Zhen-Hang Yang,** *On converses of some comparison inequalities for homogeneous means*, Hacettepe J. Math. Stat. 46 (2017), 629–644, quotes Hästö's result and gives another proof of a part of it, for the inequalities.
- The method (power series and Descartes' rule for sums of exponentials) is standard.
- **Another meaning of the word.** In H. Kosaki, *Strong monotonicity for various means*, J. Funct. Anal. 267 (2014), 1917–1958, "strong" refers to positive definite functions. That is a different notion.

## Check it yourself

```sh
sh check.sh        # about ten seconds, needs Python 3.9 with mpmath
```

Set `PYTHON` to choose an interpreter.

[check.py](check.py) checks with exact fractions the example, the coefficients $`a_n`$ and the inequalities of the proof for many n. It tests Theorem 1 numerically on the means themselves for 400 random parameters, some with negative q, and it shows the two readings of Remark 5.3 ([check.out](check.out)). The programs test finitely many cases. The statement for all parameters rests on the proof.

## Not checked

- Theorem 1.1 and Lemma 5.1 of the paper are used. They were read, and Theorem 1.1 was tested numerically, but we did not referee the paper.
- The quotations and formula (5.3) were compared with text extracted from the PDF of the article, where the layout of formulas is partly lost, and not with the page image.

## Use of AI

The notes, the programs, the refereeing, the search for prior work and the text of this page were made by Claude models (Anthropic). The work was directed by Finnegan Norris. Please cite Hästö for the question and for the necessary condition.
