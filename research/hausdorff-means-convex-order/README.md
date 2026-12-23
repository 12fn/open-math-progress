# Comparing Hausdorff means: Bennett's nine conjectures and Problem 4

**In short.** There are many ways to average a list of numbers $`x_0,x_1,\dots,x_n`$. One can take the ordinary average, or the average of averages, or put more weight on one end. A large family of such averages are the *Hausdorff means*. Each of them belongs to a probability distribution on the interval from 0 to 1.

In 2011 Grahame Bennett asked which of these averages are always at most as large as others, if the list is *convex*, that is, if its steps $`x_{k+1}-x_k`$ never decrease. Bennett listed nine conjectures, (I) to (IX), and proved (V) to (IX), and (I) and (III) for whole numbers α. The rest of (I) to (IV) stayed open. The paper says "I am unable to prove any of the conjectures (I)–(IV)".

**All nine are true, for all real α in the stated ranges. A second question in the paper, Problem 4, has the answer no.**

**The key is a well-known notion.** One average is always at most as large as the other exactly if its distribution is *less spread out* than the other one. In probability theory this is called the **convex order**, and there is a textbook test for it: draw the two densities. If they have the same mean and cross exactly twice, then the one that is higher in the middle is less spread out. For Bennett's means this can be read off from one derivative.

**An expert in probability will find this easy once the words "convex order" are said.** We say so openly. What this page adds is the translation, the short computation for non-integer α, and the counterexample to Problem 4.

**An example you can check by hand.** Take α = 1/2 in (II) and (IV), and the convex list (0, 0, 1). The three averages are the second moments of the three distributions:

| Gamma mean $`G(1/(\sqrt2-1))`$ | Hölder mean H(1/2) | Cesàro mean $`C(\sqrt2-1)`$ |
|---|---|---|
| $`\frac1{2\sqrt2-1}=0.5469\ldots`$ | $`\frac1{\sqrt3}=0.5773\ldots`$ | $`2-\sqrt2=0.5857\ldots`$ |

They come in the order that (IV) and (II) predict. The theorem says that this order holds for every convex list of any length.

> **Checking status (23 December 2026):** short hand proof, with exact and high-precision tests. The notes behind this page were refereed once, by a separate AI session with its own programs. The verdict was "sound", with small additions. The one-paragraph proof of (V) to (IX) and the "if and only if" were suggested by that session. They were proved again for this page, in a slightly different form. A second separate AI session then read the whole text of this page and checked it with its own programs. It found no error in the proofs and asked for corrections, mainly to the credits, which are made here. **The corrected sentences have not been checked again.** Nothing is checked in Lean. There has been no peer review, and no human expert has checked it.

> **Prior work (23 December 2026):** we found no earlier proof of (I) to (IV) for non-integer α and no answer to Problem 4. The method is standard, so somebody may have noticed it before. GitHub was searched by name and topic, code and issues, on the same day, with nothing relevant. See [audit/PRIOR_WORK.md](audit/PRIOR_WORK.md).

## The source

Grahame Bennett, *Mercer's inequality and totally monotonic sequences*, Mathematical Inequalities & Applications 14 (2011), no. 4, 747–775. The means are defined by their distributions (pp. 752–753):

| | density on [0, 1] | mean value |
|---|---|---|
| Cesàro C(α) | $`\alpha(1-\theta)^{\alpha-1}`$ | 1/(α + 1) |
| Hölder H(α) | $`\lvert\log\theta\rvert^{\alpha-1}/\Gamma(\alpha)`$ | $`2^{-\alpha}`$ |
| Gamma G(α) | $`\alpha\theta^{\alpha-1}`$ | α/(α + 1) |
| Euler E(α) | all weight at the point α | α |

A ≼ B means that A gives at most as much as B for every convex sequence and every n. For a whole number α, H(α) is the ordinary average taken α times. On p. 754 the paper lists:

> The conjectures are:
>
> - (I) $`C(2^\alpha-1)\preccurlyeq H(\alpha)`$ if α ⩾ 1;
> - (II) $`H(\alpha)\preccurlyeq C(2^\alpha-1)`$ if 0 < α ⩽ 1;
> - (III) $`H(\alpha)\preccurlyeq G\bigl(\tfrac1{2^\alpha-1}\bigr)`$ if α ⩾ 1;
> - (IV) $`G\bigl(\tfrac1{2^\alpha-1}\bigr)\preccurlyeq H(\alpha)`$ if 0 < α ⩽ 1;
> - (V) $`C(\alpha)\preccurlyeq G\bigl(\tfrac1\alpha\bigr)`$ if α ⩾ 1;
> - (VI) $`G\bigl(\tfrac1\alpha\bigr)\preccurlyeq C(\alpha)`$ if 0 < α ⩽ 1;
> - (VII) $`E\bigl(\tfrac1{\alpha+1}\bigr)\preccurlyeq C(\alpha)`$ if α > 0;
> - (VIII) $`E\bigl(\tfrac1{2^\alpha}\bigr)\preccurlyeq H(\alpha)`$ if α > 0;
> - (IX) $`E\bigl(\tfrac\alpha{\alpha+1}\bigr)\preccurlyeq G(\alpha)`$ if α > 0.

And on p. 774:

> PROBLEM 4. Suppose that a and b are totally monotonic sequences satisfying $`a_0=b_0`$ and $`a_1=b_1`$. If $`a_n\leqslant b_n`$ and $`\Delta^na_0\leqslant\Delta^nb_0`$ (n = 0, 1, 2, …), does it follow that the sequence $`\frac{b_{n+2}-a_{n+2}}{(n+1)(n+2)}`$ is totally monotonic?

(A sequence is *totally monotonic* if all its differences $`\Delta^na_k=\sum_j(-1)^j\binom nja_{j+k}`$ are ≥ 0.)

**What stands.** Nothing here contradicts a result of the paper. The conjectures were right.

## What is proved

1. **The translation.** $`H_\mu\preccurlyeq H_\nu`$ holds if and only if ∫φ dμ ≤ ∫φ dν for every continuous convex function φ on [0, 1].
2. **All nine conjectures,** (I) to (IX), for all real α in the stated ranges. So also the four statements of Problem 3 in the paper (pp. 773–774), which say the same as (I) to (IV) in terms of total monotonicity.
3. **Problem 4 has the answer no.** An example is

```math
a_n=\frac{1+3^n}{2\cdot4^n},\qquad b_0=1,\quad b_n=\frac16+\frac23\cdot\frac1{2^n}\ (n\ge1).
```

All assumptions hold. But for $`\rho_n=\frac{b_{n+2}-a_{n+2}}{(n+1)(n+2)}`$ the third difference $`\rho_3-3\rho_4+3\rho_5-\rho_6`$ is −11/18350080, which is negative. With the four numbers $`\rho_3,\dots,\rho_6`$ = 7/2048, 1081/368640, 41/16384, 23437/11010048 this can be checked with pencil and paper.

The proofs are in [PROOF.md](PROOF.md).

## How the proof works

A convex list gives a convex function (its Bernstein polynomial), so the comparison of the averages is the convex order of the distributions. For (I) and (II) put θ = $`e^{-u}`$ and β = $`2^\alpha-1`$. The logarithm of the quotient of the two densities has the derivative

```math
\frac{\alpha-1}{e^u-1}\left[\frac{e^u-1}u-\frac{\beta-1}{\alpha-1}\right].
```

The first term in the bracket grows from 1 to ∞, and the second is a number larger than 1. So there is exactly one change of sign, the densities cross exactly twice, and the test applies. For (III) and (IV) it is even simpler. (V) and (VI) are of the same kind, and (VII) to (IX) are Jensen's inequality.

Problem 4 asks whether it is enough to compare all moments. It is not, because this is weaker than the convex order. In the example the distribution μ has two points, 1/4 and 3/4, and ν has weight 1/6, 2/3, 1/6 at 0, 1/2, 1. All moments of ν are at least as large, but the mean distance from the centre is 1/4 for μ and only 1/6 for ν.

## What is not proved

- A list of all comparable pairs of Hausdorff means. Bennett's Problem 2 asks for further comparisons. The translation reduces each case to the convex order.

## What was known, and by whom

- **Bennett (2011):** the question, the theorem that the comparison is the same as total monotonicity of a sequence (Theorem 1), the proofs of (V) to (IX), and of (I) and (III) for whole numbers α, and a complete answer for beta distributions (Theorem 5). In place of (VII) to (IX) the paper even proves $`E(\mu_1)\preccurlyeq H_\mu`$ for every Hausdorff mean, where $`\mu_1`$ is the mean value (Conjecture X, p. 767, proved on pp. 768–770).
- **Counting changes of sign is in the paper too.** Bennett uses it for the *rows* of the matrices (Lemmas 9 and 10, Theorem 5), with reference to Laguerre and to a lemma of Levin and Stečkin. Our step is to use it for the *distributions* instead. There it becomes one computation for all n.
- **The convex order and the test with two crossings** are textbook material. The test is usually connected with the names Karlin and Novikoff (*Generalized convex inequalities*, Pacific J. Math. 13 (1963)).
- **Not the same conjecture:** X.-T. Su (*Proof of a monotonicity conjecture*, Math. Inequal. Appl. 21 (2018), 91–98) and U. Abel and V. Kushnirevych (*On Bennett's conjecture and complete monotonicity*, Math. Inequal. Appl. 22 (2019), 165–173) write about a conjecture of Bennett too. That is a different one, from the paper *Hausdorff means and moment sequences*, Positivity 15 (2011), 17–48.

## Check it yourself

```sh
sh check.sh        # a few seconds, needs Python 3.9
```

Set `PYTHON` to choose an interpreter.

[check.py](check.py) checks Problem 4 with exact fractions. It tests (I) to (IX) for 16 values of α on the matrices themselves, for all convex sequences and all rows up to n = 14, and tests total monotonicity up to order 23, with 90 digits ([check.out](check.out)). The programs test finitely many cases. The theorems rest on the proof.

## Not checked

- The quotations were compared with the text extracted from the PDF of the article, where the layout of formulas is partly lost, and not with the page image.
- The paper of Karlin and Novikoff was not opened. The test is proved in full in PROOF.md.
- No list of papers citing Bennett (2011) was available.

## Use of AI

The notes, the programs, the refereeing, the search for prior work and the text of this page were made by Claude models (Anthropic). The work was directed by Finnegan Norris. Please cite Bennett for the means, the question and the conjectures.
