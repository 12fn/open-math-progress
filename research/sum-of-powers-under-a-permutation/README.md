# Sums of powers under a permutation: a conjecture of 2017

**In short.** For two positive numbers a and b it is a classical fact that $`a^b+b^a>1`$. What happens with more numbers, if each number is raised to the power of another one from the list? For three numbers one can form

```math
a^b+b^c+c^a .
```

In 2017 Ata Abu-As'ad and Omar Hirzallah conjectured that such a sum of m terms is always larger than m/2. So for three numbers it would be larger than 3/2. **This does not hold.** The sum can come as close to 1 as we like, no matter how many numbers there are in the circle. It never goes below 1.

**An example you can check by hand.** Take a = 1/100, b = 1/2, c = 4:

- $`a^b=\sqrt{1/100}=1/10`$,
- $`b^c=(1/2)^4=1/16`$,
- $`c^a=4^{1/100}`$, the 100th root of 4. It is less than 1.03, because $`1.03^{100}\ge1+100\cdot0.03=4`$.

So the sum is less than 0.1 + 0.0625 + 1.03 = 1.1925. (It is 1.176…) With a = 1/10000, b = 1/2, c = 10 it is 1.0112…

**Why it works.** A tiny number to an ordinary power is close to 0. An ordinary number less than 1 to a large power is close to 0. Only the last term, a large number to a tiny power, is close to 1. With two numbers there is no room for this, and there the conjecture agrees with the classical fact.

**The exact answer for every permutation.** The conjecture allows any permutation σ in the exponents: the sum of all $`a_i^{a_{\sigma(i)}}`$. If σ has f fixed points and c cycles of length at least 2, then the greatest lower bound of the sum is

```math
c+f\,e^{-1/e},\qquad e^{-1/e}=0.6922\ldots
```

So the conjecture holds for σ exactly if this number is at least m/2.

> **Checking status (23 December 2026):** short hand proof, with exact and numerical tests. The notes behind this page were refereed once, by a separate AI session with its own programs. The verdict was "sound with fixes": a later paper with a stronger statement had been missed. It is discussed here. A second separate AI session then read the whole text of this page and checked it with its own programs. It found no error in the proofs and asked for corrections, which are made here. **The corrected sentences have not been checked again.** Nothing is checked in Lean. There has been no peer review, and no human expert has checked it.

> **Prior work (23 December 2026):** we found no earlier note that the conjecture fails. A paper of 2019 states a stronger inequality as a corollary, see below. GitHub was searched by name and topic, code and issues, on the same day, with nothing relevant. See [audit/PRIOR_WORK.md](audit/PRIOR_WORK.md).

## The source

Ata Abu-As'ad and Omar Hirzallah, *Some inequalities for powers of positive definite matrices*, Mathematical Inequalities & Applications 20 (2017), no. 1, 13–27, [doi:10.7153/mia-20-02](https://doi.org/10.7153/mia-20-02). On pp. 21–22:

> CONJECTURE 3.5. Let $`a_1,\dots,a_m`$ be positive real numbers and let σ be a permutation of the set {1, …, m}. Then
>
> (3.4)   $`\sum_{i=1}^ma_i^{a_{\sigma(i)}}>\frac m2.`$
>
> In particular, $`\left(\sum_{i=1}^{m-1}a_i^{a_{i+1}}\right)+a_m^{a_1}>\frac m2.`$
>
> If the inequality (3.4) is true, then other matrix type inequalities related to the inequalities (3.1), (3.2), and (3.3) can be obtained.

**What stands.** Nothing here contradicts a theorem or a lemma of that paper. Lemma 3.1 there proves (3.4) for the permutation σ(i) = m + 1 − i, which has no cycle longer than 2. The matrix inequalities in the paper use only this case.

## A stronger inequality in a later paper

Fadi Alrimawi, *Inequalities for certain powers of several positive definite matrices*, Mathematical Inequalities & Applications 22 (2019), no. 3, 1027–1035, [doi:10.7153/mia-2019-22-70](https://doi.org/10.7153/mia-2019-22-70), states in Corollary 2.3 (pp. 1029–1030) for every permutation σ, and in particular for the cyclic sum,

```math
\sum_{i=1}^ma_i^{\,a_{\sigma(i)}}\ \ge\ \frac m2\,(1+l^2),\qquad l=\min_ia_i .\qquad(2.4)
```

As this is more than (3.4), **the examples above contradict it too:** for (1/10000, 1/2, 10) the left side is less than 1.012 and the right side is more than 1.5. The step in the proof that does not hold in general is $`a_i^{a_j}\ge\min(a_i^{a_i},a_j^{a_j})`$. For $`a_i=1/10000`$ and $`a_j=1/2`$ the left side is 0.01, and the right side is 0.707….

**What is not affected.** Theorem 2.2 of that paper, which is the case σ(i) = m + 1 − i, and the matrix inequalities built on it. More generally, (2.4) is true if no cycle of σ is longer than 2. This follows from the inequalities (2.1) and (2.2) of the paper. Remark 3.7 there says that (2.4) can be used for further matrix inequalities. This would need σ of that kind.

## What is proved

**Theorem.** For all positive $`a_1,\dots,a_m`$ and every permutation σ with f fixed points and c cycles of length at least 2,

```math
\sum_{i=1}^ma_i^{\,a_{\sigma(i)}}\ \ge\ c+f\,e^{-1/e},
```

with strict inequality if c ≥ 1. The constant cannot be improved.

**Consequences.**

| Cycles of σ | m | lower bound | m/2 | Conjecture |
|---|---:|---:|---:|---|
| all of length 1 or 2 | any | at least m/2 | | true |
| one 3-cycle | 3 | 1 | 1.5 | not true |
| one 3-cycle and 1 fixed point | 4 | 1.692… | 2 | not true |
| one 3-cycle and 2 fixed points | 5 | 2.384… | 2.5 | not true |
| one 3-cycle and 3 fixed points | 6 | 3.076… | 3 | true |
| one cycle of length m ≥ 3 | m | 1 | m/2 | not true |

The proof is half a page and uses only Bernoulli's inequality. It is in [PROOF.md](PROOF.md).

## What is not proved

- For permutations with a cycle longer than 2 for which the conjecture is true, such as a 3-cycle with three fixed points, we did not decide whether the stronger inequality (2.4) is true.

## What was known, and by whom

- $`a^b+b^a>1`$ is classical. The paper of 2017 quotes it from the literature.
- That $`x^y+y^z+z^x>1`$ is, as far as we know, a known exercise, but we have no reference for it. The same bound for longer circles has probably been noticed too.
- **Abu-As'ad and Hirzallah (2017):** the question, the case σ(i) = m + 1 − i, and the bound $`a^a\ge e^{-1/e}`$ in this connection (Lemma 2.12).
- An expert would find the example quickly. What we add is the example itself, the exact constant for every permutation, and the remark on the later paper.

## Check it yourself

```sh
sh check.sh        # about one second, needs Python 3.9
```

Set `PYTHON` to choose an interpreter.

[check.py](check.py) checks the two examples with exact fractions. It tests the lower bound for 100,000 random lists and permutations, and it shows with explicit numbers that the bound is nearly reached for all types of permutations of up to 7 things without cycles longer than 4 ([check.out](check.out)). The programs test finitely many cases. The theorem rests on the proof.

## Not checked

- The quotations were compared with the text extracted from the PDF files of the articles, where the layout of formulas is partly lost, and not with the page images.
- Inequality (2.1) of the 2019 paper is quoted there from an earlier paper, which was not opened. We tested it numerically.

## Use of AI

The notes, the programs, the refereeing, the search for prior work and the text of this page were made by Claude models (Anthropic). The work was directed by Finnegan Norris. Please cite Abu-As'ad and Hirzallah for the question and the conjecture.
