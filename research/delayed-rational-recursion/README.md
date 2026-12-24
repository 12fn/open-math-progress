# A recursion with a delay: when does it settle down?

**In short.** Each new value of a sequence is computed from the current value and from one value m steps earlier:

x_{n+1} = 1 + p · x_{n−m} / x_n².

The number m is the delay, and p is a constant between 3/4 and 1. G. L. Karakostas studied this recursion in 2023. For the delay 1 the balance value is unstable, and solutions can be attracted by a solution that jumps back and forth between two values. For the delay 2 the solutions near the balance value settle down there. Karakostas conjectured that all odd delays behave like 1, and all even delays like 2.

- **Odd delays: the conjecture is right**, in the local sense in which the paper proves it for m = 1. The balance value is unstable. There is exactly one solution that alternates between two values, and it attracts all solutions that start close to it.
- **Even delays: the conjecture is right for m = 4, and wrong for every even m ≥ 6.** For each such m there is a number p_m < 1, and for p between p_m and 1 the balance value is unstable. For example p_6 = 0.99597 and p_8 = 0.89822.

![Left: two solutions for p = 0.96. With delay 6 the solution stays at 1.6, with delay 8 it oscillates between 1.14 and 2.80. Right: for even delays from 2 to 20 the part of the interval 3/4 to 1 where the balance value is stable. It is everything for 2 and 4, and gets smaller from 6 on.](picture.svg)

> **Status (24 December 2026):** proved by hand ([PROOF.md](PROOF.md)). One AI session found the theorem for odd m and the failure for large even m. A second session refereed this and found the exact threshold for even m. A third session proved everything again and wrote this page. The odd case and the example m = 6 are partly in [Lean 4](lean/README.md). A fourth session refereed this page. No human expert has checked it. The threshold for even m is a special case of known theorems on linear recursions, see [below](#what-is-known-and-what-is-added).

## Examples with a calculator

**Delay 1, p = 0.84.** Take the values 4.2 and 1.05 in turn.

- After 1.05, with 4.2 one step before: 1 + 0.84 · 4.2/1.05² = 1 + 3.2 = **4.2**.
- After 4.2, with 1.05 one step before: 1 + 0.84 · 1.05/4.2² = 1 + 0.05 = **1.05**.

So the sequence 4.2, 1.05, 4.2, 1.05, … is a solution. If m is odd, the value m steps before the current one is always the other one of the two. So the same sequence is a solution for every odd m.

**Delay 8, p = 0.96.** The balance value is 1.6, because 1 + 0.96/1.6 = 1.6. A sequence that starts at 1.6 stays there. But a small error grows, by about 0.74 percent in each step. In a simulation the values end up between 1.14 and 2.80.

With delay 6 and the same p, small errors die out. For p above 0.99597 they grow for the delay 6, too.

## The statements

Let m ≥ 1 be an integer and 3/4 < p < 1. The balance value (the equilibrium) is L = (1 + √(1+4p))/2. Let b = p/L², which is a number between 1/3 and 0.382. *Stable* means here: locally asymptotically stable. Solutions that start close enough stay close and tend to it.

1. **m odd.** The equilibrium is unstable. There is exactly one solution of period 2, up to a shift. Its values are p(1 ± √(4p−3))/(2(1−p)). It is locally asymptotically stable.
2. **m even.** Let u and φ be the angles between 0 and π with cos u = (1+3b²)/(4b) and cos φ = (5b²−1)/(4b²). If m < φ/u, the equilibrium is locally asymptotically stable. If m > φ/u, it is unstable.
3. The number φ/u falls from infinity to 5.9453… as p goes from 3/4 to 1. So for m = 2 and m = 4 the equilibrium is stable for all p in (3/4, 1). For each even m ≥ 6 there is p_m with 3/4 < p_m < 1. The equilibrium is stable for p < p_m and unstable for p > p_m.

| m | 6 | 8 | 10 | 12 | 14 | 16 | 20 |
|---|---|---|---|---|---|---|---|
| p_m | 0.99597 | 0.89822 | 0.85025 | 0.82274 | 0.80537 | 0.79363 | 0.77919 |

An exact example for m = 6 is p = 1155/1156. Then L = 55/34 and b = 21/55.

**The idea for even m.** Small deviations from the equilibrium follow a linear recursion. It is stable if all roots of z^{m+1} + 2b z^m − b lie inside the unit circle. If b grows, roots can leave the circle but never come back. A root on the circle gives a triangle with the sides 1, b and 2b, and u and φ are two of its angles.

**Not claimed.** All statements are local. We say nothing about solutions that start far away. For p = p_m exactly, the linear recursion does not decide.

## What was asked

**G. L. Karakostas**, *On a conjecture for the difference equation x_{n+1} = 1 + p x_{n−m}/x_n²*, AIMS Mathematics 8 (2023), 22714–22729, [doi 10.3934/math.20231156](https://doi.org/10.3934/math.20231156). E_m is the recursion with the delay m. Section 3.4, page 22726:

> "We close this work with the following conjecture:
> Conjecture: For p ∈ (3/4, 1) the solutions of E_m have a behaviour similar to E_1, for m odd, and similar to E_2, for m even."

The discussion after it says that "some graphing settings push us to believe that for p in this interval the behaviour of the solutions is exactly like the two cases, we have examined". The introduction says about the solutions: "if m is an odd positive integer, then they are as in case m = 1, while if m is even, they are as in case m = 2". The two cases are:

- Theorem 3.2, m = 1: there is a solution of period 2 that is asymptotically stable, and the equilibrium is unstable.
- Theorem 3.3, m = 2: there is a unique equilibrium, "which is asymptotically stable".

The introduction calls both kinds of stability local. "Similar behaviour" is not defined in the paper. We read it as: the statements of these two theorems hold for the other delays. In this reading the even part is false for every even m ≥ 6.

## What is known and what is added

- **Known, E. Taşdemir, M. Göcen and Y. Soykan** (Miskolc Math. Notes 23 (2022), 471–484, [doi 10.18514/MMN.2022.3996](https://doi.org/10.18514/MMN.2022.3996)): for p < 3/4 the equilibrium is locally asymptotically stable for every m. For even m there is no solution of period 2.
- **Known, Karakostas:** for 1/2 ≤ p ≤ 3/4 the equilibrium attracts all positive solutions, for every m. The cases m = 1 and m = 2 for p in (3/4, 1). The two values of the alternating solution for m = 1 are the same as here. The paper also notes that for odd m the solutions of the equation for the case m = 1 solve the general equation.
- **Known, linear recursions:** S. A. Kuruklis (J. Math. Anal. Appl. 188 (1994), 719–731, [doi 10.1006/jmaa.1994.1457](https://doi.org/10.1006/jmaa.1994.1457)) gave necessary and sufficient conditions for the stability of y_{n+1} − a y_n + b y_{n−k} = 0, for all real a, b and all delays k. The theorem is quoted in a [conference abstract](https://archive.math.muni.cz/conference/cdeit/abstracts/cermak.pdf) of J. Čermák. V. G. Papanicolaou (Math. Mag. 69 (1996), 34–43, [doi 10.2307/2691392](https://doi.org/10.2307/2691392)) described the same region in another way, and J. Čermák and co-authors gave explicit forms (J. Difference Equ. Appl. 18 (2012), 1781–1800). J. Čermák and P. Tomášek (Funkc. Ekvacioj 57 (2014), 91–106, [doi 10.1619/fesi.57.91](https://doi.org/10.1619/fesi.57.91)) treated y_{n+2} + α y_n + β y_{n−k} = 0. For k = 2m their condition is the condition m < φ/u of this page. **So the threshold for even m is a special case of known theorems, also in this form.** We read the abstract and the summaries of the papers of 1994, 1996 and 2014 in zbMATH, not the papers. The proof here is complete and does not use them.
- **Added here:** the stability of the alternating solution for every odd m, the numbers p_m for this recursion, and the conclusion for the conjecture.

These are routine methods. An expert will find the page easy.

## Prior work

**The search (24 December 2026).** We found no earlier answer to the conjecture in these places:
- OpenCitations: no paper is listed that cites Karakostas 2023. Seven papers are listed that cite Taşdemir, Göcen and Soykan. One of them is the paper of Karakostas. For one paper the list gives no title. Most of the others are about other recursions, by their titles. Two we looked at more closely: M. Göcen (2025) studies another recursion, by its abstract. E. Taşdemir and Y. Soykan, *Global dynamics of a class of difference equation*, Math. Methods Appl. Sci. 49 (2026), 6898–6911, [doi 10.1002/mma.70423](https://doi.org/10.1002/mma.70423), studies a recursion with a sum in the numerator and a square in the denominator. **We could read only a part of its abstract, and it may be relevant**;
- DataCite: no title or abstract with the name Karakostas and "difference equation" that mentions the conjecture;
- several extended web searches, for the recursion and for papers that cite Karakostas;
- public lists of results of AI-assisted projects.

**Not done:** Crossref and GitHub were not searched. The lists of OpenCitations are not complete.

## Checking

One AI session found the result, a second one refereed it with its own program, and corrected the statement for even m. A third session proved every step again by hand, including the threshold, and wrote check.py, the Lean file and this page. A fourth session refereed the page with its own programs, and found that the threshold is in print. Its corrections are included. There has been no peer review.

```sh
sh check.sh        # about a second, needs Python 3.9
```

[check.py](check.py) decides with exact fractions whether all roots lie inside the unit circle. It does this for the alternating solution in 228 cases with odd m, and for the equilibrium in 690 cases with even m, which agree with the threshold ([check.out](check.out)). It checks two exact examples, m = 6 and m = 8, and the table. Planted errors must be caught. The cases are tests, not a proof. [picture.py](picture.py) draws the picture. The [Lean file](lean/README.md) has its own check.

## Use of AI

The proofs, the Lean file, the programs, the picture, the search and the text of this page were made by Claude models (Anthropic). The work was directed by Finnegan Norris. Please cite Karakostas for the conjecture.
