# How large can the inner pentagon be? A conjecture of Mabry and Nikonorov, and three best shapes

**In short.** Take a convex pentagon ABCDE. Put a point on each side so that it divides the side in the ratio k : 1, and join each vertex to the point on the side after next: A to the point on BC, B to the point on CD, and so on. The five lines bound a small inner pentagon. How much of the area can it take? R. D. Mabry and Yu. G. Nikonorov (December 2026) answered this for k = 1 and conjectured a value M(k) for every k > 0. **By a computer-assisted proof, given here, their value is right for all k up to about 5.177. For larger k two other shapes take over.**

| k | the best pentagon | its value |
|---|---|---|
| up to k_a = 5.1773 | the one that the authors conjectured: a triangle with two more vertices on two sides | M(k), as conjectured |
| from k_a to k_b = 5.4945 | a quadrilateral with the fifth vertex on one side | a little more than M(k), no formula known to us |
| from k_b on | the regular pentagon | R(k) = (k + φ)² / (φ²(φ²k(k + 1) + 1)) |

Here φ = (1 + √5)/2 is the golden ratio. The two numbers are rounded; the proof gives 5.17725 < k_a < 5.17732 and 5.49445 < k_b < 5.49452. So among the whole numbers the conjecture is right for k = 1, 2, 3, 4, 5 and not for k ≥ 6.

- **That M(k) is too small for large k** can be checked by hand, and for all k ≥ 6 it is also proved in Lean 4. One pentagon is enough for all these k: (2, −1), (2, 0), (0, 2), (−1, 2), (0, 0). For k = 6 it has the part 0.1977, and M(6) = 0.1954.
- **That nothing beats the three shapes** is a proof with a computer. It goes through all pentagons with certified bounds. A second program confirms it, except for two very short intervals around k_a and k_b.

![Top: the three best shapes with their inner pentagons. Left the triangle of the paper for k = 3, 28.4 percent of the area; in the middle a quadrilateral with a vertex on one side for k = 5.3, 20.8 percent; right the regular pentagon for k = 20, where the five lines form a five-pointed star, 16.2 percent. Bottom: M(k) and the ratio of the regular pentagon as functions of k; a narrow band marks the values between 5.177 and 5.494.](picture.svg)

## The reason: a five-pointed star

Let A₁ be the point on AB with |AA₁| : |A₁B| = k, and B₁ on BC, C₁ on CD, D₁ on DE, E₁ on EA in the same way. The five lines are AB₁, BC₁, CD₁, DE₁, EA₁. The area of ABCDE is S, and the area of the inner pentagon is s.

If k is very large, B₁ is almost at C. Then the line AB₁ is almost the diagonal AC, and the five lines together are almost the five-pointed star of the diagonals.

For the star itself the answer is known. **J. Cho, D. Ismailescu, Y. Kim and A. W. Lee** (2018) proved that the inner pentagon of the five diagonals has at most the part (7 − 3√5)/2 = 0.1459 of the area, and that exactly the *affine images* of the regular pentagon reach this. (These are the shapes that one gets by stretching or slanting the whole plane evenly.) On the other hand M(k) tends to (5√5 − 11)/2 = 0.0902 for large k, as Mabry and Nikonorov note. With the golden ratio φ = (1 + √5)/2 these two numbers are 1/φ⁴ and 1/φ⁵. So in the limit the regular pentagon is ahead of M(k) by the factor φ. The question is where this begins, and what is the best in between.

## An example by hand: k = 6

A = (2, −1), B = (2, 0), C = (0, 2), D = (−1, 2), E = (0, 0). The area is S = 4.

The points on the sides are B₁ = (2/7, 12/7), C₁ = (−6/7, 2), D₁ = (−1/7, 2/7), E₁ = (12/7, −6/7), A₁ = (2, −1/7). The five lines are

| line | equation |
|---|---|
| AB₁ | 19x + 12y = 26 |
| BC₁ | 7x + 10y = 14 |
| CD₁ | y = 12x + 2 |
| DE₁ | 20x + 19y = 18 |
| EA₁ | x + 14y = 0 |

Neighbouring lines meet in (46/53, 42/53), (−6/127, 182/127), (−5/62, 32/31), (28/29, −2/29) and (182/127, −13/127). This gives 2s = 8624/6731 + 263/3937 − 891/899 + 0 + 8242/6731 = 1.58142, so s/S = **0.19768**.

M(6) is the largest number x for which the polynomial (7) of the paper is 0. The polynomial stands in the next section. For k = 6 and y = 49x this polynomial is, up to a factor, y³ + 423y² − 4197y + 533. It is 110.2 at y = 9.6, and it increases for y ≥ 5. So all its roots are below 9.6, and M(6) < 9.6/49 < **0.1960**. (More exactly, M(6) = 0.19538.)

## What was asked

**Richard D. Mabry and Yuriĭ G. Nikonorov**, *The Popoviciu problem for pentagons*, [arXiv 2612.31904v1](https://arxiv.org/abs/2612.31904v1), 17 December 2026. The question goes back to a problem of Tiberiu Popoviciu from 1943 on quadrilaterals with k = 1. On page 10:

> "Conjecture 1. For any positive k, we have the inequality s ≤ M(k) · S for any pentagon ABCDE. If S ≠ 0, then the equality s = M(k) · S holds if and only if b = c = 0, u = u⋆, v = v⋆ in a suitable parametrization. In particular, the equality C₂(k) = M(k) holds."

Here C₂(k) is the smallest constant with s ≤ C₂(k) · S for all convex pentagons, and b, c, u, v are the four numbers by which the paper describes a pentagon. M(k) is the largest root of

x³ + (11k² + 5k − 3)/(k + 1)² · x² − (k⁴ + 10k³ + 19k² + 10k − 3)/(k + 1)⁴ · x + (k³ + 8k² + 5k − 1)/(k + 1)⁶.

It is the largest value of s/S among the triangles EBC with A on the side EB and D on the side EC. The one that reaches it is called *the pentagon of the paper* below. The formulas of the paper for M(k) are right, and M(k) is reached for every k. So the true maximum is at least M(k). The question is only whether other pentagons do better. The authors write that the conjecture is based on numerous experiments.

## The answer

**Theorem.** Let C₂(k) be the largest value of s/S for the ratio k. As in the paper, a vertex may also lie on the segment between its two neighbours. (Without such pentagons the numbers C₂(k) are the same, but for k < k_b no pentagon reaches them exactly.)

1. *(with a computer)* There are two numbers k_a and k_b, 5.17725 < k_a < 5.17732 and 5.49445 < k_b < 5.49452, such that
   - C₂(k) = M(k) for 0 < k ≤ k_a. For k < k_a exactly the pentagon of the paper and its affine images reach it, as conjectured;
   - for k_a < k < k_b, C₂(k) is larger than M(k) and R(k), and only quadrilaterals with the fifth vertex on one side reach it;
   - C₂(k) = R(k) for k ≥ k_b. For k > k_b exactly the regular pentagon and its affine images reach it.
2. For every real k ≥ 6 the pentagon (2, −1), (2, 0), (0, 2), (−1, 2), (0, 0) has s/S > (7k + 17)/(50k) > M(k).
3. The regular pentagon has s/S = R(k). There is one number k₀ = 5.44356… such that this is below M(k) for k < k₀, equal for k = k₀, and above M(k) for k > k₀.
4. There is a number k₁ = 5.20140… such that for k > k₁ the pentagon of the paper is no longer a *local maximum*, that is, a small change can improve it: if its vertex D is moved a little outwards, parallel to BC, then s/S grows.
5. For k = 5.4 the pentagon (7, 0), (10, 0), (0, 10), (−1, 8), (0, 0) has s/S = 0.20629. This is more than M(5.4) = 0.20603 and more than the regular pentagon has, 0.20565.

Points 2 to 5 do not use the big computation. The proof of point 1 is in [MAXIMUM.md](MAXIMUM.md), that of the others in [PROOF.md](PROOF.md).

| k | M(k) | regular pentagon |
|---|---|---|
| 1 | **0.50903** | 0.41982 |
| 2 | **0.35608** | 0.29925 |
| 3 | **0.28351** | 0.25129 |
| 4 | **0.24157** | 0.22593 |
| 5 | **0.21439** | 0.21033 |
| 6 | 0.19538 | **0.19978** |
| 7 | 0.18137 | **0.19219** |
| 10 | 0.15524 | **0.17841** |
| 20 | 0.12335 | **0.16220** |
| k → ∞ | 0.09017 | **0.14590** |

Bold is the largest possible value, by point 1, so with a computer. For k = 1 this is the theorem of the authors, and for k → ∞ the theorem of Cho, Ismailescu, Kim and Lee.

In between, the third shape is only a little better. For k = 5.3 the best value is about 0.20814, and M(5.3) = 0.20801. The lead over the better one of the other two shapes stays below 0.0004 (this is only computed with floating-point numbers). At k_a the best shape changes with a jump: the vertex D is suddenly outside. This is why k_a is a little smaller than k₁.

The pentagon in point 5 has three corners on one line. If (7, 0) is replaced by (7, −0.001), all five angles are smaller than 180 degrees, and the statement stays true.

**The idea of the proof of point 1.** Cut off the triangle at each vertex, between its two neighbours. The areas of these five *ears* determine s/S by a short formula, and by an old formula of Gauss four of them determine the fifth. So there are only four numbers and k. For k ≤ 1/19 a short proof by hand is enough. For all larger k the computer cuts the set of all these numbers into small boxes and shows with certified bounds that a box has no better pentagon. The boxes near the best pentagons need an argument: near the pentagon of the paper two ears are 0, and the program shows that a smaller ear is always better there; what remains is done by hand. Near the regular pentagon it shows that the function is curved downwards in all directions.

## What is known and what is added

- **k = 1, upper bound:** F. A. Dudkin proved s < (13/25)·S, and K. O. Kizbikenov s < (51/100)·S. Mabry and Nikonorov proved the exact bound M(1) = 0.5090293…, with all cases of equality. We did not check its proof. Point 1 of this page gives the same value for k = 1 in another way, with a computer.
- **Lower bound, all k:** Mabry and Nikonorov proved s ≥ S/((k + 1)(k² + k + 1)), which is sharp; for k = 1 this is the bound S/6 of Dudkin. Nothing on this page touches this theorem either.
- **The star of the diagonals (k → ∞):** solved by Cho, Ismailescu, Kim and Lee in *On the area of the polygon determined by the short diagonals of a convex polygon*, Acta Math. Hungar. 160 (2020), 72–87, [doi:10.1007/s10474-019-00949-y](https://doi.org/10.1007/s10474-019-00949-y). We read the preprint of 2018, [arXiv 1812.07682](https://arxiv.org/abs/1812.07682), where it is Theorem 1.2. That Conjecture 1 fails for all very large k follows at once from the regular pentagon and the limit of M(k).
- **Added here:** the largest value for all k (with a computer, and between k_a and k_b without a formula), the examples, the formula for the regular pentagon in this problem, and the point k₁. For the star, point 1 agrees with the theorem above. The proof of point 1 uses neither of the two theorems.
- **Not answered:** a formula for the third shape, and a proof of point 1 without a computer.

The main results of the paper are two theorems. This page is about its conjecture.

## Prior work

**The search (24 December 2026).** The paper was one week old. We found no answer to the conjecture in these places:

- DataCite: records with the names of the two authors since 1 December 2026, and records with "Popoviciu" together with pentagon, quadrilateral, polygon or area;
- one extended web search on the problem with a general ratio k. It found the paper, summaries of it, and the two older papers on [quadrilaterals](https://arxiv.org/abs/1806.03345) and on the star;
- our own list of results, and public lists of recent proofs made with AI.

**Not searched:** GitHub, Crossref and zbMATH for this question. We have seen only the first version of the paper. A later version may say more about the conjecture.

## Checking

```sh
sh check.sh                    # a few seconds, needs Python 3.9
sh check-maximum.sh            # point 1, about 6 minutes, needs a C++ compiler
sh check-maximum.sh second     # the second program, about 11 minutes
```

[check.py](check.py) works with exact fractions and with exact numbers a + bφ. It first compares the direct computation of the inner pentagon with the formulas (4) and (6) of the paper for 300 random pentagons and random k. So the page and the paper speak about the same figure, with the ratio k in the same direction. Then it checks the numbers of points 2 to 5, the table, and the hand part of the proof of point 1 on random pentagons. At the end, six false statements must be recognised as false ("planted errors" in [check.out](check.out)). [picture.py](picture.py) draws the picture.

[maximum.cpp](maximum.cpp) is the first program for point 1. It uses floating-point numbers with directed rounding, so every bound is on the safe side. [second.cpp](second.cpp) uses whole numbers only, another way to cut the region, and other formulas. It confirms point 1 outside the two intervals (5.17725, 5.17732) and (5.49445, 5.49452). The outputs are in [maximum.out](maximum.out) and [second.out](second.out). Both programs must also refute false statements. The proof relies on these programs, the compiler and the processor.

The folder [lean/](lean/) has a proof in **Lean 4** with Mathlib that the inequality of Conjecture 1 fails for every real k ≥ 6 (point 2), without gaps (`sorry`) and with the three standard axioms only. The other points are not in Lean.

## Status and use of AI

The examples, the proofs, the Lean file, the programs, the picture, the search, the referee report and the text of this page were made by Claude models (Anthropic). One AI session found the area formula and noticed, with floating-point numbers, that the regular pentagon is better for k = 20. Another one did the rest, including both programs for point 1. A further AI session (also a Claude model) refereed points 2 to 5 on 24 December 2026. It started from the paper with its own program, derived every step of the proof again, compared the Lean statement with the paper, and found no error. Point 1 and MAXIMUM.md came later. Another AI session (also a Claude model) refereed their mathematics on the same day. It derived the area formula and the lemmas again, followed the whole chain of the proof, and searched with its own programs for a better pentagon for 43 values of k. It found none. It found no error in the result, and it closed a gap: the programs now also test that the pentagons used for comparison between k_a and k_b are allowed ones. A further AI session read both programs line by line, repeated both runs completely, and wrote a third program, which confirms the values up to a small tolerance. It found the same missing test, and in the second program a place where large numbers were cut off, so that some of its bounds were not strict. Both are corrected, and both programs were then run again completely. The work was directed by Finnegan Norris. No human expert has checked it. Please cite Mabry and Nikonorov for the problem and the conjecture.
