# Second Hankel determinants in the class U: |a_n a_{n+2} − a_{n+1}²| ≤ 1

**In short.** Take the list 1, 0, 1/2, 1/4, 1/4, 1/4, 3/16, … After the first three numbers, each one is half of the number two places before plus a quarter of the number three places before. Multiply two numbers that have one number between them, and subtract the square of the one between. This gives 1/2, −1/4, 1/16, 0, −1/64, … The list 1, 0, 1, 0, 1, … gives 1, −1, 1, … **Can the size of such a result ever be larger than 1?** Lists of this kind come from a well-studied family of functions, the class U. In 2023 Milutin Obradović and Nikola Tuneski proved for this family (if the second number is 0) that the size of the third and of the fourth result is at most 1. They conjectured the same for all later ones. **The conjecture is true.** The idea: the numbers of such a list are averages of powers of points on a circle, and for such averages the bound is easy to see.

If the second number is not 0, this idea fails, and the question is harder. For the first two results the bound 1 was known. Here we prove it for the third result. The best bound that we found in the literature is 1.4846575…. For the later results the question is open.

> **Status (23 December 2026):** **Part 1** (a₂ = 0, every n): Theorems 1 and 2 are proved in [Lean 4](lean/README.md), Theorem 3 by hand only. Another AI session refereed this part. The proof uses standard tools and may be known to experts. **Part 2** (every a₂, n = 3): Theorem 4 is proved by hand, with two small tables of numbers, and is **not in Lean**. Another AI session refereed the present form of the proof. **For both parts:** no human expert has checked them. We found no earlier proof in a small search; some later papers were not read. More: [checking](#checking), [prior work](#prior-work).

## The statement

All functions f(z) = z + a₂z² + a₃z³ + … are analytic in the disk D: |z| < 1, and a₁ = 1. The class **U** consists of those f with |(z/f(z))² f′(z) − 1| < 1 for all z in D (at z = 0 take the limit, which is 1). Put H₂(n) = a_n a_{n+2} − a_{n+1}².

**Theorem 1.** If Re f(z)/z > 1/2 in D, then |H₂(n)| ≤ 1 − |a₂|² for all n ≥ 1.

**Theorem 2 (Conjecture 1 of [Obradović and Tuneski](https://doi.org/10.12697/ACUTM.2023.27.05)).** Let f ∈ U and a₂ = 0. Then |H₂(n)| ≤ 1 for all n ≥ 1. If equality holds for one n, then f(z) = z/(1 − cz²) with |c| = 1. For these functions it holds for every n.

[Theorem 3](#hankel-determinants-of-every-order) extends Theorem 1 to larger determinants.

**Theorem 4 (Part 2, not in Lean).** Let f ∈ U, with any a₂. Then |H₂(3)| = |a₃a₅ − a₄²| ≤ 1. Equality holds exactly for f = z/((1 − xz)(1 − yz)) with |x| = |y| = 1. More is said [below](#part-2-the-whole-class-u-for-n-up-to-3).

# Part 1: a₂ = 0, every n

## The proof

**Step 1: |h(z)| ≤ |z|² (a known kind of representation).** Let f ∈ U and a₂ = 0. If f had a zero in D other than 0, then (z/f)²f′ would have a pole there, but it is bounded. So z/f is analytic in D. Write z/f = 1 − h. As a₂ = 0, h begins with z² or later. From (z/f)′ = 1/f − zf′/f² we get (z/f)²f′ = z/f − z(z/f)′, so

(z/f)²f′ − 1 = zh′ − h.

The right side begins with z² or later, and its modulus is less than 1. By the Schwarz lemma it is z²s(z) with s analytic and |s| ≤ 1. So (h/z)′ = (zh′ − h)/z² = s. As h/z is 0 at 0,

h(z) = z ∫₀^z s(u) du = z² ∫₀¹ s(tz) dt. (1)

So |h(z)| ≤ |z|² < 1.

**Step 2: Re f(z)/z > 1/2.** We have f(z)/z = 1/(1 − h) with |h| < 1. So 2f(z)/z − 1 = (1 + h)/(1 − h) has a positive real part.

**Step 3: averages on the circle.** Now let f be as in Theorem 1. The function 2f(z)/z − 1 has a positive real part and the value 1 at 0. By the theorem of Herglotz there is a probability measure μ on the circle |x| = 1 with 2f(z)/z − 1 = ∫ (1 + xz)/(1 − xz) dμ(x). So f(z)/z = ∫ 1/(1 − xz) dμ(x), and for all k ≥ 0

a_{k+1} = ∫ x^k dμ(x).

**Step 4: the bound.** Write the products as double integrals, and take the mean over exchanging x and y:

a_n a_{n+2} − a_{n+1}² = ½ ∬ (xy)^{n−1} (x − y)² dμ(x) dμ(y). (2)

As |xy| = 1, the modulus is at most ½ ∬ |x − y|² dμ dμ = 1 − |∫ x dμ|² = 1 − |a₂|². This proves Theorem 1. With Steps 1 and 2 it gives the bound of Theorem 2.

**Step 5: equality.** For f = z/(1 − cz²) with |c| = 1 we have s = c, so f ∈ U. The coefficients are 1, 0, c, 0, c², …, and H₂(n) = (−1)^{n+1}cⁿ has modulus 1.

Now let f ∈ U, a₂ = 0, and |H₂(n)| = 1 for one n. For points on the circle (x − y)² = −|x − y|²xy. So the integrand in (2) is −|x − y|²(xy)ⁿ, while ½ ∬ |x − y|² dμ dμ = 1. Equality forces (xy)ⁿ to be a constant λ for almost all pairs with x ≠ y, and by continuity for all x ≠ y in the support of μ. Fix one point y of the support. All other points x solve xⁿ = λ/yⁿ. So the support is finite, and μ has a positive mass m at some point x₀.

Let z = r/x₀ with r → 1. In f(z)/z = ∫ 1/(1 − xz) dμ(x) the point x₀ gives m/(1 − r), and the other points give something bounded. So |f(z)/z| → ∞ and h(z) → 1. By (1), |∫₀¹ s(tr/x₀) dt| → 1. For every t < 1, s(tr/x₀) → s(t/x₀), and |s| ≤ 1. By dominated convergence |∫₀¹ s(t/x₀) dt| = 1, and therefore |s(t/x₀)| = 1 for 0 ≤ t < 1. By the maximum principle s is a constant c with |c| = 1. By (1), h = cz², so f = z/(1 − cz²). ∎

**The example at the top** is s = (1 + z)/2. Then h = z²/2 + z³/4 and f = z/(1 − z²/2 − z³/4).

## Hankel determinants of every order

The Hankel determinant H_q(n) is the determinant of the q × q matrix with the entries a_{n+i+j}, where 0 ≤ i, j < q. Let T_q be the determinant of the q × q matrix with the entries t_{j−i}, where t_k = a_{k+1} and t_{−k} is the complex conjugate of a_{k+1}, for k ≥ 0. So T₂ = 1 − |a₂|².

**Theorem 3 (by hand, not in Lean).** If Re f(z)/z > 1/2 in D, then |H_q(n)| ≤ T_q ≤ 1 for all q, n ≥ 1.

*Proof.* Take μ from Step 3. Then t_k = ∫ x^k dμ for all integers k. Let Δ be the product of all x_j − x_i with i < j. By Andréief's identity

H_q(n) = (1/q!) ∫ (x₁⋯x_q)^{n−1} Δ² dμ(x₁)⋯dμ(x_q), T_q = (1/q!) ∫ |Δ|² dμ(x₁)⋯dμ(x_q). (3)

So |H_q(n)| ≤ T_q. The matrix of T_q is positive semidefinite, because Σ t_{j−i} c̄_i c_j = ∫ |Σ c_j x^j|² dμ, and its diagonal entries are 1. By Hadamard's inequality T_q ≤ 1. ∎

## Remarks (by hand, not in Lean)

1. **Why a₂ = 0 matters.** Without this condition h = a₂z + z∫₀^z s(u) du, and Step 2 breaks down. The function f = z/(1 − z)² is in U, with a₂ = 2 and a_n = n. But f(z)/z = 100/361 < 1/2 at z = −9/10, and 1 − |a₂|² = −3 is no bound at all. The case of equality changes too. For |b| = 1 the function z/((1 − z)(1 − bz)) is in U and H₂(n) = −bⁿ, so there are many more functions with modulus 1.
2. **Without the condition on a₂.** These examples do not break the bound 1 itself. For n = 3 and every f ∈ U the source proves |H₂(3)| ≤ 1.4846575…. The sharp bound is 1, see [Part 2](#part-2-the-whole-class-u-for-n-up-to-3). For n ≥ 4 and a₂ ≠ 0 we have no proof and no counterexample. A small numerical search with a₂ ≠ 0 found no value above 1.
3. **Class U is needed for the case of equality.** The function z/(1 − z³) has a₂ = 0, Re f(z)/z > 1/2 and H₂(3) = −1, but it is not in U.
4. **Order q.** The bound |H_q(n)| ≤ 1 of Theorem 3 cannot be improved: for z/(1 − z^q) the matrix has exactly one 1 in every row and column. For the class U it is not always the best one: M. Obradović and N. Tuneski have the sharp bound |H₃(1)| ≤ 1/4 for U (*Some properties of the class U*, quoted in arXiv 2311.06277, Remark 3). If f ∈ U and a₂ = 0, Theorem 3 gives |H₃(n)| ≤ T₃ = 1 − |a₃|². We did not study the best constants for U and q ≥ 3.

# Part 2: the whole class U, for n up to 3

Now f is any function in U, and a₂ is free. Put c₀ = 1, c_n = −H₂(n) for n ≥ 1, and let c_{−n} be the complex conjugate of c_n.

**Theorem 4 (by hand, not in Lean).** Let f ∈ U.

- The 4 × 4 matrix with the entries c_{i−j}, 0 ≤ i, j ≤ 3, is positive semidefinite. So |H₂(1)|, |H₂(2)| and |H₂(3)| are at most 1.
- If f(z) = z/((1 − xz)(1 − yz)) with |x| = |y| = 1, then all three have modulus 1. So the bounds are sharp. For all other f ∈ U the matrix is positive definite, and all three have modulus less than 1.

The case n = 3 is the main point: |a₃a₅ − a₄²| ≤ 1. The source has 1.4846575… here. The bounds for n = 1 and n = 2 were known.

**Corollary.** Let T₃,₃(f) be the determinant of the symmetric matrix with the rows (a₃, a₄, a₅), (a₄, a₃, a₄), (a₅, a₄, a₃). For every f ∈ U we have |T₃,₃(f)| ≤ 208. The function z/(1 − iz)² attains it. M. Obradović and N. Tuneski have 211.8771… ([arXiv 2509.09385](https://arxiv.org/abs/2509.09385), Theorem 1(v)), and they note that this function gives 208. Their proof with 1 in place of 1.4846575… gives 8 · (25 + 1) = 208.

**The full proof is in [whole-class-n3.md](whole-class-n3.md).** Its plan:

1. Let b = a₂² − a₃ and r = |b|; then r ≤ 1. The bounds follow from one inequality: |3 + r² − b̄a₂²| + 3|a₂|² ≤ 12, with some room if r < 1.
2. It is enough to prove this inequality if z/f has a zero on the circle. This gives a formula for a₂, and the inequality becomes one for a single complex number n: |3 + r² − 4rn| ≤ 6(1 − |n|²), again with some room.
3. For r ≤ 0.95 the lemma of Schwarz and Pick is enough. For r ≥ 0.95 the number (1 − n)/(1 − r) is a mean over an explicit curve, and it is enough to look at the points of this curve. Both cases end with an inequality for monotone functions of one real variable. Each is checked with a table of about ten rows.

**What stays open.** For n ≥ 4 and a₂ ≠ 0 we have no proof of |H₂(n)| ≤ 1 and no counterexample. It would follow if the matrix with the entries c_{i−j} were positive semidefinite for every size. But this is not true: there is a function in U for which the matrix of size 43 is not positive semidefinite (see the [second part](whole-class-n3.md)). For this function we computed |H₂(n)| < 0.95 for 1 ≤ n ≤ 42. So the bound 1 is not broken, but another idea is needed.

# Prior work, checking, use of AI

## Prior work

- **The source:** M. Obradović, N. Tuneski, *Two types of the second Hankel determinant for the class U and the general class S*, Acta Comment. Univ. Tartu. Math. 27 (2023), 59–67, [doi 10.12697/ACUTM.2023.27.05](https://doi.org/10.12697/ACUTM.2023.27.05), [arXiv 2212.06771](https://arxiv.org/abs/2212.06771). It has the conjecture, the function that shows sharpness, and the proofs for n = 3 and n = 4 with a₂ = 0. Its Theorem 1(b) is |H₂(3)| ≤ 1.4846575… for every f ∈ U. The representation in Step 1 is its formula (2), quoted there from *Some properties of the class U* (2019, arXiv 1812.08503) by the same authors. On page 63 of the journal version:

  > **Conjecture 1.** Let f ∈ U and a₂ = 0. Then |H₂(n)(f)| = |a_n a_{n+2} − a²_{n+1}| ≤ 1 for any integer n ≥ 3. The estimate is a sharp due to the function f(z) = z/(1 − z²) = Σ_{n=1}^∞ z^{2n−1}.

- **Known bounds for Part 2:** |H₂(2)| ≤ 1 for every f ∈ U is in *Some properties of the class U*, Theorem 1. |H₂(1)| = |a₃ − a₂²| ≤ 1 is part of formula (3) of the source.
- **Google DeepMind's formal version** (repository google-deepmind/formal-papers-2022, version 1 of the paper): according to its description it lists the conjecture as open and verifies n = 3 and n = 4.
- **Standard tools:** the Schwarz lemma, the theorem of Herglotz, Andréief's identity, Hadamard's inequality. We would not be surprised if Theorems 1 and 3 were known in some form.

We found no earlier proof on 23 December 2026.

**For Part 1** we looked at zbMATH: the 27 papers from 2023 to 2026 that have both authors (the source is one of them), and six papers that it lists as citing the source, all by title and by summary where zbMATH shows one. We also looked at DataCite (two queries, not all results), a web search (five queries) and some public lists of results by other AI-assisted projects. In *Improvements of certain results of the class S of univalent functions* (2025) we only searched the text for the word "conjecture"; it does not mention this one.

Four papers by the authors on arXiv were searched for the conjecture, and none of them settles it: 1812.08503, 2311.06277, *Symmetric Toeplitz determinants of some classes of univalent functions* (2509.09385) and the survey 2510.24157; the last two cite the source and quote only the cases proved there. arXiv has one version of the source, with the same wording of the conjecture.

**For Part 2** the search was smaller: seven web searches, one query at DataCite and two at zbMATH (there only titles and summaries), the public lists of other AI-assisted projects by the names of the authors, and the texts of 1812.08503, 2212.06771, 2509.09385 and 2510.24157. We did not find the bound 1 for n = 3 with a₂ free. The paper 2509.09385 (September 2025) still uses 1.4846575…. For the constant 208 of the corollary we made only one web search, and we made no further search for papers that cite the source.

**Not read, and it could matter:** E. Trybucka, *Second Hankel determinant and coefficient problems in a set of analytic functions* (Anal. Math. Phys. 16, 2026), which cites the source. It could matter for both parts.

## Checking

Lean proves Theorems 1 and 2. It does not prove Theorem 3, Theorem 4, the corollary or the remarks. Lean checks the proofs, not that the statement is the one meant by the authors.

**Part 1.** One AI session found the proof, a second one read it, a third one wrote the Lean proof. A fourth one refereed Part 1: it checked every step by hand, compiled the Lean file and ran its own tests.

**Part 2.** One AI session found a proof of the bound, and a second one checked every step of it with its own programs. The second one also found the cases of equality and the corollary. A third one proved everything again, simplified the numerical part to the two tables, and wrote the text. A fourth one refereed this last form: it checked every step by hand, computed both tables again with its own program, and tested the statements on random functions; [details](whole-class-n3.md#checking).

There has been no peer review of either part.

```sh
sh check.sh        # both parts, less than a minute, needs Python 3.9
```

[check.py](check.py) belongs to Part 1. It tests the bounds, the formulas (2) and (3), the cases of equality and all examples, on random members of U and random measures. It uses exact fractions, and floating point numbers for larger n and for the search of Remark 2 ([check.out](check.out)). These are tests, not a proof. The Lean proof has its own check, see [lean/README.md](lean/README.md).

[check_43.py](check_43.py) proves in integer arithmetic that the matrix of size 43 in the example of 24 December is not positive semidefinite ([check_43.out](check_43.out)). This example was added after the referee's report.

[check_n3.py](check_n3.py) belongs to Part 2. It checks both tables with exact error bounds, and the formulas with exact fractions. It also tests the statements for 40,000 random functions in floating point, and it makes sure that eight planted errors are caught ([check_n3.out](check_n3.out)).

## Use of AI

The proofs of both parts, the Lean file, the programs, the search for prior work and the text of this page were made by Claude models (Anthropic). The work was directed by Finnegan Norris. Please cite Obradović and Tuneski for the conjecture and for the determinants of Part 2.
