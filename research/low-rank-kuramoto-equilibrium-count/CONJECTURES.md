# Patterns: proved, refuted, open

## Proved

| Pattern | Evidence |
|---|---|
| The rank-one count is $`2^n-2`$ for $`n\ge2`$. | [Coss et al., Corollary 4.4](https://arxiv.org/pdf/1705.06568v2#page=19) and [proof.md](proof.md), §6. |
| The count equals the central binomial bound through $`n=2r+1`$. Going from rank $`r`$ to $`r+1`$ strictly raises it for $`n\ge2r+2`$. Both were observed by Coss et al. in their table. | Equation (6) of [proof.md](proof.md), a sum of nonnegative integers with exact support. |
| The first loss is $`\binom{2r+2}{r+1}`$ with local multiplicity one. | [intersection.md](intersection.md), §2. |
| For any full split of sizes $`p,q`$, the limiting count and the excess loss are complementary parts of the Vandermonde sum, cut at $`j=r`$. | [proof.md](proof.md), §§2–4 and [intersection.md](intersection.md), §§3–4. Exact coefficient tests through $`n=40`$. |
| The next two losses are the formulas in [README.md](README.md#consequences). | [proof.md](proof.md), §6, and evaluations through $`r=100`$. |
| For fixed positive rank the count is $`2^n`$ times a polynomial of degree $`2r-2`$ plus a polynomial of degree at most $`r-1`$. | Bivariate coefficient extraction in [proof.md](proof.md), §6. |

## Refuted

* Formula (1) differs from two of the 45 computed entries in Table 2, by 4 at $`(8,2)`$ and by 2 at $`(9,3)`$. The [lower bounds](CERTIFICATES.md) show that the larger values are needed.
* One lost solution per boundary component does not extend past the first drop. At the next size the loss per component is $`r+1`$ for $`r\ge1`$, by (8) in [intersection.md](intersection.md).

## Open

The formula itself needs no conjecture. These questions are not settled here:

* How many of the complex equilibria can be real, for rank two and higher? Our count is only an upper bound for generic data.
* For which special low-rank data is the count smaller, and by how much? The proofs use some explicit conditions on the data, but do not describe all exceptions.
* What is the count when the rank is low and some pairs of oscillators are not coupled at all?

We have no conjecture to offer on these.
