# Adding a nilpotent block keeps a matrix apportionable

**In plain English.** A square matrix is called apportionable if, after a change of basis, all its entries have the same absolute value. Baker, Curtis, Miller and Pungello asked whether a matrix with this property keeps it when one adds a nilpotent Jordan block of any size as a separate diagonal block. We prove that the answer is yes, for every such matrix and every block size. It follows that any nilpotent matrix may be added, not only a single block. If the original matrix is not zero, every common absolute value that worked before still works.

> **Checking status (22 December 2026):** hand proof, **not in Lean**. Written and self-checked by one AI agent (OpenAI's GPT-6.3 Astra), then checked by an AI referee from a different model family (Anthropic's Claude), which read the proof first and wrote its own programs. The referee found it sound, with no missing case, and asked only for clearer wording, which is done here. **No human expert has reviewed it.**

> **Prior-work audit (22 December 2026): not found elsewhere,** neither the general statement for any nilpotent summand nor that every common modulus is kept. Several special cases are known and credited below.

## Exact statement

Source: D. R. Baker, B. A. Curtis, J. Miller and H. Pungello, [*Matrix Apportionment: General Cases and Apportionment Constants*](https://doi.org/10.13001/ela.2026.10373), Electronic Journal of Linear Algebra 42 (2026), 708–729 ([arXiv:2508.21297](https://arxiv.org/abs/2508.21297)). Question 3.3, p. 714 (p. 7 of the preprint):

> Is A ⊕ J_m(0) apportionable for every m ≥ 1 and every apportionable matrix A?

A complex square matrix is *uniform* if all its entries have one common modulus. A is *apportionable* if MAM⁻¹ is uniform for some invertible complex M. K(A) is the set of common moduli that occur. J_m(0) is the nilpotent Jordan block of size m.

**Theorem.** Let A be an apportionable complex matrix of order at least 1 and let N be any complex nilpotent matrix. Then A ⊕ N is apportionable. If A ≠ 0, then K(A) ⊆ K(A ⊕ N).

The condition A ≠ 0 is needed in the second sentence, because the only constant of a zero matrix is 0. If A = 0 and N ≠ 0, every positive modulus works.

**More from the same construction.**

- The entries of the new matrix can be taken to be entries of the old uniform matrix times sixth roots of unity.
- The sum of two arbitrary apportionable matrices need not be apportionable: [1] ⊕ [1] is the identity matrix, which no change of basis alters. Two different positive scalars also fail. This was already implicit in the source paper's classification for order two.
- If "adding" means the ordinary sum A + N in the same dimension, the statement is false. [PROOF.md](PROOF.md), §6, has a 2 × 2 example.

## What was already known

- **Baker, Curtis, Miller and Pungello** proved several cases.
  - Adding zero blocks, with the same constant (Lemma 2.2), and the completion of a split pair of matrices VU = I (Lemma 2.3), which is the linear algebra behind our duplication of coordinates.
  - Every nilpotent matrix is apportionable (Theorem 3.2).
  - Matrices of low rank compared with their size (Theorems 4.2 and 4.4). This covers some sums A ⊕ N, but not a long single block.
  - They report a positive answer for matrices of order up to three and point to Example 5.13, the sum of a scalar λ and J₂(0). The modulus there is |λ|/√3, and the scalar's own modulus is |λ|. So that example does not show that the modulus can be kept.
- **Clark, Curtis, Gnang and Hogben**, [*Apportionable matrices and gracefully labelled graphs*](https://doi.org/10.1016/j.laa.2024.06.001) ([arXiv:2308.11808](https://arxiv.org/abs/2308.11808)), studied such matrices earlier. Their Proposition 7.2 adds a large zero block to a uniform matrix, and Question 7.3 asks about one extra zero in the spectrum. Neither prescribes a nilpotent chain.

**New as far as we found:** the positive answer for every apportionable A and every nilpotent N, with all constants kept for A ≠ 0. We count this as one result: the case of a single block gives the general case by repetition. The control of the entries by sixth roots of unity comes from the same construction.

## Why it is true

Start with a uniform matrix similar to A and replace some coordinates by several copies, using phases that add up to 1. The matrix stays uniform, still acts like A on one subspace, and is zero on a complement. A small correction then turns the complement into a single chain of the required length. In each corrected row the changes telescope, so that every entry keeps its modulus. The two subspaces stay invariant, so the new chain cannot join an old zero block.

## Check it yourself

```sh
sh check.sh      # about five minutes on one core
```

It needs Python 3.8 or later and no packages. All arithmetic is exact. No step of the proof uses these programs.

| Program | What it does |
|---|---|
| [verify.py](verify.py) | Builds the matrices and computes their Jordan structure from the entries alone: 1,069 comparisons, output order up to 31, singular and invertible inputs, repeated eigenvalues ([verify.out](verify.out)) |
| [brute.py](brute.py) | Searches all matrices of orders 2 and 3 with sixth-root entries, up to a normalization, and finds each predicted type ([brute.out](brute.out)) |
| [audit/ref_check.py](audit/ref_check.py) (written by the referee) | Its own implementation. Two seeds, 180 random single-block tests per seed plus special cases, and three deliberately broken constructions that must be rejected ([seed 1](audit/ref_check-1.out), [seed 2](audit/ref_check-2.out)) |
| [audit/ref_extra.py](audit/ref_extra.py) (written by the referee) | The sixth-root claim in 96 cases and the explicit basis in 84 cases ([audit/ref_extra.out](audit/ref_extra.out)) |

Every program was rerun from this folder on 22 December 2026.

**Referee fixes applied.** §2 now says that the condition t ≠ ±1 is needed only to keep the chain links nonzero. §4 states that the complement has dimension m, and that the two corrections sit in blocks (1,1) and (1,2).

## Prior-work search, 22 December 2026

Two audits covered DataCite, Zenodo, zbMATH Open, arXiv, Semantic Scholar, MathDB, Left to Solve, Hexagon, OEIS, public code repositories, the authors' publication lists and the open web, and read the relevant parts of the papers above. We found no general answer.

**Gaps.** OpenAlex refused the queries for lists of citing papers. It shows a count of zero for the source paper, and so does Semantic Scholar. The journal's own PDF could not be downloaded directly. The wording was compared with an extracted copy of the journal text and with the arXiv preprint. We make no claim of priority beyond "not found".

## What is open or not covered

- How to decide whether a given matrix is apportionable. The theorem assumes that a uniform form of A exists.
- Which pairs of apportionable matrices have an apportionable direct sum.
- A Lean proof.

## Use of AI

The proof and the two main programs were written by an AI system (OpenAI's GPT-6.3 Astra). The programs in `audit/` and this page were written by another (Anthropic's Claude), which also applied the referee's fixes. The work was directed by Finnegan Norris, who takes responsibility for the content. Please cite Baker, Curtis, Miller and Pungello for the question and the special cases.
