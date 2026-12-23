# The trace ratio method: the optimal numerator does not decrease

**In short.** Choose k projects from a list so that (total gain)/(total cost) is as large as possible. With one project more this best ratio never goes up. **Can the total gain go down?** With gain/cost P = 5/3, Q = 6/5, R = 6/5, S = 2/2 the best choices are P (5/3), PS (7/5), PQR (17/13), PQRS (19/15). Project S comes in and goes out again, so the answer is not obvious. But the total gain never goes down, if the best choice for k is the only one.

This is the simplest case of a conjecture on matrices from statistics, stated by Giulia Ferrandi, Igor V. Kravchenko, Michiel E. Hochstenbach and M. Rosário Oliveira in 2022. **It is true if the best k-dimensional space is unique. Otherwise it holds for a suitable choice of the best spaces, but a bad choice can fail.** The proof is half a page of linear algebra.

> **Status (23 December 2026):** both theorems are proved in [Lean 4](lean/README.md). No human expert has checked this page. We found no earlier proof in a small search, but experts may well know the argument. More: [checking](#checking), [prior work](#prior-work).

## The statement

Let B and W be real symmetric n × n matrices, B positive semidefinite (in statistics: the spread between groups of points) and W positive definite (the spread inside the groups). For 1 ≤ k ≤ n let V_k be an n × k matrix with orthonormal columns (VᵀV = I) for which tr(VᵀBV)/tr(VᵀWV) is largest. It exists, because the set of these V is compact and the denominator is positive. Put

b_k = tr(V_kᵀBV_k), c_k = tr(V_kᵀWV_k), ρ_k = b_k/c_k.

Both traces depend only on the *space* of V, the span of its columns: tr(QᵀVᵀBVQ) = tr(VᵀBV) for every orthogonal Q.

**Conjecture 8 of the paper (arXiv [2211.08120](https://arxiv.org/abs/2211.08120), Section 2.4).** For such B and W, b_k is a non-decreasing function of k. In the words of the authors, "a proof or counterexample is currently lacking".

**Theorem 1 (strong form).** Let 1 ≤ k < n, and let V_k and V_{k+1} be any maximisers for k and k + 1. If ρ_{k+1} = ρ_k, assume that the best space for k is unique. Then b_k ≤ b_{k+1} and c_k < c_{k+1}. If B is positive definite, then b_k < b_{k+1}.

## The proof

Write V = V_k, b = b_k, c = c_k, and s = ρ_k, r = ρ_{k+1}. So b = sc and b_{k+1} = r c_{k+1}. All denominators are positive, because W is positive definite. And r ≥ 0, because B is positive semidefinite.

**Step 1: r ≤ s.** Let v_1, …, v_{k+1} be the columns of V_{k+1}, and m_j = v_jᵀ(B − rW)v_j. The sum of all m_j is b_{k+1} − r c_{k+1} = 0. So some m_j ≤ 0. Leave out this column. For the other k columns the sum is ≥ 0, so their ratio is at least r. The best ratio for k is s, so r ≤ s.

**Step 2: a good basis.** The space of V_{k+1} has dimension k + 1. To be orthogonal to the k columns of V means k linear conditions. So this space contains a unit vector w that is orthogonal to V. Let U be an orthonormal basis of the rest, that is of all vectors in the space of V_{k+1} that are orthogonal to w. Put β = tr(UᵀBU) and γ = tr(UᵀWU). Then

b_{k+1} = β + wᵀBw, c_{k+1} = γ + wᵀWw.

**Step 3: two comparisons.** The matrix (V, w) has k + 1 orthonormal columns, so its ratio is at most r:

b + wᵀBw ≤ r(c + wᵀWw), while β + wᵀBw = r(γ + wᵀWw).

Subtract. The terms with w cancel:

β − b ≥ r(γ − c). (1)

The matrix U has k orthonormal columns, so its ratio is at most s. So β ≤ sγ, while b = sc. Subtract:

β − b ≤ s(γ − c). (2)

From (1) and (2) we get (s − r)(γ − c) ≥ 0.

**Step 4: the case r < s.** Then γ ≥ c. As r ≥ 0, (1) gives β ≥ b.

**Step 5: the case r = s.** Then (1) and (2) together say β − b = s(γ − c), so β = sγ. So U is a maximiser for k as well. If the best space for k is unique, U and V span the same space, so β = b and γ = c. (Remark 1 below shows that this case cannot occur then.)

**The end.** In both cases β ≥ b and γ ≥ c. So b_{k+1} = β + wᵀBw ≥ β ≥ b, and c_{k+1} = γ + wᵀWw > γ ≥ c. If B is positive definite, wᵀBw > 0 and the first inequality is strict. This proves Theorem 1.

## Without uniqueness

The conjecture speaks of "the quantity determined by the trace ratio method". The paper says when the best space is unique (if there is a gap after the k-th eigenvalue of B − ρ_k W), but the conjecture does not mention this condition. According to its description, the formal version of Google DeepMind assumes that the best spaces for k and for k + 1 are unique. Theorem 1 does not need it for k + 1. But for arbitrary maximisers it cannot simply be dropped.

**Example** (from the same description). Let W = diag(10, 1, 1) and B = 2W = diag(20, 2, 2). Then every V has the ratio 2, so every V is a maximiser. Let e₁, e₂, e₃ be the unit vectors. V_1 = e₁ gives 20/10, and V_2 = (e₂, e₃) gives 4/2. So b_2 = 4 < 20 = b_1 for this bad choice. A good choice above e₁ is (e₁, e₂), with 22/11. A good choice below (e₂, e₃) is e₂, with 2/1.

**Theorem 2 (no uniqueness at all).** Let 1 ≤ k < n.
- *Chain down:* for every maximiser V_{k+1} there is a maximiser V_k with b_k ≤ b_{k+1} and c_k < c_{k+1}.
- *Chain up:* for every maximiser V_k there is a maximiser V_{k+1} with b_k ≤ b_{k+1} and c_k < c_{k+1}.

So one can always choose V_1, V_2, …, V_n in such a way that no numerator is smaller than the one before.

*Proof.* If r < s, Step 4 did not use uniqueness, so any maximisers will do. Let r = s. *Down:* take V_k = U, which is a maximiser by Step 5. Then b_k = β ≤ b_{k+1} and c_k = γ < c_{k+1}. *Up:* start from the given V, take any maximiser for k + 1, and find w as in Step 2. By Step 5, β = sγ. Also β + wᵀBw = s(γ + wᵀWw), so wᵀBw = s wᵀWw. So (V, w) has the ratio s = r. It is a maximiser for k + 1, its numerator is b + wᵀBw ≥ b, and its denominator is c + wᵀWw > c. ∎

## Three remarks (by hand, not in Lean)

1. **What the condition means.** If ρ_{k+1} = ρ_k, the best space for k is never unique. So in Theorem 1 we could simply assume ρ_{k+1} < ρ_k. Proof: let r = s. In Step 1 the k columns that remain after leaving out v_j have the sum −m_j. This is ≤ 0, because no ratio for k is above s = r. So every m_j ≥ 0, and as their sum is 0, every m_j = 0. This holds for every orthonormal basis of the space of V_{k+1}. So every k-dimensional subspace of it is a best space for k, and there are infinitely many of them.
2. **The sign of B.** The inequality for the denominators holds for every symmetric B, because r ≥ 0 and wᵀBw ≥ 0 are used only for the numerators. For the numerators some condition is needed: B = diag(3, −1) and W = I give b_1 = 3 and b_2 = 2. Equality is possible: B = diag(1, 0) and W = I give b_1 = b_2 = 1.
3. **W only positive semidefinite.** Let k be larger than the dimension of the kernel of W. Then all denominators for k and k + 1 are positive (k orthonormal columns do not fit into the kernel), so maximisers exist, and Steps 1 to 5 and Remark 1 hold as they stand. If B is positive semidefinite, Theorem 1 stays true word for word. Only wᵀWw > 0 needs a new reason: if wᵀWw = 0, the first inequality of Step 3 says sc ≤ sc + wᵀBw ≤ rc, so r = s, and Remark 1 excludes this. Theorem 2 stays true if the chain up asks only for c_k ≤ c_{k+1}. (Chain down for r = s: take a unit vector w in the space of V_{k+1} with wᵀWw > 0. By Remark 1 the vectors of this space orthogonal to w form a best space for k.) Equality in the chain up occurs for B = W = diag(1, 1, 0) and k = 2. The conjecture itself assumes W positive definite. But the authors mention the weaker condition on W for the existence of a maximum (Proposition 4: rank W ≥ n − k + 1, which is the condition used here).

**The example at the top** is the case B = diag(5, 6, 6, 2), W = diag(3, 5, 5, 2). For diagonal matrices unit vectors are enough. For any V let p_i be the squared length of the i-th row. Then 0 ≤ p_i ≤ 1, their sum is k, and tr(Vᵀ(B − ρ_kW)V) = Σ p_i(B_ii − ρ_kW_ii). This is largest if p_i = 1 for the k largest brackets and p_i = 0 for the others. If only one choice of k unit vectors is best, the best space is unique too.

## Prior work

- **The authors (2022):** the conjecture; that ρ_k does not increase, which is Step 1 (Proposition 7); and that the denominators do not decrease if the conjecture is true (Corollary 9), which Theorem 1 contains.
- **Google DeepMind's formal version** (repository google-deepmind/formal-papers-2022, version 2 of the paper) lists Conjecture 8 as open, with the uniqueness condition and the 3 × 3 example.

We found no earlier proof on 23 December 2026 in DataCite ("trace ratio": 196 records, only the first 25 were looked at), zbMATH (one query), a web search (two queries), arXiv (one query, "trace ratio" in the abstract: 13 papers, titles) and some public lists of results by other AI-assisted projects.

Three later papers on arXiv were searched for this question and do not mention it: Ferrandi, Hochstenbach, Oliveira, *A subspace method for large-scale trace ratio problems* (2402.02920), which cites Proposition 7 but not the conjecture, and 2411.09187 and 2502.11074, both on the trace ratio problem. Seen by title or summary only: Ngo, Bellalij, Saad (2012); Zhang, Yang, Liao, *A note on the trace quotient problem* (2014, Zbl 1334.90173); Jia, Lai (2021).

**Not read, and it could matter:** a version printed in a journal, if it differs from version 2 on arXiv (July 2023), which we read; a thesis by Ferrandi, if there is one; Wang and others (2007), which is said to discuss the decrease of ρ_k.

## Checking

Lean proves Theorems 1 and 2, and that arbitrary maximisers can be in the wrong order. It does not prove the remarks and the opening example. Lean checks the proofs, not that the statement is the one meant by the authors.

A first proof was found by one AI session. A second one refereed it and gave a shorter proof with more content. A third one wrote the Lean proof and removed the eigenvalues from the argument. A fourth one refereed this page: it checked every step and the three remarks by hand and with its own programs, compared the statements with the Lean file, and sharpened Remark 3. There has been no peer review.

```sh
sh check.sh        # a few seconds, needs Python 3.9
```

Set `PYTHON` to choose an interpreter. [check.py](check.py) tests every step of the proof on random matrices (50 digits; fractions for r = s), all choices of unit vectors for small diagonal matrices, also for the remarks, and the examples ([check.out](check.out)). These are tests, not a proof. The Lean proof has its own check, see [lean/README.md](lean/README.md).

## Use of AI

The proofs, the Lean file, the program, the refereeing, the search for prior work and the text of this page were made by Claude models (Anthropic). The work was directed by Finnegan Norris. Please cite Ferrandi, Kravchenko, Hochstenbach and Oliveira for the conjecture.
