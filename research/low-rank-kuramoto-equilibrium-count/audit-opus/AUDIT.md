SOUND WITH FIXES

> *This report was written on an earlier draft. Its required corrections have been applied since. Some files it names were working files and are not published here; `RESULT.md` is now `README.md`.*
>
> *Notes in square brackets were added for publication. `PRIOR.md` is now `PRIOR_WORK.md`, and `audit.py` is now `all_chambers.py`. The programs `check_equations.py`, `mutation_test.py` and `verify.sh` were added after this report. A later literature check found that the count for one ordered bipartition, which the report calls new, follows from published work in statistics. See [PRIOR_WORK.md](../PRIOR_WORK.md).*

# Referee report: generic complex equilibria of low-rank Kuramoto networks

22 December 2026. The theorem, both proofs, the deficits, the asymptotics and the two table corrections all hold up. I found no mathematical error. The required fixes concern missing credit, [wording meant only for our working files], and a few sentences that say more than was shown.

## 1. What was checked by hand

**Model.** Section 4.2 of Coss, Hauenstein, Hong and Molzahn counts solutions "for the corresponding polynomial system associated with (5) when the coupling matrix κ is a symmetric matrix of various ranks", computed with Bertini. System (5) is ω_ν = (1/n) Σ κ_νμ sin(θ_ν − θ_μ), and Corollary 4.4 counts "modulo shift".
- The variables c, s with c² + s² = 1 are coordinates on C* through z = c + i s, so nothing at infinity is counted. b_i = 2 i n ω_i is right.
- The paper never mentions the diagonal. Reading "rank" as the rank of the full matrix, diagonal included, is the only reading compatible with its rank-one model k k^T, whose diagonal is nonzero, and it reproduces the table.
- Complex symmetric matrices of rank at most r are V V^T, so the family is irreducible and "the generic count" makes sense. The off-diagonal image is irreducible too. Rank exactly r is dense open in it. Real data of any signature are Zariski dense.

**proof.md §1.** The Vandermonde V is a valid example with all minors of V V^T up to order r nonzero. Total positivity and Cauchy–Binet are used correctly.

**proof.md §2 (no escape).** Correct, and it is the crux.
- With s → 0 along a sequence, both blocks V_S and V_T must have at least r+1 rows. Then u and v are O(|s|).
- Summing over S gives s·a(S) = o(|s|), which contradicts a(S) ≠ 0. Indices outside both supports are handled.
- Once lim s ≠ 0, a_i ≠ 0 forces a full bipartition.

**proof.md §3.** The normalisation x_h = s = 1 is legitimate and compatible with the exchange of x and y when h ∈ T. That exchange flips every weight in (4) together, so positive weights can be kept.
- The omitted equation follows from the sum.
- No Varchenko-type genericity of the exponents is needed. All weights in (4) are positive, the forms are real and their gradients span, so all complex critical points are real, nondegenerate, and one per bounded chamber.
- The special low-rank structure (repeated, parallel or constant forms) does no harm.
- The Jacobian block elimination is right, and so is the argument that no other zeros occur for small ε.

**proof.md §4.** Formula (5) is the Whitney–Zaslavsky bounded-region formula, and the included proof is complete. The rank criterion b ≤ p−1−m and the algebra leading to D_r(p,q) were rederived.

**proof.md §5.** The good set is constructible and contains (V V^T, λa) for large |λ|, so it is dense and contains a dense open set. This is a correct route from the special scaling to generic data. It does not assume that root counts persist under specialisation. The diagonal-completion paragraph is right.

**proof.md §6.** Vandermonde sums, the increment (6), the three deficits, the generating function and the leading asymptotics are correct.

**intersection.md.** The kernel argument for L, the identification of the boundary scheme, the rank m = n−2r−2 of Q, the perturbation argument and the coefficient identity are all correct.

**Does the second proof stand alone?** Yes, for the count. It does not use the large-frequency limit, the chambers or formula (5). It borrows only the parameter choice of proof.md §1 and the Vandermonde identities of §6. The statement about off-diagonal completions still relies on §5. The two proofs share no step that could hide a common error, except the model equations themselves.

## 2. Independent computation (my code, written from scratch)

**All 45 table cells were recomputed and all agree with C(n,r).** 43 agree with Table 2. (8,2) and (9,3) do not.

| Method | Cells (n,r) with 1 ≤ r ≤ 5 | Outcome |
|---|---|---|
| Groebner basis over F_p, p = 1073741827, random data, dimension of the quotient ring ([`gb_count.py`](gb_count.py), msolve 0.6.5) | n = 2 to 8 with every r = 1 to 5; (9,1), (9,2) | all equal C(n,r). **(8,2) gives 2060 for two random seeds** |
| Homotopy from a generic symmetric matrix, following all binom(2n−2,n−1) paths, then interval certification of the endpoints ([`hc_count.jl`](hc_count.jl), HomotopyContinuation 2.24.1) | (4,1) (4,2) (5,2) (6,2) (7,2) (8,2) (8,3) (9,2) to (9,5) (10,1) to (10,5) | all equal C(n,r), with no failed and no singular paths |

Homotopy results for the two disputed cells, each run with two seeds:

| (n,r) | paths | certified distinct finite | to infinity | failed |
|---|---:|---:|---:|---:|
| (8,2) | 3432 | **2060** | 1372 | 0 |
| (9,3) | 12870 | **11862** | 1008 | 0 |

The Groebner count includes multiplicity and is exact for the chosen prime and data. The homotopy lower bound is rigorous through interval arithmetic for the data used. Its upper bound relies on the path classification. The Groebner run at (9,3) reached the 8 GB memory cap and I stopped it. [Correction: the run was close to its memory cap, but had not reached it, when it was stopped by hand. So (9,3) has no Groebner confirmation.]

**Chambers.** `arrangement.py` computed the bounded-chamber number for all p, q, r from 1 to 5 in two ways: Zaslavsky's formula with exact ranks, and the number of complex critical points over F_p with random weights. All 125 cases equal D_r(p,q).

**Witnesses.** `witness_check.py` checks both files with exact fractions: 1030 and 5931 distinct bounded chambers with oscillator 1 in S, covering all 127 and 255 splits.

**Why the witnesses give a lower bound.** Fix one matrix, Vandermonde times its transpose, and the frequency direction (1−n,1,…,1).
- Each line names a split S, T and a point x whose sign pattern picks out a region cut out by the hyperplanes. The auxiliary y gives a linear identity in which every term has one sign on that region. This bounds every coordinate, so the region is bounded.
- A strictly concave function on that region has one maximum, and it is a nondegenerate solution of the limiting equations. The implicit function theorem continues it to a true simple equilibrium at large finite frequency.
- Different lines give different regions or splits, hence different equilibria at the same data. Exchanging S and T doubles the number.
- Simple solutions survive small changes of the data, so generic data have at least this many. Neither the counting formula nor the no-escape argument is used.

**[The author's] scripts.** `verify.py`, `count.py` and `audit.py` run and print what CERTIFICATES.md says.

**Deficits and asymptotics.** The deficits table was checked for r up to 39. The ratio to the asymptotic formula at n = 1000 is 1, 0.995, 0.986 and 0.973 for r = 1 to 4.

## 3. Is it already known?

I found no prior statement of C(n,r) for general r, or for r = 2. OEIS has no entry for the r = 2 row, the r = 3 row, or the sequence 2060, 5646, 14864. The ingredients are known and must be credited:

- **Baillieul and Byrnes (1982)**: the bound binom(2n−2,n−1), which is the bihomogeneous Bezout number of the same bilinear system used in intersection.md.
- **Coss et al. (2018)**: the case r = 1, and also the *observations* that the counts for ranks r and r+1 agree for n ≤ 2r+1 and differ by binom(2r+2,r+1) at n = 2r+2. RESULT.md now presents these without saying that the paper observed them numerically.
- **T. Chen, "Directed acyclic decomposition of Kuramoto equations" (arXiv:1903.04492)**: the main device of proof.md, replacing the frequencies by c/t with t → 0 and matching solutions to directed facet subnetworks, for generic coefficients. For the complete graph these are the ordered bipartitions. The new part is that the limit still works on the low-rank family and what each split then contributes. **This is the most serious omission.**
- **Chen, Korchevskaia and Lindberg (arXiv:2210.00784)**, Theorem 3.5, for the generic symmetric count; and **Helminck and Ren (arXiv:2206.07838)**, Example 6.12, for a tropical treatment.
- **Zaslavsky (1975)** for bounded regions; **Varchenko (1995)** and **Orlik and Terao (1995)** for critical points of products of powers of linear forms. In statistics, D_r(p,q) is the maximum likelihood degree of the arrangement, see **Huh (arXiv:1207.0553)**.

## 4. Required fixes (exact replacement text)

[The report gives the full replacement texts here. They are shortened to notes.]

**F1. RESULT.md, "Scope and status", first paragraph.** Replace the whole paragraph with:

[Says that the formula and both proofs cover every $`n\ge2`$ and $`r\ge1`$ with no conjectural step, that the cause of the two differences is unknown, and that real equilibria and special data are not addressed. Applied in README.md.]

**F2. RESULT.md, "Scope and status", second paragraph.** Replace with:

[Says that a boundary component can absorb more than one solution beyond $`n=2r+2`$, that the literature search was not exhaustive, and that the proof was written by an AI system and is not peer reviewed or formalized. Applied in README.md.]

[A remark on this sentence is left out. The sentence is correct.]

**F3. RESULT.md, "Consequences".** Credit the bound and the observed patterns.

[Credits the bound to Baillieul and Byrnes, the case $`r=1`$ to Coss et al., and the equality for $`n\le2r+1`$ and the size of the first drop to the observations of Coss et al. Applied in README.md.]

**F4. RESULT.md, new section before "Scope and status":**

[A credit section. It names Coss et al., Baillieul and Byrnes, T. Chen, Chen, Korchevskaia and Lindberg, Varchenko, Orlik and Terao, and Zaslavsky. Applied in README.md, except for its last sentence. That sentence called the contribution of each ordered bipartition new as far as we know. The later literature check found otherwise, and README.md now says so.]

**F5. proof.md.** [Two additions. After the introduction: T. Chen used the large-frequency degeneration earlier for generic coefficients, and §2 proves directly that nothing escapes at low rank. At the start of §4: formula (5) is Zaslavsky's theorem in Whitney's form, and the count of critical points is the real case of Varchenko's theorem. Applied.]

**F6. intersection.md, opening paragraph.** Replace its first two sentences ("This gives another proof … products of projective spaces.") with:

[Says exactly what the second proof takes from proof.md and credits the compactification to the setting of Baillieul and Byrnes. Applied.]

**F7. RESULT.md, Table 2 paragraph,** [with matching changes in proof.md §6 and CONJECTURES.md. The new text says that the entries were computed numerically, that the differences are 4 in 2060 and 2 in 11862, that they affect no theorem or stated pattern of the paper, and that the lower bounds do not use the counting formula. Applied.]

**F8. Journal version.** RESULT.md says the formula was compared with the journal table. The journal site returned HTTP 403 to me, so I could not confirm this. Keep that link only if the journal PDF was really read. If not, F7's text already omits it. Delete the matching claims in PRIOR.md (first bullet) and proof.md §6. [Applied. The claims were removed.] arXiv v1, arXiv v2 and the copies on Hauenstein's and Molzahn's own pages all show 2056 and 11,860.

**F9. RESULT.md, first paragraph,** [and proof.md §1. The rank is that of the full matrix, diagonal included. Coss et al. do not discuss the diagonal, but this is the convention of their rank-one model $`kk^t`$. Applied.]

**F10. PRIOR.md.** Rewrite for outside readers. [The report gives a replacement for the whole file. Applied and extended in PRIOR_WORK.md.]

**F11. CONJECTURES.md.** [Remove a link to a working file and rename the last section to "Open". Applied.]

**F12. Files not to publish:** [a list of working files. None of them is published here, and no published file links to them.]

**F13. Citing the journal.** The paper appeared in the **SIAM Journal on Applied Algebra and Geometry** 2(1), 45–71 (2018), doi 10.1137/17M1128198. [A remark on a wrong journal name in our working notes is left out.]

## 5. Optional

- proof.md §2 and intersection.md §1 say "the common product". Define it once: "the common value $`t=x_iy_i`$".
- CERTIFICATES.md, first paragraph: "They certify distinct simple branches" would be clearer as "Together with §§1–3 of proof.md they certify distinct simple solutions".
- The independent recomputation of all 45 entries could be mentioned in RESULT.md.

[All three applied.]

## 6. Not checked

- The journal PDF (HTTP 403). OpenAlex and Semantic Scholar citation lists refused access (rate limit, HTTP 429), so I did not re-screen the citing papers.
- The text of Baillieul–Byrnes, Zaslavsky, Varchenko and Orlik–Terao. They are cited from secondary sources (arXiv papers quoting them) or standard knowledge. The page numbers for Baillieul–Byrnes come from a search result.
- Groebner counts for (9,3) and above. Those cells rest on homotopy with certified endpoints.
- The Groebner runs use one prime, with a second random system only for (6,1), (6,2), (6,3) and (8,2).
- `generate.py` was run through `audit.py`, but its completeness argument was only read, not re-proved.
- Why the published table differs. I have no evidence on the cause.
- [An earlier working document, beyond its section on this problem.]

## 7. Files here

[`gb_count.py`](gb_count.py), [`hc_count.jl`](hc_count.jl), [`arrangement.py`](arrangement.py), [`witness_check.py`](witness_check.py), [and two output logs, which are not published]. `gb_count.py` and `arrangement.py` need the environment variable `MSOLVE` set to an msolve binary. [`witness_check.py` contained a copy of Table 2. The published version compares a SHA-256 of the table instead. The other three programs are unchanged.]
