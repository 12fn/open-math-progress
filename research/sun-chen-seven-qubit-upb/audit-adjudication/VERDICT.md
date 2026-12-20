# Adjudication: Sun & Chen, arXiv:2102.11553v1, Theorem 3

## VERDICT: THEOREM 3 FALSE (flaw at Appendix B, the sentence right after (B1): "If the set Φ is locally reducible, then the set Φ can be splited into two disjoint subsets P and Q such that the elements of P are orthogonal to that of Q on system C_S". Lemma 4 repeats the same step.)

"Locally indistinguishable" in the paper means ordinary LOCC. There's no restricted measurement class. The paper gives no numerical realization, so the theorem has to be read as a claim about the symbolic array, and its proof uses only the orthogonality pattern. Our realization is a faithful instance of exactly that array. With exact arithmetic it admits a perfect **one-way** LOCC protocol, with the five-qubit block measuring first, on **all 21** two-versus-five cuts. That includes the cut {6,7}, the paper's own worked example in Lemma 4. Random faithful realizations behave the same way, so this is not an artifact of one realization.

## 1. Transcription and "the paper's realization"

* (B1) in Appendix B lists the 11 states with primes intact. I retyped it directly in `adjudicate.py`. Where the extracted text of Eq. (3) is legible (the primes come out as stray `0` marks), it agrees row by row. Exact checks: every pair of rows has exactly one column with opposite symbols, and the opposite-pair counts per column are (10,10,11,6,6,6,6), matching (A31).
* The script compares this independent transcription with the sweep's table in proof.md entry by entry: **identical**.
* **The paper has no specific realization.** Eq. (3) is symbolic. The only constraint, in §II, is that {a,a'}, {b,b'}, … are orthonormal bases "different from {0,1} and from each other". I searched the text: no angles, no numbers, no explicit vectors anywhere. Appendices A and B argue purely combinatorially from (3) and (A31). So Theorem 3 asserts indistinguishability for the array, which means for every faithful realization. The "holds for theirs, ours differs" option doesn't exist, because "theirs" is the class that ours belongs to.
* Our realization (`../certificate.json`) uses integer rays, none on the computational axes, with distinct, non-parallel and non-perpendicular rays per column. Exact checks: faithful, 128-dim tensor orthogonality, unextendible (exhaustive class-cover test, max cover 10 < 11). It's a valid instance of Theorem 2's UPB.

## 2. Exact distinguishability test (own code, Fractions only)

**Criterion for five-to-two.** Sender S is the 5 qubits, receiver is {m,n}. Let G_ij = ⟨a_i|a_j⟩ on S. A perfect one-way protocol exists iff there is a POVM on S whose every outcome leaves an active label set that is pairwise orthogonal at the receiver. Fine-grain to rank-1 outcomes ω_t, with v_t[i] = ⟨ω_t|a_i⟩. Then the condition is G = Σ_t v̄_t v_tᵀ with each supp(v_t) a receiver-orthogonal clique. Conversely, any such decomposition is realized by the isometry span{a_i} → ℂ^T, a_i ↦ y_i (the Grams are equal), plus I−P on the complement.

**Sufficient certificate used.** Solve (I−K)w = 1 exactly over ℚ, with K_ij = |G_ij|/G_ii. If w > 0 and every slack w_i G_ii − Σ_j w_j|G_ij| > 0 (checked exactly), then WGW = Σ(diagonal singletons) + Σ_edges (2×2 rank-1 blocks). Each block sits on a pair i,j with G_ij ≠ 0. Such a pair is opposite in no sender column, hence opposite in m or n, hence orthogonal at the receiver (checked by assertion). So every outcome keeps at most 2 labels, and those 2 are orthogonal on the receiver. The receiver then finishes. This is the same construction as the sweep's, but my weights are computed independently, not read from their certificate.

**Results for our realization** (`ours_results.json`):

| Direction | Result |
|---|---|
| 5 → 2 | **Exact protocol on 21/21 cuts.** ρ(K) is between 0.05 and 0.67; 23–32 outcomes; every slack is strictly positive. A float rebuild of the POVM (`split_check.py`) gives ‖YᵀY − WGW‖ ≈ 4e-16 and confirms the outcome support/orthogonality structure. |
| 2 → 5 | Impossible on 21/21 cuts (exact). For every maximal receiver-orthogonal clique T, the vectors {a_i : i ∉ T} already span ℂ⁴. So no outcome of any sender POVM can have a clique as its active set. (Necessary-condition test.) |
| Control | The same span test run in the 5→2 direction never refutes (span = 11 = rank). The impossibility test is therefore not vacuous. |

**Random faithful realizations** (`random_results.json`, 30 seeds, integer rays in [−12,12]): every one has an exact 5→2 protocol on at least 17/21 cuts, 600/630 in total, and 13/30 work on all 21. The remaining 30 cut instances are only **inconclusive**. On those cuts the receiver-orthogonality graph has triangles, so SDD is sufficient but not necessary, and none is certified infeasible. So every realization tested contradicts Theorem 3. The first 10 seeds also show 2→5 impossible on 21/21 cuts.

One-way LOCC is a special case of LOCC. These states are therefore LOCC-distinguishable across every two-versus-five cut, full stop.

## 3. The flaw

Appendix B's definitions are standard: locally distinguishable means some LOCC sequence distinguishes the states. An orthogonality-preserving (OP) measurement keeps the states orthogonal. Locally reducible means an OP local measurement distinguishes one or more states.

* Step "distinguishable ⇒ some party has a nontrivial OP measurement (reducible)" is fine.
* **Broken step:** "reducible ⇒ Φ splits into disjoint P, Q with P ⟂ Q on one side." That only describes OP measurements that are projective partitions of the label set. A general OP measurement can have overlapping outcome supports: here each label is active in several outcomes, and each outcome keeps one or two labels. It needs no disjoint orthogonal split.
* Cases (i) and (ii.a–e) then prove only that no such split exists. `split_check.py` confirms that much is true: on all 21 cuts, the local nonorthogonality graph is connected on both sides. The lemma is correct but beside the point, so the conclusion doesn't follow. Lemma 4 ("graph-theoretic proof") has exactly the same step: "Then we obtain that K can be splitted into two disjoint subsets P and Q". Its worked cut {6,7} is one where our explicit 23-outcome protocol works.

## 4. Notes for the sweep

* Our protocol is valid. I found no error in the realization, the transcription or the certificate. RESULT.md's "Two versus five" row is correct, and it can be strengthened. The contradiction doesn't depend on reading Theorem 3 as a claim about all faithful realizations, since the paper names no other realization. It also holds generically, not just for our rays.
* The previous referee's point stands. On these cuts the 5-qubit side is 32-dimensional and holds only 11 states, so a cheap OP measurement already refutes "locally irreducible". Still, the one-way protocol is the right evidence against Theorem 3 as stated, because the theorem claims LOCC indistinguishability.
* I didn't check a published journal version, because there was no network access. Per the publication policy, email the authors before any paper.

## Reproduce (from this folder)

```sh
systemd-run --user --scope -q -p MemoryMax=6G -p AllowedCPUs=0-3 python3 -B adjudicate.py 30   # ~1 min
python3 -B split_check.py
```
