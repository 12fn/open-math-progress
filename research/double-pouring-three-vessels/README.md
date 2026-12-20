# Double pouring with three vessels: h(N,3) = 5·2^(N−1)? (Jäger–Lehtilä, Conjecture 17)

**Update (19 December 2026, [grind2/](grind2/RESULT.md)):** the conjecture now holds for **every N ≤ 49**, i.e. h(N,3) = 5·2^(N−1) for N ≤ 49 (our earlier check covered N ≤ 15). Lemma X is proved for every composite odd part q of the residual sum, for every odd part q < 2^40 except the single prime q = 688650664411, and for every residual sum with 1024 ∤ n. Computer-assisted with paper proofs; two independent automated referee audits ([first](grind2/audit-astra/AUDIT.md): two defects, fixed; [second](grind2/audit-astra2/AUDIT.md): one correction, applied, and the N = 49 witness). The general conjecture remains open.

**Update (20 December 2026):** exact values now through N = 55, refereed twice; see [grind3/RESULT.md](grind3/RESULT.md).


**Status: partial.** The conjecture is **not** proved. It is reduced, by complete paper proofs, to one open lemma (Lemma X) about a thin explicit set of sums, and the unconditional bounds are improved to

    5·2^(N−1) ≤ h(N,3) < 5.6·2^(N−1)      for all N ≥ 1

(the previously published upper bound was 5·2^N − 1). With a computer search the conjecture holds for N ≤ 15.

## Source

- G. Jäger, T. Lehtilä, *The generalized double pouring problem: analysis, bounds and algorithms*, [arXiv:2504.03039](https://arxiv.org/abs/2504.03039); Discrete Appl. Math. 388 (2026). Conjecture 17; the old upper bound is their Corollary 16.
- The same statement is the 15 Dec 2025 comment on [OEIS A256001](https://oeis.org/A256001).
- Background: Frei, Rossmanith, Wehner (FUN 2021).
- Definitions were taken from the arXiv version; the journal version was not compared.

**Prior work (audited 19 December 2026).**

[Jäger and Lehtilä, Table 2](https://arxiv.org/pdf/2504.03039v1#page=12) (2025) gave exact values through N = 9. [OEIS A256001](https://oeis.org/A256001) lists first sums. Karl Desfontaines’s comment of 15 December 2025 and [last-sums data](https://oeis.org/A256001/a256001_3.txt) [linked in February 2026](https://oeis.org/history?seq=A256001&start=10) address the other endpoint. If the reported sweep through sum 879,311 is correct, [Corollary 16](https://arxiv.org/pdf/2504.03039v1#page=6) caps all candidates for N ≤ 17 at 655,359, so the data imply equality through 17. The audit deduced this without rerunning the sweep. The data give a witness at 18 but leave a gap before the cap of 1,310,719.

The audit found no earlier verification for the full range 18–49 or proof of our Lemma X families covering composite odd parts, odd parts below 2⁴⁰ except 688650664411, or residual sums indivisible by 1024. The all-N conjecture remains open.

Problem in brief: a state is a triple of non-negative integers; a pouring step picks two vessels x ≤ y and replaces them by 2x, y − x. A state is p-pourable if a vessel can be emptied in at most p steps; h(N,3) is the largest n such that every state of sum n is N-pourable.

## What is proved, and how it is verified

All of the following are **paper proofs** (in `proof.md` and `lemmaX/proof.md`). No proof step depends on a computation. Nothing is formalised in Lean. Each lemma was also checked numerically (see below). One independent model referee read `proof.md`; no human has read either document.

| Result | Where | Verification |
|---|---|---|
| Theorem 1: every state of sum 5·2^(N−1) is N-pourable, so h(N,3) ≥ 5·2^(N−1) | `proof.md` §1 | paper proof; brute force for sums 5…80 |
| Theorems 2–4: for n > 5·2^M the state w(n) = (1, ⌊2n/5⌋, n−1−⌊2n/5⌋) is not (M+1)-pourable **iff** n ∉ R_M, an explicit thin residual set (essentially the multiples of 8 in (5·2^M, 6.25·2^M)) | `proof.md` §2–4 | paper proof; `verify_w` exhaustive comparison |
| Corollary 5: h(N,3) < 6.25·2^(N−1), h(N,3) even for N ≥ 2, h(N,3) ∈ {5·2^(N−1)} ∪ R_(N−1), equality for N ≤ 3 | `proof.md` §5 | paper proof |
| Theorem A (7-cycle witness): a second explicit witness family, M-safe for every n ≥ 5.6·2^M with no exceptions, and for no smaller n. Hence h(N,3) < 5.6·2^(N−1) | `lemmaX/proof.md` §2–3 | paper proof; `thmA`, `check_thmA.py` |
| Proposition N: necessary condition for witnesses with a vessel 1 (no family (1, ≈αn, ·) beats 5.6 except w(n)) | `lemmaX/proof.md` §4 | paper proof; `propN` |
| Lemma Z: an invariant explaining the odd-vessel witnesses in the data | `lemmaX/proof.md` §4 | paper proof |
| Conjecture 17 for N ≤ 15 | `lemmaX/proof.md` §5–6 | **computer-assisted only**: exhaustive search finds a witness for every residual sum with M ≤ 14 |

## What is open

**Lemma X:** for every M ≥ 3 and every residual sum n ∈ R_M ∩ (5·2^M, 5.6·2^M), some state of sum n is not (M+1)-pourable. Conjecture 17 is equivalent to Lemma X. On these n the witness w(n) provably fails, and no uniform replacement family was found. Section 7 of `proof.md` and Section 5 of `lemmaX/proof.md` record the failed attempts (witness-shape exploration, lifting chains n = q·2^e, candidate families) and the computer evidence: witness counts along chains grow roughly geometrically (up to n = 671744 for q = 41).

## Novelty

The earlier literature check did not separately establish priority for the bound 6.25·2^(N−1) or Theorem 4.

## Reproduce

Plain C/C++/Python 3, no dependencies. Compile with `gcc -O2 -o X X.c` or `g++ -O2 -o X X.cpp`.

- `scripts/check_lemmas.py NMIN NMAX [STEP]`: exact-rational check of Lemmas 3–5, Proposition 6, Theorems 2 and 4, and brute force of Theorem 1 for sums 5…80.
- `scripts/verify_w.c` (`verify_w NMIN NMAX [STEP]`): exhaustive search from w(n) against the criterion n ∈ R_M; prints COUNTEREXAMPLE on any disagreement.
- `scripts/dist.c`: exact pouring distance of every state of a given sum. `scripts/resid.c`: number of non-(M+1)-pourable states for n ∈ R_M. `scripts/chain.cpp`, `chain_dump.cpp`: exact witness sets along n = q·2^e.
- `lemmaX/scripts/`: `thmA.cpp` and `check_thmA.py` (Theorem A), `propN.cpp`, `mina.cpp` and `recheck.py` (the M ≤ 14 residual search), plus exploration tools.

## Files

- `proof.md`: first document. Sections 0–5 are complete proofs, 6 heuristics, 7 the gap, 8 the list of computer checks.
- `lemmaX/proof.md`: second document (Theorem A, Proposition N, Lemma Z, the M ≤ 14 evidence, failed attempts, reproduction).
- `scripts/`, `lemmaX/scripts/`: sources only (binaries removed).
- `data/`, `lemmaX/data/`: outputs (`summary.txt` has D(n) and witness counts for n ≤ 4005; `resid_*`, `resid_big/`, `chain/`, `mina_M*`, `thmA_*`, `propN.txt`).
- The source papers are cited above, not redistributed.
