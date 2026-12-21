# Hostile referee audit: steiner-exact-formula

Auditor: Opus 5.5, 2026-12-21. Scope: the claim that $L_c(v)=U(v)=\lfloor(5v+19)/18\rfloor$ for every admissible $v\ge37$, the new constructions in proof.md §3–4, the shift-by-one obstruction, and the Lean file `lean/Exact.lean`.

## Verdict: **SOUND**

I rebuilt every construction from the prose of proof.md alone, without importing any repo code. Every admissible order from 37 through 22,000 gives a genuine STS whose natural cyclic order is exactly $U$-good, meaning $U$-good and not $(U+1)$-good. The weight upper bound and the shift obstruction check out in general on paper and numerically. Lean 4.33.1 re-checked `Exact.lean` cleanly with warnings as errors, and `exact_formula` / `exact_witness` depend only on the three standard axioms. The formal statement matches the claim. I found no mathematical errors, only presentation and scope caveats.

## What I did

| Script | What it does |
|---|---|
| `build.py` | Independent transcription of proof.md: ordinary and variant endpoint pairs, middle rows of types A/B/C, the omit/add tables, the coset orbit, the $r=13,t=2$ list and the colored words (letter → sorted $D$, color = last digit), with the $r=9$, $t=2,4$ singletons. It develops every block, asserts block count $v(v-1)/6$ and that every pair is covered exactly once, and computes the exact goodness of the order $0..v-1$ as $\min_b(v-\text{maxgap}(b))$. It also asserts the claimed position and difference sets of every endpoint-pair list. |
| `fast.py` | The same tables, checked in $O(v)$ by counting (distance, start mod 3) keys: every key exactly once, plus exact goodness. |
| `upper.py` | Weight function from §1 (scaled by 2). Checks $S<0$ at $K=U+1$. For $v\le400$ it exhaustively checks nonnegative block weight for every $K$-good gap triple. It also checks the $S$ values at $K=U$ and $S-w(q)$ in residues 9 and 15. |
| `lean.log` | Output of re-checking an identical copy of `Exact.lean`, run under a 6G cap with 3 threads and `-DwarningAsError=true`. |

## Results

* **Full development, v = 37..700** (222 orders, which includes the requested t = 2..10 in all six residues): every one is an STS with goodness exactly U. There were 0 mismatches.
* **Key count, v = 37..22,000** (7,322 orders, t up to 1,222, so every class of t mod 72 at least 15 times): 0 mismatches. Every endpoint-pair list has the claimed positions $[1,2s-1]\cup\{2s+\delta\}$ and differences, for both the ordinary pairs and the r = 1 variant.
* **Upper bound:** S < 0 at U+1 for all v < 2400. The §1 table of S values matches exactly, and so does the U − 5t row. Block weight is never negative for K-good triples, checked exhaustively for v ≤ 400 (K = U and U+1).
* **Obstruction:** at K = U for r = 9, 15, S = 10t+8 and 4t+8. After removing w(q) the sums are −6t−6 and −12t−18, as stated, for all v < 2400.
* **Repo checks re-run:** `certify.py` ("All affine and exceptional certificates verified") and `check_text.py` both pass.
* **Lean:** it compiles with warnings as errors in about 61 s wall time. The axiom reports are identical to `lean/verified.txt`. There is no `sorry`/`admit`/`native_decide`/custom axiom, instance or notation.

## Line-by-line review of the general arguments

* **§1 upper bound (general, paper).** For a K-good triple, a+b ≥ K and c ≥ v/3 ≥ K, so d ≥ K. If b ≥ K the weight is at least −C + 2·C/2 = 0. Otherwise it is at least 6(a+b−d) ≥ 0. The constant pieces cancel because [1,t] has t terms equal to −C and [M+1,H] has 2t terms equal to C/2. The S formula is a sum of two arithmetic series. This is correct for all t, and it is the inherited base bound.
* **Shift obstruction (general, paper only).** The stabilizer of a block acts freely on its 3 points, so short orbits are cosets of {0,q,2q}, and they form a single orbit. The total q(3q−1)/2 is never divisible by 3q, so that orbit is forced. It uses exactly the distance-q pairs. The remaining weight is v(S−w(q)) < 0. Shift 2 generates shift 1 since v is odd. Shift 3 is attained by the construction. Correct.
* **Variant endpoint pairs, r = 1** (Skolem-type: differences [1,s−1] ∪ {s+1}). The parity condition is consistent with the hook rule δ = 1 iff s mod 4 < 2, which I checked by hand. The table was verified for every s ≤ 1,221. The infinite-s statement rests on run/endpoint arithmetic, which `certify.py` and Lean (`nearEnd`/`nearMid`) check symbolically for all s.
* **Middle rows (2).** l = (j+t+e) mod (2t+1) is a permutation, and so is m = 3t−j−l. The multiset F is a union of three intervals, a general identity. The omit/add tables reproduce T − F in every case I built.
* **Colored rows (1).** The key rule (orientation of the third pair flips when x+y > H) is correct. Development by i + 3j covers each key class exactly once because 3 | v. My key counter implements this independently, and full development through v = 700 confirms it.
* **Generality.** All quantities are affine in u inside each class of t (mod 6 for the colors, mod 4 for the endpoints). My finite check runs far past every affine crossing point, so it is strong evidence of the shape for all t, but it is not a proof. The all-parameter proof is the affine certificate plus Lean, and Lean re-checked it.

## Issue table

| # | Severity | Issue |
|---|---|---|
| 1 | Minor (scope) | The "smallest shift is 3 at r = 9, 15" / "invariant under +1 precisely when..." claim is **paper-only**. It is not in Lean, though README admits this. It concerns only the natural labeling of the maximizing order, not cyclic automorphisms in other labelings, and this is stated. |
| 2 | Minor (exposition) | §4 says "Name the members of D in increasing order A, B, C". This is correct, but the colored-word tables are opaque. A reader cannot check them without the pseudocode or a computer. The general key bookkeeping is affine and certified, not explained in prose. |
| 3 | Minor (exposition) | Many steps are "by substitution". The variant-pair "missing positions/differences" table gets no human-readable derivation. It is fine given the certificate and Lean, but a journal referee would want more. |
| 4 | Minor (novelty) | The prior-work screen was rate-limited (OpenAlex 429s). No priority claim is made. A proper novelty audit is still needed before publication. |
| 5 | Note | `Good`/`feasible`/`Lc` in Lean are faithful: every start s, window `steps s (e x) < k`, every STS on `Fin v`, every bijection, with Lc the sSup bounded via `upper`. The only gap from the informal statement is that "any v-point set" relies on transport, which is a trivial step. |

## Verified vs unverified

**Verified by me:**
- Every construction in proof.md, as written in the prose, gives an STS with exact goodness U for every admissible v in 37..700 (full development) and 37..22,000 (key count).
- The endpoint-pair position and difference sets hold for s ≤ 1,221, for both the ordinary and the variant lists.
- The §1 S table and U − 5t table are right, S < 0 at U+1, and block weights are nonnegative (exhaustive up to v = 400). The general paper argument for the upper bound is correct.
- The shift-by-one obstruction is correct on paper and numerically.
- Lean `Exact.lean` re-checks with standard axioms only, and its statement is faithful.
- The repo's `certify.py` and `check_text.py` pass.

**Not verified independently:**
- That `lean/generate.py` regenerates `Exact.lean` byte for byte. This is moot, because Lean checked the file itself.
- Internal faithfulness of the Lean helper lemmas (`CP.row`, `tag_shift`). This is moot, because the end-to-end statement is checked.
- Novelty and prior art.
- The internals of the base result beyond its §1 bound. It is inherited as refereed, and my builder independently re-verifies the inherited r = 3, 7, 13-odd constructions in range.
