# Adversarial audit: optical-code-maxima (Opus)

**Verdict: SOUND.** It holds that M(v,6,2,1) = 9 for 173 ≤ v ≤ 179 and M(v,7,2,1) = 6 for 163 ≤ v ≤ 167, both under the definition as quoted. I found no mathematical error. The issues listed below are framing and provenance points. None of them is a gap in the proof.

Date: 2026-12-19. Everything I produced lives in this folder. The sandbox rebuild is in `rebuild/`, a copy of `lean/ cert/ check/ check.sh`, so nothing outside `audit-opus/` was touched.

## 1. Definition faithfulness

- **RESULT/proof.md.** Words are k-subsets of Z_v. Autocorrelation is |C_i ∩ (C_i+t)| ≤ 2 for t ≠ 0. Cross-correlation is |C_i ∩ (C_j+t)| ≤ 1 for i ≠ j and every t, including t = 0. That is the standard (v,k,λa,λc) = (v,k,2,1) OOC, with λa = 2 on autocorrelation and λc = 1 on cross-correlation. The roles are not swapped.
- **Lean (`lean/Code.lean`).**
  - `hits A B t` is the set {(a,b) ∈ A×B : a−b = t}. `hits_overlap` proves |hits A B t| = |A ∩ (B+t)|, so the formal statement matches the shift-intersection form exactly.
  - `Auto` is ∀ t ≠ 0, ≤ 2. `Cross` is ∀ t, ≤ 1, and it is required for every ordered pair A ≠ B in the code.
  - `Ooc` also requires `A.card = k`. `Code` is a `Finset` of `Finset (ZMod v)`.
  - `Maximum v k s` means that a code of size s exists and every code has size ≤ s. That is exactly "the maximum is s".
- The Finset encoding makes repeated words impossible. That costs nothing, because cross-correlation at t = 0 already rules out duplicates.
- **Caveat (unverified by me, no network).** I did not see the paper's Definition 1 myself. I relied on the quote in RESULT.md. The quoted form is the textbook definition, and the notation order M(v,k,λa,λc) is the usual one.

## 2. Optimality argument, line by line

I checked every step and all of them are correct.
- **Directed-difference bijection.** Under the autocorrelation limit, each nonzero directed difference has ≤ 2 representations.
- **Folded distance d.** For d ≠ v/2, the number of unordered pairs at distance d equals the multiplicity of the directed difference d. So there are ≤ 2 pairs per distance. For d = v/2 a single pair contributes 2, so there is ≤ 1 such pair.
- **Cross ≤ 1 ⇒ distance sets disjoint.** If a−a' = ±(b−b'), the shift a−b (or a−b') aligns two points. So Σ|D(A)| ≤ ⌊v/2⌋. I re-derived this, and the Lean file `supports_disjoint` proves it formally.
- **Per-word threshold.**
  - k = 6 has N = 15 pairs. A word with |D| ≤ 8 must have exactly 8 distances, with one distance on a single edge. Ruling that out gives |D| ≥ 9.
  - k = 7 has N = 21 pairs, and the same argument gives |D| ≥ 12.
  - "N = 2m−1" holds in both rows: 15 = 2·8−1 and 21 = 2·11−1.
- **Final counting.**
  - 10·9 = 90 > 89 = ⌊179/2⌋ ≥ ⌊v/2⌋ for every v ≤ 179.
  - 7·12 = 84 > 83 = ⌊167/2⌋.
  - The Lean hypotheses match: `hm : k(k−1)/2+1 = 2m` and `cap : v/2 < (s+1)(m+1)`, i.e. 89 < 90 and 83 < 84.
- **Sections 3–4 (the quadruple and certificate logic).**
  - Partner uniqueness is correct, because a repeated distance cannot be v/2.
  - The clash rule is correct: Bézout applies with gcd(g,v) = 1 and i ≠ j.
  - The small-subgroup rule is correct and slightly wasteful. The kernel has h elements, including 0, and h < k(k−1)/2 is sufficient.
  - The whole DAG is kernel-checked in Lean, so I did not re-verify it independently.
- **"Distances required per word".** The RESULT column reads "≥ 9" for k = 6 and "≥ 12" for k = 7. My own exhaustive search (§3 below) confirmed both. It also showed the thresholds are tight: words with |D| = 9 (k = 6) and |D| = 12 (k = 7) exist, and the certificates use them.

## 3. Independent checkers (mine, not reusing theirs)

**`lower_check.py`** takes the definition literally. For every ordered pair of words (i,j) and every t in Z_v, except i = j with t = 0, it computes |A_i ∩ (A_j+t)| directly. It also checks the k-subset property, the range, the word count and disjointness of the distance sets.

| row | lengths | result |
|---|---|---|
| k = 6 | all 7 | 9 words, max auto = 2, max cross = 1 |
| k = 7 | all 5 | 6 words, max auto = 2, max cross = 1 |

The distance sets are pairwise disjoint: Σ|D| is 81 for k = 6 and 72 for k = 7, and in each case the union has that same size. The output is in `lower_check.py`'s stdout and reproduces in under 1 s.

**`upper_enum.c`** (OpenMP, 4 threads) is an exhaustive one-word enumeration. It differs from the authors' version in three ways:
- It anchors at the point *after the largest* circular gap, where theirs anchors at the shortest gap.
- It tracks folded-distance multiplicities directly.
- It prunes by pigeonhole: the remaining pairs must be ≤ (distances used once) + 2·(m − |D|).

It found **0 words** with |D| ≤ 8 for k = 6, v = 173..179, and **0 words** with |D| ≤ 11 for k = 7, v = 163..167. The output is in `upper_enum.out`; the total runtime is about 7 s.
- **Positive controls.** At m = 9 (k = 6, v = 173) and m = 12 (k = 7, v = 163) it finds 113,328 and 101,814 anchored words respectively. That shows the search is not vacuous.
- **Brute-force cross-validation.** `brute_control.py` runs without pruning, again using the literal shift-intersection definition. Its anchored counts match `upper_enum` exactly in 11 small cases, covering k = 5,6,7, odd and even v, and cases with both zero and nonzero counts. For example, (6,24,8) gives 4 and (7,28,11) gives 12. The output is in `brute_control.out`.

**Authors' `check.sh`.** I re-ran it in the sandbox copy and it passed (exit 0, 18 s). The log is `standalone_rerun.log`.

## 4. Lean

- **Red-flag grep.** I searched every `.lean` file for `sorry`, `native_decide`, `axiom`, `extern`, `implemented_by`, `unsafe`, `opaque`, `admit` and `ofReduceBool`. There are **no hits**. The only options set are `maxRecDepth` and `maxHeartbeats`, which are harmless. The large checks use `decide +kernel`, which is kernel-checked and is not `native_decide`.
- **The statement of `OOC.twelve`.** It is the conjunction of `Maximum v 6 9` for v = 173..179 and `Maximum v 7 6` for v = 163..167. That is exactly the claim in RESULT.
- **Reasoning chain.**
  - `upperBound` derives `C.card ≤ s` for an arbitrary `C : Code v` with `Ooc k C`. The certificate DAG enters only through `Bad k vs []`, which is defined as ∀ v ∈ vs, ∀ x, Good k x → False.
  - `toGood` derives `Good` from any word with |supp| ≤ m, using only the OOC definition.
  - So the DAG is a sound lemma. It does not have to be trusted beyond the kernel.
- **Rebuild.** I rebuilt everything from source in `rebuild/`, using the FC dependency oleans, Lean 4.33.1, toolchain cmp OK, under a 6 GB cap. The log is `lean_rebuild.log`, and its tail is reproduced in §6 below.

## 5. Issues found

| # | Location | Severity | Issue |
|---|---|---|---|
| 1 | RESULT.md headline and "Why the bounds meet"; proof.md §1 | Minor (framing) | The upper bounds 9 and 6 are the paper's **already-published** B1 column ("166–179 11 9", "148–167 7 6"). The new mathematical content is the *attainment*, i.e. 12 explicit codes. The optimality proof re-derives a known bound independently. RESULT does say "These are upper-bound rows" and that it found "no prior public attainment", but a reader skimming "proof of optimality in Lean" could think the ceiling is new. Recommend one explicit sentence: "Upper bounds were known [Tables 5–6]; the contribution is the matching constructions (plus an independent formal re-proof of the ceilings)." |
| 2 | RESULT.md "Exact statement" quote of Definition 1 | Minor (provenance) | I could not check the definition against the PDF (no network). The quote is the standard OOC definition, so the risk is low. A human should confirm it against p. 2 before external release, along with the "exact sizes through 165/153" claim. |
| 3 | RESULT.md scope | Info | 166–172 (k = 6) and 154–162 (k = 7) remain open. The same per-word argument plausibly gives the ceiling there too, but attainment was not found. RESULT correctly makes no claim about them, and that is fine. Note that the per-word thresholds were verified only for the stated lengths. |
| 4 | proof.md §4 "small subgroup" | Cosmetic | The bound h < k(k−1)/2 is valid but not tight. The kernel contains 0, which is not a nonzero difference. It is not wrong. |
| 5 | RESULT.md "There is no remaining mathematical gap" | Info | I agree, conditional on #2. The kernel proof plus two independent exhaustive enumerations (theirs and mine, with different anchors) leave no room. |
| 6 | Constructions | Info | There is a lot of slack: 81 of 86–89 distances are used for k = 6, and 72 of 81–83 for k = 7. This is consistent with the attainment being easy once the reflected-pair construction is chosen. It is not a flaw, but it is worth noting for the novelty claim, since the paper's authors presumably could have found these. Prior-work priority remains as uncertain as RESULT says. |

No issue rises to "gap" or "wrong".

## 6. Lean rebuild result

The rebuild **passed** (exit 0, 2 min 47 s wall). It ran under `systemd-run --scope -p MemoryMax=6G` with `LEAN_NUM_THREADS=2`, using an unmodified copy of the sources.

- The transcription `cmp` matched for Dag6, Dag7, Witnesses and Result. So the Lean witnesses and DAG match `cert/` byte-for-byte after regeneration.
- All 11 modules compiled.
- `'OOC.twelve' depends on axioms: [propext, Classical.choice, Quot.sound]`. That is the standard set: no `sorryAx` and no `Lean.ofReduceBool`.
- All 4 negative controls were rejected by Lean.

One note on running it: `lean/run` relies on `lean` being on PATH, and a bare `systemd-run --scope` shell did not inherit `~/.elan/bin`. That is a reproducibility nit, not a soundness issue.
