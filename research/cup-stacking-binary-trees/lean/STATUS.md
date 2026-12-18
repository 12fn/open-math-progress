# Lean 4 formalisation of "the root of T_h is solvable for every h >= 3": status

Directory: `cup-stacking-binary-trees/lean/`. Lean v4.33.1 with the Mathlib of
`open-math-agents/.oma/formal-conjectures` (read-only). Date: 2026-12-18.

## Result

**Theorem A is kernel-checked in full**, with no `sorry`, `admit`, `native_decide`, new `axiom`,
`implemented_by` or `extern`:

```lean
-- Cup/Defs.lean
def TheoremA : Prop := ∀ h : ℕ, 3 ≤ h → Solvable h []
-- Cup/Main.lean
theorem theoremA : TheoremA
theorem root_solvable_iff (h : ℕ) : Solvable h [] ↔ h ≠ 2
```
```
'Cup.theoremA' depends on axioms: [propext, Classical.choice, Quot.sound]
```

What "kernel-checked" means here: every file below was elaborated and its proof terms were checked by the Lean
kernel; all finite computations (replays, certificate arithmetic, (N1)-(N7)) are done by `decide +kernel`, i.e. by
kernel reduction, not by compiled code. What it does not mean: nobody but the author of these files has compared
the Lean definitions with the sources (see `faithfulness.md`, about 45 lines of definitions to read), and the
result is still unpublished and unrefereed. Only the root is covered; non-root vertices (the rest of Conjecture
5.1) and Theorem B of proof.md are not formalised.

## Milestones

| | Content | Files | Kernel-checked | Axioms | Lines (hand-written) |
|---|---|---|---|---|---|
| Step 0 | audit fixes as a patch (`fixes.patch`: Osijek, integrality / par / table assertions in `check_asym`); patched checker passes `all 14 quiet` | `fixes.patch`, `patched/` | n/a (Python) | n/a | 44 (patch) |
| M1 | definitions, statement of Theorem A, `dist` = graph distance of the tree, |T_h| = 2^(h+1)-1 | `Cup/Defs.lean`, `Cup/Graph.lean`, `faithfulness.md` | yes | standard 3 | 252 + 155 |
| M2 | verified replay checker; root solvable for h = 0, 1, 3, 4, 5, 6, 7; root of T_2 not solvable | `Cup/Small.lean`, `Cup/Data/Direct.lean`, `Cup/NotTwo.lean` | yes | standard 3 | 260 + 495 (401 of them the list of reachable positions of T_2) |
| M3 | Lemmas 2.1-2.3, Lemma 3.2(a),(b), Theorem 3.3, Lemma 4.2, Fact (i), verified checker for Definition 3.1; 123 shave certificates and 86 base states evaluated | `Cup/Level.lean`, `Cup/Shave.lean`, `Cup/Cert.lean`, `Cup/Data/Shave.lean`, `Cup/Data/States.lean` | yes | standard 3 | 246 + 478 + 401 |
| M4 | Lemma M with verified checker for Definition 4.3; all 2009 mix certificates evaluated; chain 3 <= h <= 2020; good states for 1000..2007 | `Cup/Mix.lean`, `Cup/Data/Mix0..20.lean`, `Cup/Data/Chain.lean`, `Cup/Data/GoodBase.lean`, `Cup/ChainLemmas.lean` | yes | standard 3 | 418 + 40 |
| M5 | Lemma 6.1, (N1)-(N7) with exact rationals, Theorem 7.2, Corollary 7.3, Theorem A | `Cup/RoundingProof.lean`, `Cup/Rounding.lean`, `Cup/AsymData.lean`, `Cup/StepArith{Defs,Num,A,B,}.lean`, `Cup/StepIface.lean`, `Cup/StepThm.lean`, `Cup/Main.lean` | yes | standard 3 | 396 + 21 + 1110 + 54 + 164 + 98 |

"standard 3" = `[propext, Classical.choice, Quot.sound]` (a few lemmas need only a subset). Hand-written Lean:
about 4850 lines; generators: about 260 lines of Python; generated data: `Cup/AsymData.lean` (163 lines) and
`Cup/Data/*.lean` (about 10 MB).

## Theorems (statement, where, what it is in proof.md)

M1
* `Cup.treeGraph_dist (h) (p q : {p : V // p.length ≤ h}) : (treeGraph h).dist p q = dist p.1 q.1`
* `Cup.treeGraph_connected (h) : (treeGraph h).Connected`
* `Cup.card_TV (h) : Nat.card {p : V // p.length ≤ h} = 2 ^ (h + 1) - 1`
* `Cup.dist_false_true (p q) : dist (false :: p) (true :: q) = p.length + q.length + 2` (Lemma 2.1 in the form used)
* `Cup.Reach.glue` (Lemma 2.2 in the form used: independent play in the two subtrees of a vertex)
* `Cup.Reach.addAt : Reach h c c' → c' r ≠ 0 → Reach h (addAt c r e) (addAt c' r e)` (Lemma 2.3)

M2
* `Cup.checkDirect_sound (h) (ms) : checkDirect h ms = true → Solvable h []`
* `Cup.solvable_zero`, `Cup.solvable_1`, `Cup.solvable_3`, ..., `Cup.solvable_7 : Solvable 7 []` ([C2]; the move
  lists are those of `../certs/direct_h*.json`, 2 to 254 moves)
* `Cup.not_solvable_two : ¬ Solvable 2 []` (part of [C1]; a finite set of 401 positions closed under legal moves)

M3
* `Cup.St.level : K ≤ L → St K L A → St K L B → Cross (L + 1) A B A' B' → St K (L + 1) (A' + B')`
* `Cup.St.steps : K ≤ L → St K L X → (steps legal at level L+1) → usedL ss ≤ X →
  St K (L + 1) (2 • (X - usedL ss + madeL ss))` (the induction step of Lemma 3.2(a))
* `Cup.shaveRun_sound : shaveRun c = some al → St c.K c.Lmax (toPop al)` (Lemma 3.2(a) for a checked certificate)
* `Cup.St.shave : St K h X → K < h → (∀ t, X t ≠ 0 → t.1 + t.2 = h) → Solvable (h - K - 1) [] → Solvable h []`
  (Lemma 3.2(b) + Theorem 3.3, for every h)
* `Cup.checkShave_sound : checkShave c = true → Solvable (c.h - c.K - 1) [] → Solvable c.h []`
* `Cup.IsState.shave : IsState h l n → l ≤ h → Solvable (h - 4) [] → Solvable h []` (Lemma 4.2, for every h)
* `Cup.IsState.mass : IsState v l n → n.n0 * v + n.n1 * (v - 1) + n.n2 * (v - 2) + n.n3 * (v - 3) = 15 * 2 ^ (l - 3)`
  (Fact (i))
* `Cup.St.double`, `Cup.St.lift` (Fact (iii)), `Cup.checkState_sound` (Fact (iv))
* generated: `Cup.shave_<h>_<K> : Solvable (h-K-1) [] → Solvable h []` for the 123 certificates of [C3];
  `Cup.base_h<v>_L<l>_<id> : IsState v l ⟨..⟩` for the 86 base states of [C4]

M4
* `Cup.mix_lemma (m : MixCert) : m.Valid → (∀ cp ∈ m.comps, IsState (m.v0 + cp.s) cp.l cp.n) →
  IsState m.h m.top m.out` (Lemma M, for every certificate, any h)
* `Cup.mix_sound (m) (n) : (components are states) → mixOK m n = true → IsState m.h m.top n`
* generated: `Cup.mix_h<h>_<k> : IsState h top ⟨..⟩` for all 2009 mix certificates ([C4]), each proved from the
  previously generated states of its components
* `Cup.root_range (h) : 3 ≤ h → h ≤ 2020 → Solvable h []` ([C5]; h = 3..7 by explicit solutions, 120 heights by shave certificates, 1893 by states, the same selection as `checker.py all`)
* `Cup.good_base (v) : 1000 ≤ v → v ≤ 2007 → GoodState v` ([C6])

M5
* `Cup.rounding` (Lemma 6.1, as stated, bound 2; `x0` rational instead of real, which is all that is used).
  The proof differs from the text: Tutte's gadget and Mathlib's Birkhoff theorem
  (`exists_eq_sum_perm_of_mem_doublyStochastic`) instead of Hoffman-Kruskal.
* `Cup.N1_holds` ... `Cup.N7_holds`, `Cup.WF_holds : ∀ r < 4, (stepCase r).Nk` ([C7]; constants eps = 1/5000,
  V = 1000, N = 20 and gamma, eta, rho, Dm, M0, dM, mu, astar, zeta, kM, lo, lam as in Section 7, over ℚ)
* `Cup.stepArith : StepArith` (Steps 1-4 and 6 of the proof of Theorem 7.2: mixing weights and an integer
  pairing with near-uniform output, for near-uniform inputs with a common cup count)
* `Cup.stepTheorem (h) : 2008 ≤ h → (∀ v, 1000 ≤ v → v < h → GoodState v) → GoodState h` (Theorem 7.2)
* `Cup.goodState_all : ∀ v, 1000 ≤ v → GoodState v` (Corollary 7.3)
* `Cup.theoremA`, `Cup.root_solvable`, `Cup.root_solvable_iff`

## Feasibility of kernel evaluation (M4), measured

No `native_decide` anywhere. Wall-clock on this (shared, loaded) machine, one core each:

| What | Certificates | Time | Remark |
|---|---|---|---|
| direct solutions h = 1, 3..7 | 6 | 8 s | 254 moves for T_7 |
| shave certificates h = 7..130 | 123 | 4 min 5 s | after adding level witnesses; before that one h = 130 certificate alone took 75 s |
| base states | 86 | 4 min 11 s | |
| mix certificates h = 41..2020 | 2009 | 7 min 35 s | about 0.23 s each; integers up to about 500 bits |
| (N1)-(N7), r = 0..3 | 32 checks | about 2 min 15 s | exact rationals |
| T_2 closure | 401 positions | about 50 s | |
| chain + good base + main | | 22 s | |

So the whole explicit range 3 <= h <= 2020 was evaluated in the kernel; no extrapolation was needed.
The times above are from the first runs, with the machine under load from other jobs; the clean rebuild of all 46 files took 13 min 12 s in total. `build/` (the .olean files) is 340 MB.

## Differences from proof.md (all documented in the files)

1. `St K L X` says "every vertex of height > K still has exactly its own cup" instead of "the sequence uses only
   bottom vertices" (equivalent, equivalence not formalised and not needed).
2. Shave certificates carry per-level witnesses for `X_(L-1) - used_L` (checked, not trusted). The base
   populations `P_t` are recomputed in Lean rather than read from the JSON.
3. `MixCert.Valid` drops `x ≥ 1`, `t_c ≥ 1` and adds `4 ≤ h`, `L0 ≤ top` (see its docstring).
4. In the Step Theorem the top level is taken as `v0/2 + 4` for all residues (the text takes the largest level
   of a pair, at most `v0/2 + 4`); so the last condition of (N7) is checked but not needed. `N7_holds` is not used
   by the Lean proof at all: the level bookkeeping is done directly with `omega` in `Cup/StepThm.lean`.
5. Lemma 6.1 is proved by a different route (see above). (7.1) and the Neumann bound are proved by slightly
   different chains of inequalities with the same constants (`working notes (not included)`).
6. `WF` (m ≤ 6, edges distinct with ends in range, theta0 ≥ 0) is an extra kernel-checked hypothesis.
No step of proof.md was found to be wrong.

## What remains / gaps

* Human review of `faithfulness.md` against the sources. The MathOverflow page was not re-fetched; its text is
  quoted from the audit report.
* Non-root vertices (Theorem B for h = 4, 5, 6 and the open part of Conjecture 5.1): not formalised.
* The exact sets of solvable depths for T_1, T_3 ([C1]) are not formalised beyond the root.
* The Lean development was written in one session by one agent (with three sub-agents for Lemma 6.1, the
  arithmetic of the Step Theorem, and graph distance / T_2); the kernel checks the proofs, not the choice of
  definitions.

## Re-check

```
cd <repo>/cup-stacking-binary-trees/lean
./check_all.sh            # regenerates the data from ../certs, ../certs_state, ../mixc, ../asym.json and checks every file
./check_all.sh nogen      # same without regenerating
./mk.sh Cup/Main.lean     # only the final file (needs build/ from a previous run); prints the axioms below
./mk.sh work-main/Mut.lean  # mutation test: 7 corrupted certificates are rejected by the Lean checkers
(cd patched && python3 checker.py all 14 quiet)   # Step 0: patched Python checker
```

## `#print axioms` output (pasted from the clean rebuild, `work-main/check_all.log`)

```
'Cup.card_TV' depends on axioms: [propext, Classical.choice, Quot.sound]
'Cup.checkDirect_sound' depends on axioms: [propext, Classical.choice, Quot.sound]
'Cup.checkShave_sound' depends on axioms: [propext, Classical.choice, Quot.sound]
'Cup.checkState_sound' depends on axioms: [propext, Classical.choice, Quot.sound]
'Cup.good_base' depends on axioms: [propext, Classical.choice, Quot.sound]
'Cup.goodState_all' depends on axioms: [propext, Classical.choice, Quot.sound]
'Cup.IsState.mass' depends on axioms: [propext, Classical.choice, Quot.sound]
'Cup.IsState.shave' depends on axioms: [propext, Classical.choice, Quot.sound]
'Cup.mix_lemma' depends on axioms: [propext, Classical.choice, Quot.sound]
'Cup.mix_sound' depends on axioms: [propext, Classical.choice, Quot.sound]
'Cup.N1_holds' depends on axioms: [propext, Classical.choice, Quot.sound]
'Cup.N2_holds' depends on axioms: [propext, Classical.choice, Quot.sound]
'Cup.N3_holds' depends on axioms: [propext, Classical.choice, Quot.sound]
'Cup.N4_holds' depends on axioms: [propext, Classical.choice, Quot.sound]
'Cup.N5_holds' depends on axioms: [propext, Classical.choice, Quot.sound]
'Cup.N6_holds' depends on axioms: [propext, Classical.choice, Quot.sound]
'Cup.N7_holds' depends on axioms: [propext, Classical.choice, Quot.sound]
'Cup.not_solvable_two' depends on axioms: [propext, Classical.choice, Quot.sound]
'Cup.Reach.addAt' depends on axioms: [propext, Quot.sound]
'Cup.root_range' depends on axioms: [propext, Classical.choice, Quot.sound]
'Cup.root_solvable' depends on axioms: [propext, Classical.choice, Quot.sound]
'Cup.root_solvable_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
'Cup.rounding' depends on axioms: [propext, Classical.choice, Quot.sound]
'Cup.rounding_proof' depends on axioms: [propext, Classical.choice, Quot.sound]
'Cup.shaveRun_sound' depends on axioms: [propext, Classical.choice, Quot.sound]
'Cup.solvable_1' depends on axioms: [propext, Classical.choice, Quot.sound]
'Cup.solvable_3' depends on axioms: [propext, Classical.choice, Quot.sound]
'Cup.solvable_4' depends on axioms: [propext, Classical.choice, Quot.sound]
'Cup.solvable_5' depends on axioms: [propext, Classical.choice, Quot.sound]
'Cup.solvable_6' depends on axioms: [propext, Classical.choice, Quot.sound]
'Cup.solvable_7' depends on axioms: [propext, Classical.choice, Quot.sound]
'Cup.solvable_zero' depends on axioms: [propext, Quot.sound]
'Cup.stepArith_core' depends on axioms: [propext, Classical.choice, Quot.sound]
'Cup.stepArith' depends on axioms: [propext, Classical.choice, Quot.sound]
'Cup.step_theorem' depends on axioms: [propext, Classical.choice, Quot.sound]
'Cup.stepTheorem' depends on axioms: [propext, Classical.choice, Quot.sound]
'Cup.St.mix' depends on axioms: [propext, Classical.choice, Quot.sound]
'Cup.St.shave' depends on axioms: [propext, Classical.choice, Quot.sound]
'Cup.St.steps' depends on axioms: [propext, Classical.choice, Quot.sound]
'Cup.theoremA' depends on axioms: [propext, Classical.choice, Quot.sound]
'Cup.treeGraph_connected' depends on axioms: [propext, Classical.choice, Quot.sound]
'Cup.treeGraph_dist' depends on axioms: [propext, Classical.choice, Quot.sound]
'Cup.WF_holds' depends on axioms: [propext, Classical.choice, Quot.sound]
```

Clean rebuild (`rm -rf build && ./check_all.sh`): 46 files checked, real 13m11.678s, ended with `ALL FILES CHECKED`.
