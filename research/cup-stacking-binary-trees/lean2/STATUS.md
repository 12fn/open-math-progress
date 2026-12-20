# Verification status

**Proved for every vertex of every complete binary tree of height h ≥ 4.** The two unconditional conclusions are in [All.lean](All.lean).

```lean
theorem Cup.allTargets (h : ℕ) (s : Cup.V) (hh : 4 ≤ h) (hs : s.length ≤ h) :
    Cup.Solvable h s

theorem Cup.stackable (h : ℕ) (hh : 4 ≤ h) :
    Cup.Game.Stackable (Cup.treeGraph h)
```

The first statement uses the existing game's `Cup.Solvable`. The second quantifies over the vertices of a Mathlib graph, with jumps defined using graph distance and a final pile of `Nat.card` cups. See [faithfulness.md](faithfulness.md) for the definitions and proof comparison.

| Theorem | Scope |
|---|---|
| `Cup.bounded` | Every admissible target of depth ≤ 100 for h ≥ 4 |
| `Cup.finite_range` | All targets for 4 ≤ h ≤ 100 |
| `Cup.Large.bandTheorem` | Balanced four-layer band for every weight w ≥ 65,536 |
| `Cup.Large.export_all` | Empty-stem export at every height m ≥ level w for w ≥ 65,536 and every stem length l < c with m+c = w |
| `Cup.Large.improvedExport` | Empty-stem export whenever 5,400 ≤ m+c ≤ 4m and l < c |
| `Cup.middleExports` | Every `Z m 1 c` for 102 ≤ c < 725 and c ≤ m+2 |
| `Cup.deepExports` | Every `ZP m 1 c` for 725 ≤ c ≤ m+2 |
| `Cup.allExports` | Every `Z m 1 c` for 102 ≤ c ≤ m+2 |

The uniform construction follows grind3 with adjusted levels and a lower threshold. The finite proof checks a smaller selection of witnesses, with additional receiver plays on height-seven trees. It uses the original `Cup.theoremA` for root targets. There are no open cases or external arithmetic hypotheses. The related conditional lemmas in Finish and Reduction can also be instantiated using the proved exports.

## Clean rebuild

Run in `research/cup-stacking-binary-trees/lean2/`. The prebuilt Mathlib checkout and the Lean 4.33.1 toolchain are assumed. The command regenerates the certificates, builds the original Cup sources into a fresh local object tree and checks the entire proof and report. All generated data stay inside this directory.

```bash
export FC="$HOME/lean/formal-conjectures"
/usr/bin/time -v bash rebuild.sh >rebuild.log 2>&1
```

### Measured result

The [clean rebuild log](rebuild.log) records exit status **0** on 2026-12-19 using Lean 4.33.1, release build for aarch64 Linux, commit `819816b2e0a3bf405af45ae5c7af2491d8f5bee6`.

| Measurement from GNU time | Result |
|---|---|
| Wall time | **1 h 17 min 38 s** |
| Maximum resident set size | **12,822,656 KiB** (12.23 GiB) |
| Swaps | 0 |
| Original Cup modules rebuilt | 46 |
| Local Lean modules rebuilt | 177 |

This measures the single `bash rebuild.sh` command, including Python generation and the parent Cup build. The measured script checks modules sequentially with two Lean threads, or one for the primers. A separate development run overlapped part of the build. Both runs used the same five-CPU affinity. The log includes nonfatal linter suggestions about unused arguments, a variable name and tactic syntax.

The 43 axiom reports and two type queries below were reproduced from the fresh objects and matched the measured build output exactly. The two principal theorems each use precisely `propext`, `Classical.choice` and `Quot.sound`. The source inventory and 15 regression tests were rerun on the final version.

For just the axiom and type report after this build, run

```bash
export OBJ=rebuild
source env.sh
lean -j1 Main.lean
```

## Additional checks

The optional `python3 -B test_checks.py` passed three positive checks and twelve rejection tests by kernel reduction. The independent original command `python3 -B ../grind3/check.py` reported zero weight gaps, zero pending columns and PASS. See [README.md](README.md) for the inventory and rerun instructions.

## Main.lean output

```text
'Cup.bounded' depends on axioms: [propext, Classical.choice, Quot.sound]
'Cup.finite_range' depends on axioms: [propext, Classical.choice, Quot.sound]
'Cup.of_exports' depends on axioms: [propext, Classical.choice, Quot.sound]
'Cup.extendColumn' depends on axioms: [propext, Classical.choice, Quot.sound]
'Cup.Fast.fastZ_sound' depends on axioms: [propext, Classical.choice, Quot.sound]
'Cup.Fast.fastBand_sound' depends on axioms: [propext, Classical.choice, Quot.sound]
'Cup.Z.shave' depends on axioms: [propext, Classical.choice, Quot.sound]
'Cup.Z.split' depends on axioms: [propext, Classical.choice, Quot.sound]
'Cup.Pending.finish' depends on axioms: [propext, Classical.choice, Quot.sound]
'Cup.A.any' depends on axioms: [propext, Quot.sound]
'Cup.theoremA' depends on axioms: [propext, Classical.choice, Quot.sound]
'Cup.treeGraph_dist' depends on axioms: [propext, Classical.choice, Quot.sound]
'Cup.card_TV' depends on axioms: [propext, Classical.choice, Quot.sound]
'Cup.ZP.shave' depends on axioms: [propext, Classical.choice, Quot.sound]
'Cup.ZP.split' depends on axioms: [propext, Classical.choice, Quot.sound]
'Cup.upAll45' depends on axioms: [propext, Classical.choice, Quot.sound]
'Cup.upAll100' depends on axioms: [propext, Classical.choice, Quot.sound]
'Cup.Large.bandTheorem' depends on axioms: [propext, Classical.choice, Quot.sound]
'Cup.Large.export_all' depends on axioms: [propext, Classical.choice, Quot.sound]
'Cup.Large.exportTheorem' depends on axioms: [propext, Classical.choice, Quot.sound]
'Cup.Large.improvedExport' depends on axioms: [propext, Classical.choice, Quot.sound]
'Cup.Large.harvest' depends on axioms: [propext, Classical.choice, Quot.sound]
'Cup.Large.relay' depends on axioms: [propext, Classical.choice, Quot.sound]
'Cup.deep' depends on axioms: [propext, Classical.choice, Quot.sound]
'Cup.veryTall' depends on axioms: [propext, Classical.choice, Quot.sound]
'Cup.outside' depends on axioms: [propext, Classical.choice, Quot.sound]
'Cup.Rows.xRow' depends on axioms: [propext, Classical.choice, Quot.sound]
'Cup.Rows.bRow' depends on axioms: [propext, Classical.choice, Quot.sound]
'Cup.Rows.sRow' depends on axioms: [propext, Classical.choice, Quot.sound]
'Cup.Rows.bAll' depends on axioms: [propext, Classical.choice, Quot.sound]
'Cup.deepExports' depends on axioms: [propext, Classical.choice, Quot.sound]
'Cup.of_smallGap' depends on axioms: [propext, Classical.choice, Quot.sound]
'Cup.of_targets' depends on axioms: [propext, Classical.choice, Quot.sound]
'Cup.Rows.plate' depends on axioms: [propext, Classical.choice, Quot.sound]
'Cup.Rows.flexB' depends on axioms: [propext, Classical.choice, Quot.sound]
'Cup.Rows.flexS' depends on axioms: [propext, Classical.choice, Quot.sound]
'Cup.Rows.flexX' depends on axioms: [propext, Classical.choice, Quot.sound]
'Cup.middleExports' depends on axioms: [propext, Classical.choice, Quot.sound]
'Cup.smallGap' depends on axioms: [propext, Classical.choice, Quot.sound]
'Cup.allExports' depends on axioms: [propext, Classical.choice, Quot.sound]
'Cup.allTargets' depends on axioms: [propext, Classical.choice, Quot.sound]
'Cup.Solvable.graph' depends on axioms: [propext, Classical.choice, Quot.sound]
'Cup.stackable' depends on axioms: [propext, Classical.choice, Quot.sound]
Cup.allTargets (h : ℕ) (s : Cup.V) (hh : 4 ≤ h) (hs : List.length s ≤ h) : Cup.Solvable h s
Cup.stackable (h : ℕ) (hh : 4 ≤ h) : Cup.Game.Stackable (Cup.treeGraph h)
```
