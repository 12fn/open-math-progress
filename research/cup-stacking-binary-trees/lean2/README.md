# Complete binary trees, all cup-stacking targets

> **Large files:** some generated or very large files are not in this repository. See [LARGE-FILES.md](LARGE-FILES.md) for what was left out, how to regenerate it, and SHA-256 hashes.


> **Verification and prior work (20 December 2026).** `Cup.allTargets` and `Cup.stackable` (every vertex of the complete binary tree of height h ≥ 4 is a solvable target) were rebuilt from clean on two machines by two agents. On the second machine all 223 modules were regenerated, every regenerated file matched the shipped one, the theorems depend only on `propext`, `Classical.choice` and `Quot.sound`, and the definitions were read against [faithfulness.md](faithfulness.md). **Prior work:** the root case for every height was proved by [Chihiro-g on Left to Solve](https://lefttosolve.com/p/mo-370694) (28 November 2026), and every target at heights 4 and 5, plus a reduction for suitable subtrees, by [FlareZ123/sniper](https://github.com/FlareZ123/sniper/tree/529da0e777df702c566ee2ff344373ab4b16b094/problems/frog-full-binary-all-target) (12 December 2026). New here: all nonroot targets at every height ≥ 6, and a single Lean proof of the whole statement. Fay–Hurlbert–Tennant's printed Conjecture 30 (all h ≥ 1) fails at h = 2, 3. Unpublished; no human mathematician has checked it.


[All.lean](All.lean) gives the path theorem `Cup.allTargets` and the graph theorem `Cup.stackable`. [GraphGame.lean](GraphGame.lean) states the game on a Mathlib graph. The path game comes directly from [the root project](../lean/Cup/Defs.lean).

* [STATUS.md](STATUS.md) contains the clean build command, measurements and axiom reports.
* [faithfulness.md](faithfulness.md) compares both theorem statements to the game and explains the proof.
* [NOTES.md](NOTES.md) records the development in UTC.
* [CONJECTURES.md](CONJECTURES.md) records any outstanding conjectures.

## Build from the supplied files

Run from `research/cup-stacking-binary-trees/lean2/` with the installed Lean 4.33.1 toolchain and built Mathlib checkout.

```bash
export FC="$HOME/lean/formal-conjectures"
/usr/bin/time -v bash rebuild.sh >rebuild.log 2>&1
tail -70 rebuild.log
```

The script clears old Lean objects in `lean2/rebuild/`, regenerates the tables, compiles the original Cup modules from their source files and checks this project in dependency order. It exits on the first unsuccessful command. The proof modules are compiled one at a time. The scripts pin the process tree to CPUs 0–4 in the supplied environment. The final step checks [Main.lean](Main.lean). After a successful build, the report alone can be reproduced with

```bash
export OBJ=rebuild
source env.sh
lean -j1 Main.lean
```

The only prebuilt Lean dependencies needed are those of the installed Lean and Mathlib environment. The generators use Python 3 and local files. There is no network or package installation step.

## Proof map

Start with `Cup.of_exports` in [Closure.lean](Closure.lean). A uniform solution through depth D and one export for each m,c with D+2 ≤ c ≤ m+2 suffice. Here D is 100. Columns.lean (written by [gen.py](gen.py), not stored here) supplies the depth part. The export part is split at 725 and 2,701. [Reduction.lean](Reduction.lean) supplies the last two ranges. [All.lean](All.lean) uses the verified low columns to discharge the first one. There is no separate premise covering leaves.

For an example of a generated proof, start with `lowCol102` in LowTable0.lean (written by [low_close.py](low_close.py), not stored here). Follow its four arguments back through the named shaving steps to direct plays. A typical later column starts with a single export and reaches the four residue classes by using a few seven-layer bands among the four-layer bands. The lemmas `Rows.span` and `Rows.climb` handle arbitrarily long runs of four-layer steps within their intervals. The infinite extension uses `shortBands` and induction.

### Generated inputs

| Programs | Main outputs | Use |
|---|---|---|
| `gen.py`, `bank_gen.py` | SmallData, BankData, Chains, Tall, Columns | Concrete plays, older bands and mixed states, small target descents |
| `primers.py`, `upper.py` | Primer, UpperData, Upper, ExtraUpperData, ExtraUpper | Counts of donor stacks and exports for every required stem length |
| `choose.py`, `row_data.py`, `close_rows.py` | ReserveData, Ingredients, RecordData, BTable, XTable | Explicit allocations and closures for c from 725 to 2,700 |
| `lowplan.py`, `low_data.py`, `low_close.py` | TileData, Sources, FlexData, ShortData, LTable, LowTable | More general receiver loads and closures for c from 102 to 724 |

The file lists specify the partitions of the larger modules. `chosen.json` and `selected.json` are regenerated search results. The Lean source contains the witnesses and proofs. Lean imports no JSON or Python objects. Earlier witnesses are read from the sibling projects, including `../lean/gen/state_index.json`, `../grind3/bank/` and `../grind3/wide/`. The parent commit cited for the root and allv2 work is given in [faithfulness.md](faithfulness.md).

### Additional small witnesses

The files under `local/` are inputs to the generators. Keep them for an exact rebuild. The following optional search programs explain how the additional plays were found. Their random choices and time limits play no role in checking the proof.

* `synth.py` adapts the grind3 search to write under `local/`. The additional donor weights are 61, 62, 73 and 74. The two additional upper levels are 31 and 37.
* `tiny.py` and `tinyupper.py` produce donors and upper plays for low levels. The search in `flexible.py` chooses a layout from the available levels and checks packet availability. `stretch.py` uses the exact slot and pair bounds for the arithmetic packing search.
* `kind.py` describes receiver profiles on the bottom four levels of a height-seven tree. For a chosen number of stacks, start with nearly equal shares of 240 cups. Assign some stacks to height one and the rest to leaves. A small transfer between the two classes adjusts the mass modulo the donor group size. `plates.py` searches for plays realizing those profiles. `Plates.lean` replays them.
* `blocks.py` and `special.py` print the short plays used in Groups and Extra. These plays are already included in those modules.

The original [grind3 proof](../grind3/proof.md) and the [Astra](../grind3/audit-astra/AUDIT.md) and [Opus](../grind3/audit-opus/AUDIT.md) audits explain the underlying argument. Both audits discuss fractional counts in external verifiers. The corresponding checked inputs here are natural numbers. Each aggregate row supplies explicit packet assignments with exact multiplicities. No proof depends on accepting a Python assertion.

## Optional cross-checks

With `OBJ=rebuild` exported and `env.sh` sourced after a clean build, run

```bash
python3 -B count_sources.py
python3 -B test_checks.py
python3 -B ../grind3/check.py
```

The first command inventories the local imports, named intervals and record types. The second sends small tests to Lean. The kernel checks three examples that should pass and twelve that should fail, including a wrong export distance, missing moves, a change of leaf loads that preserves total mass, the wrong height for a stack, an incorrect number of packets and an out-of-range vector size. The third command independently checks the original computer-assisted proof on its own tables. None of these diagnostics is a premise of the main theorem.
