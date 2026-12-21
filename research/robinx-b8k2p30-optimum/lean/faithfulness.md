# What B8.optimum means

With the project root as working directory, run `FC=~/lean/formal-conjectures lean/verify`, then `lean/run lean/Mutations.lean`. The wrapper selects the toolchain from FC and uses Lean 4.33.1 with the local Mathlib environment available. Only Lean's standard library is needed. All paths for work products are relative to this project.

[Result.lean](Result.lean) proves, in namespace `B8`,

```lean
theorem optimum :
    (∃ r g, valid r g ∧ score r g = 10) ∧
    (∀ r g, valid r g → 10 ≤ score r g)
```

The definitions are in [Model.lean](Model.lean). The reference for the rules is the [soft instance](https://robinxval.ugent.be/validator/Repository/SoftConstraintOptimization/Instances/B8K2P30.xml), interpreted by the [RobinX format paper](https://biblio.ugent.be/publication/8623970/file/8624025.pdf), §§3.1–3.3. The earlier Nurmi et al. benchmark uses a different objective. The mapping from the external sources to the model is a human argument. The optional `python3 audit.py` checks the data, including the eight literal mask pairs below, against the live instance.

## Feasible schedules in both directions

* `Rows` has one natural number per team. The bit of weight \(2^s\) represents a home game in slot \(s\). The 14 numbers in `order` are exactly those powers for slots 5, 11, 4, 7, 10, 13, 0, 1, 12, 6, 2, 3, 9, 8. This enumeration order has no role in measuring succession or gaps. `rebuild order m = m` excludes higher bits. `pop` sums the 14 binary digits by division and remainder.
* `rowOK` enforces seven home dates and both CA1 masks. The home mask is the sum of the weights of slots where CA1 forbids away. The away mask is the corresponding sum where CA1 forbids home. `allowed` checks that the chosen role is never forbidden. These are the exact parameters to `rowOK` in `patterns`.

|Team|Home mask|Away mask|
|---:|---:|---:|
|0|128|2080|
|1|8192|64|
|2|0|160|
|3|584|1044|
|4|8200|2688|
|5|0|4114|
|6|4112|1064|
|7|16|2082|

* `patterns` also requires four home teams per slot. `pairs` enumerates the 28 unordered pairs once, with smaller ID first. `Calendar` returns two dates per pair, first for the smaller ID hosting and second for the larger hosting. Only entries indexed by `pairs` matter. `Rows.get` is used only at IDs 0–7 in the schedule tests.
* `datesFor` restricts each game to a slot from 0 to 13 with the stated home and away roles. The two dates in one pair are necessarily different because their role requirements are opposite. For different pairs sharing a team, `apart` checks all four cross-inequalities between their dates. The second conjunct of `valid` enforces these requirements.
* Every legal XML schedule yields these two objects. It has 14 games per team (seven home), one appearance per team and four hosts in every slot by compactness. Conversely, take any objects satisfying `valid` and emit the two directed matches at the given dates for each pair. Each team has 14 appearances at distinct dates among 14 slots, so every team plays once in each slot. Thus the stored roles really occur. All 30 place constraints hold. There are no additional games or phase conditions.

## Objective

`repeats m` takes the low 13 bits of the exclusive-or of the mask and its one-bit right shift, then complements exactly those bits using 8191. Its bit \(s\) is one iff the roles at \(s,s+1\) agree, for \(0\le s<13\). This counts both home and away breaks, excluding wraparound. The intersection with its own right shift flags the constant triples, with one flag per starting slot. `breaks` and `triples` count these flags. `total` adds over all eight teams.

`score` uses truncated natural subtraction for the global BR2 excess over six, adds the two CA3 costs together via `triples`, and includes `sep`. In `deficit`, the sum of the two truncated differences is the absolute difference. Subtracting this from four with truncation implements three required intervening slots. All weights are one. `budget` proves that any improving schedule spends at most 15 on `total r price + sep g pairs`.

## Coverage and trusted base

1. [Game.lean](Game.lean) interprets a tree hint. A valid completion supplies one pair of dates among those tested, compatible with all previous choices. Removing its pair subtracts exactly its deficit by `sep_cons`. The fuel and missing-child cases fail closed. The induction in `sound` proves that a successful refutation is incompatible with that completion.
2. [Scan.lean](Scan.lean) builds a binary tree for each team's word. A terminal has price equal to the word price with seven homes, or 16 otherwise. Disallowed branches are given 16. Each internal label is the lesser child label. `built` proves that a permitted row follows a path whose labels never exceed its price and whose terminal payload is the row. `pass` justifies one decision with both the outstanding home count and the price bound.
3. [Sound.lean](Sound.lean) proves `checkAll` by induction over columns. In one column each chosen child replaces its parent in the sum of eight labels. The remaining required host count is the sum of the remaining bits of the actual schedule. At the end the eight payloads give the schedule's exact rows and enough budget remains for its dates. `lower` derives the extra forced home assignments at slot 5 and dispatches by four bits, for (team,slot) equal to (0,8), (2,0), (5,3), (6,6).
4. [prepare.py](prepare.py) translates the preorder hints into functions. Even a key collision, a missing matrix or a wrong choice of hint would still require the kernel to check the actual pair split on the actual rows. The Lean scan allows identical rows, so a simple fallback tries to refute those using a single pair. There is no assumption about what the fallback will catch. Each of the sixteen `Case*.lean` files proves its own `launch` equation with `decide +kernel`. [Upper.lean](Upper.lean) checks an explicit calendar by the same mechanism. Neither the translator nor the C++ search is part of the logical argument.
5. `#print axioms B8.optimum` reported only `propext`, `Classical.choice`, and `Quot.sound`. [Mutations.lean](Mutations.lean) uses kernel reduction to show rejection of a calendar with a duplicated date and of a book missing one reachable proof. The kernel checks the mathematical objects. XML parsing, file correspondence and interpretation of the published rules remain outside Lean and can be checked separately with the Python verifier, the audit and the table above.
