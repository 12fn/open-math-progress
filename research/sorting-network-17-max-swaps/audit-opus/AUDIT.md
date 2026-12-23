# Adversarial audit: max swap count of Sort_LS_17_71_12 (Opus referee, 2026-12-19)

[Note added on 23 December 2026: `RESULT.md`, named below, is now `README.md`.]

## Verdict: SOUND

The claim holds: the fixed 17-wire, 71-comparator, depth-12 network has maximum swap count exactly 53 over all 17! inputs, and the stated witness attains it. I tried to break it and could not. My own exact computation reproduces 53 independently of the authors' certificate and checker.

## What I did (all scripts in this folder)

| Check | Method | Result |
|---|---|---|
| Parse network | `net.py` reads `sources/Sort_LS_17_71_12.json` directly (sha256 `c4e768f5…b59e` matches RESULT.md), asserts 17 wires, 71 pairs, all `a<b`, and computes ASAP depth | 71 comparators, depth 12. Layers agree with proof.md's table |
| Sorting network | `a.c`: all 2^17 binary inputs (0-1 principle) | 0 unsorted outputs |
| Witness | `a.c`: direct integer simulation of `14 7 11 16 3 12 9 5 1 13 10 6 2 15 8 4 0` (swap iff value at first endpoint > value at second) | 53 swaps |
| Exact max, route 1 | `a.c`: longest-path DP over all 2^17 subsets, edge weight `|F(S∪i) \ F(S)|` from my own binary simulation | 53. The DP maximiser (`16 7 15 11 5 12 9 6 1 13 14 4 3 10 8 2 0`) also gives 53 by direct simulation |
| Exact max, route 2 (independent of the threshold identity) | Same DP with the edge weight computed by a 3-class simulation: key of rank r at wire i, keys in S smaller, rest larger, counting swaps where the distinguished key is the smaller one | 53. 0 of the 1,114,112 edges disagree with route 1 |
| Threshold identity | 200,000 random permutations, direct swap count vs. sum of `w` along the chain | All equal |
| Their certificate | `potential.bin` compared to my exact longest-path values | Equal at all 131,072 subsets (it is exactly the DP table, so it is the tightest possible potential) |
| Attack: search for ≥54 | Simulated annealing (200 runs × 200k moves, direct simulation), all double transpositions of the witness, reversal | Best 53 (SA hits 53 repeatedly, never 54). Reversal 32. Random max 45 |
| Their Python checker | `check.py` under the 6 GB scope, `sha256sum -c SHA256SUMS` | Passes, all digests OK |
| Lean | Copied the six `.lean` files to `leanbuild/` and rebuilt against FC Mathlib (Lean 4.33.1, toolchain file matches FC) | All six compile. `Sort17.maximum` depends only on `[propext, Classical.choice, Quot.sound]` |
| Lean negative controls | `leanbuild/Audit.lean`: `valid sorter labels = false` and `swaps sorter witness = 54` | Both rejected by `decide +kernel` ("proved that the proposition … is false"), so the kernel is really evaluating and not passing vacuously. Also proved in Lean that "≤ 52 for all p" is false |

Why route 2 counts as an independent proof: every swap has a unique smaller key. Whether the key of rank r takes part in a swap as the smaller element depends only on which wires hold keys < r, which wire holds r, and the fact that all other keys are > r. Collapsing to three ordered classes commutes with min and max. So `swaps(p) = Σ_r c(S_r, pos(r))`, and the max over permutations equals the longest path in the subset lattice, which the DP computes exactly. This argument doesn't use the threshold identity, the authors' potential, or their checker.

## Line-by-line check of proof.md

- **Threshold identity (`swaps = Σ w(S_r,S_{r+1})`).** Correct. `x ↦ [x ≥ r]` is monotone, so it commutes with min and max at every stage. A comparator with pre-values (u at the first wire, v at the second) flags at threshold r iff `v < r ≤ u`. "Present at r+1, absent at r" iff `v = r < u`. So each swap is counted exactly once, at the rank of its smaller key. The proof correctly uses the one-sided difference `F(S∪i) \ F(S)`, not the difference of cardinalities.
- **Potential argument.** Correct: `P(∅)=0`, `P(I)=53`, and the edge inequalities telescope along any maximal chain.
- **Lean `sound`.** It uses a slightly different condition, all labels ≤ 53 plus edge inequalities, and gets `swaps ≤ readAt(full) ≤ 53`. That's valid and needs no `P(∅)=0` (they check `initial j` has bit 0 clear, so lane 0 is the empty set, and `tally 0 = 0`).
- **Lean statement faithfulness.** `swaps` charges 1 iff `(p g.2).val < (p g.1).val`, i.e. first endpoint greater, and applies `compareKeys` (min to g.1). This matches the claim. The theorem quantifies over all bijective `p : Fin 17 → Fin 17` and gives attainment with the witness. `sorter` in `Data17.lean` is checked equal to the JSON by `lean/audit.py`. I also eyeballed the list against the JSON: identical.

## Issues found

| # | Location | Severity | Issue |
|---|---|---|---|
| 1 | `lean/Result.lean` / theorem statement | Low (scope, not error) | Lean proves the swap bound for the comparator list but not that the list is a sorting network. The task's framing ("a sorting network") is checked only by Python (`check.py`) and by me (2^17 binary inputs). This doesn't matter for the max-swap claim, which RESULT.md correctly says does not depend on sorting. |
| 2 | `lean/run`, RESULT.md "built Mathlib under the specified FC checkout" | Cosmetic | `$FC/.lake/build/lib/lean` doesn't exist on this machine. Only `$FC/.lake/packages/*` is built. The extra LEAN_PATH entry is harmless and the build works, but the reproduction note is slightly inaccurate. |
| 3 | `lean/check` | Cosmetic | It writes `.olean` files into `lean/` itself, so running the documented check dirties the result folder. I rebuilt in a copy instead. |
| 4 | Provenance | Low | Connecting `Data17.sorter` to "Dobbelaere row N17L71D12" relies on the pinned JSON plus `row.html`. I verified only the local JSON, with no network access. The mathematical result is tied to the explicit list in proof.md, which is unambiguous. |

None of these affects correctness. No sorry, native_decide, custom axioms, `implemented_by`/`extern`, or kernel-skipping options anywhere in the Lean sources.

## Files

- `net.py`: parses the JSON and emits `net.h`
- `a.c` → `a`: binary sort check, witness, two exact DPs, identity test, comparison with `potential.bin`, SA and structured attacks. Output in `a.out`
- `leanbuild/`: rebuilt copy of the Lean development, `build.sh`, `build.log`, `Audit.lean` (negative controls), `audit_lean.log`
