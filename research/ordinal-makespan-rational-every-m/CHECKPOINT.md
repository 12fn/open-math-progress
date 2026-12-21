# 2026-12-21 checkpoint

**DONE. General success rule met.** No previous checkpoint was present. The proof is complete at all positive machine counts, including six. The precise result is in [README.md](README.md), the self-contained mathematics in [proof.md](proof.md), and the scope of the prior-work check in PRIOR.md (unpublished note). OpenAlex returned 429 on fresh citing queries, so I used the supplied previous day's screening for those citations.

## What worked

1. The interval argument in Section 3 attains each machine's asymptotic upper bound by a partial finite test. Tiny equal insertions with another residual charge turn that equality into a count bound at every subsequent rank. The matching upper argument uses truncation of the actual packing.
2. If there were strict residual bounds below the optimum at every horizon, a diagonal word would have total limiting slope greater than one and a strict guarantee at each finite cut. Interpolating the count bounds with truncated counts would strictly improve the optimum. Thus the residual lower bound stabilizes.
3. Section 5 gives two terminating rational searches. [exact.py](exact.py) implements the first one. The second searches directly for a prefix and repeatable block. Both rely on finite lower and upper certificates. An arbitrary prescribed prefix is allowed in the paper and Python.
4. [Lean](lean/README.md) verifies the unrestricted stabilization, rationality and periodic witness theorems in the supplied job model. In [Exact.lean](lean/Exact.lean), `exact_data` proves existence and `accepted_optimal` proves soundness at a matching lower bound. The proof of computability by finite enumeration is on paper. No claim is made that Lean verifies the Python code.

## Obstacles and discarded approaches

* Equal consecutive horizon bounds do not certify completion. An independent infinite upper test is still required.
* A first attempt considered taking limits of packings with escaping ranks. If residual capacity tends to zero, a vanishing absolute load error gives no bound on the quotient. The gap argument avoids this issue entirely, including in the Lean proof using at most m+2 jumps.
* A tight finite lower test for one optimal word alone would not exclude better finite prefixes of other words. The strict improvement and diagonal arguments address the whole prefix tree.
* Lean avoids requiring vertex attainment before deriving the exact count bound. At the first horizon with maximal slope, a hypothetical excess count would allow a uniform slope increase, using the preceding horizon when the last job is too small to append the desired jobs.

## Verification and remaining scope

From the root, run

```bash
export FC="$HOME/lean/formal-conjectures"
systemd-run --user --scope -q -p MemoryMax=8G taskset -c 0-3 bash check.sh
```

A clean build passed on Lean 4.33.1. All reported axiom dependencies are among `propext`, `Classical.choice`, `Quot.sound`. The script reproduced eight examples exactly. The independent determinant verifier passed them and rejected seven deliberate mutations. The compiled objects were removed after checking. The source tree is sufficient to rerun the build.

No mathematical step remains for the general target. For external review, first compare [Section 5](proof.md#5-an-exact-algorithm) with [the formal theorem](lean/Exact.lean), then review the finite enumeration and the optional prescribed-prefix refinement. The approach has no practical runtime bound. Computing the separate numerical six-machine example would be a further application, not needed for this success rule. No such numerical claim was made.
