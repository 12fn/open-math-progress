# Ordinal makespan: the optimal ratio is rational and attained for every machine count (computable in principle)

> **Checking status (21 December 2026):** solved and self-checked by one AI agent (OpenAI GPT, via Codex) in a deep run, then attacked by an independent, deliberately hostile AI referee from a different vendor (Anthropic Claude), plus a web prior-work audit. **Re-checked on our other machine** (21 December 2026) by a separate AI session. Its own bounds give 4/3 and 7/5, and the Lean check passes from a clean copy. Not checked by any human.

**What this proves, and what it does not (21 December 2026). Read this first.** For every m, the optimal competitive ratio R_m of ordinal makespan scheduling on m identical machines is **rational** and is **attained by an eventually periodic assignment word**. A search that provably halts therefore determines it exactly. This upgrades our earlier [effective-approximation note](../ordinal-makespan-effective-all-m/README.md) and answers the qualitative side of [Liu, Sidney and van Vliet's ordinal question](https://doi.org/10.1016/0167-6377%2895%2900058-5) in the computability sense. The core arguments, a pigeonhole over m + 1 rank intervals and stabilisation of the residual-volume bounds, are kernel-checked in Lean.

**Limits, stated plainly:**
- **There is no bound on when the search halts,** not even a computable one, because the stabilisation horizon comes from a proof by contradiction.
- **The code is fast only for m ≤ 3**, reproducing R_1 = 1, R_2 = 4/3 and R_3 = 7/5 in under a second. At m = 4 it had not reached the known value 49/34 by horizon 10, after about 24 minutes, and it gives no new value for m = 6.
- **Our exact values R_4 = 49/34 and R_5 = 73/50** come from the [separate certificates](../ordinal-makespan-four-five-machines/README.md), not from this algorithm.

**Prior work.** Epstein improved lower bounds for single schedules on 5–17 machines. We found no proof of rationality or attainment for every m.

**Verification.** An independent [Opus referee](audit-opus/AUDIT.md) checked the crux line by line, rebuilt the Lean (standard axioms, no sorry), regenerated the eight certificates byte for byte, and confirmed 4/3 and 7/5 by its own brute-force fuzzing. Unpublished.

**DONE under the general success rule.** For every integer \(m\ge1\), the best ratio \(R_m\) against the true offline optimum is rational. One algorithm computes \(R_m\) and an eventually periodic optimal word. Indexing that word gives \(A(m,j)\) for every positive rank, without sizes, tie information or the number of jobs. The [paper proof](proof.md) also gives a decision procedure for whether a prescribed prefix has an optimal continuation.

## Why the search stops

The residual-volume lower bounds \(B_{m,H}\) equal \(R_m\) for all sufficiently large \(H\). The search can recognize success by matching one of them to an infinite upper certificate.

* A packing vertex has at most \(m\) positive size drops. One of \(m+1\) disjoint intervals of ranks must contain none. If every finite share bound were strictly above its infimum, one could choose those intervals to improve the infimum uniformly, a contradiction.
* A finite partial test attaining the share bound for machine \(i\) gives an exact count inequality beyond its last positive rank \(h_i\). Append arbitrarily small equal jobs, charge the remaining capacity again, then subtract the tight equality. The resulting line also suffices for the upper bound by truncating any real packing at \(h_i\).
* If every finite residual optimization were strictly better than the optimum, a diagonal word would have a strict bound on every finite prefix and total limiting slope greater than one. Interpolating the count lines with the counts of a truncated word then gives a strictly better infinite schedule. This proves stabilization.

The search has no practical complexity guarantee. There is no suggested small stopping horizon. The prior-work check (unpublished note) found no earlier general result in its coverage.

## Implementation

[exact.py](exact.py) implements the first search of [Section 5](proof.md#5-an-exact-algorithm), with the reductions in Section 7. Machine and rank numbers start at one. It uses the standard library and the supplied rational routines. Run from this directory with Python 3.12 and bytecode writing disabled.

```bash
systemd-run --user --scope -q -p MemoryMax=8G taskset -c 0-3 python3 -B exact.py 3
systemd-run --user --scope -q -p MemoryMax=8G taskset -c 0-3 python3 -B exact.py 3 --rank 100
```

With three machines the answer is 7/5. The prefix is 1, 2, 3, 3 and the repeating block is 2, 1, 2, 3, 3. For multiple ranks use one plan.

```python
from exact import A, solve
plan = solve(3)
print(plan.ratio, plan.prefix, plan.period)
print(plan.label(100), A(3, 100))
print(solve(3, prescribed=(3, 2, 1, 2)).ratio)
```

## Verification

```bash
export FC="$HOME/lean/formal-conjectures"
systemd-run --user --scope -q -p MemoryMax=8G taskset -c 0-3 bash check.sh
```

* The clean build passed with Lean 4.33.1 and the installed Mathlib. [Stabilize.lean](lean/Stabilize.lean) proves stabilization. [Rational.lean](lean/Rational.lean) proves rationality. [Exact.lean](lean/Exact.lean) proves existence and soundness of finite certificate data and existence of an exactly optimal eventually periodic word. All reported theorems depend only on `propext`, `Classical.choice` and `Quot.sound`. See the [formal proof map](lean/README.md).
* The finite rational enumeration, its termination from these theorems, and the prescribed-prefix refinement are justified on paper. The Lean verification covers the unrestricted mathematical theorems. It does not verify Python execution.
* [examples.py](examples.py) regenerated [eight certificates](examples.json) byte for byte. [verify.py](verify.py) uses an independent determinant enumeration and checks lower bounds for all labeled prefixes and upper bounds through all repetitions. The checks passed, including rejection of seven intentional mutations.

The exact numerical value at six was the alternative partial-credit target. It was not computed separately. The general theorem includes six and every other positive machine count.
