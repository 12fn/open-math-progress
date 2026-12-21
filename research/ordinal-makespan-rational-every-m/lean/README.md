# Formal verification

Run from the project root with the local Mathlib installation.

```bash
export FC="$HOME/lean/formal-conjectures"
systemd-run --user --scope -q -p MemoryMax=8G taskset -c 0-3 bash lean/check.sh
```

The compiler is Lean 4.33.1. [build-base.sh](build-base.sh) uses the [supplied launcher](../base/lean/run.sh) and compiles the dependencies into this directory. No fixed-machine answer is imported. The unrestricted all-machine results are in namespace `OrdinalSched`.

## Statements to inspect

* [Stabilize.lean](Stabilize.lean) proves `stabilization`. For every positive m there exists N such that for all K at least N, `fluidRatio m K = ratio m`. These are the actual infima from [Fluid.lean](../base/lean/Fluid.lean) and [Ratio.lean](../base/lean/Ratio.lean).
* [Rational.lean](Rational.lean) proves `rational_ratio`. There exists a rational q with `ratio m = q`.
* [Exact.lean](Exact.lean) defines `PlanData m` with a rational bound, two lengths L and P, a word of type `Fin (L+P) → Fin m`, one cut per machine and rational slopes. Here L is the preperiod length. `PlanData.labels` indexes that word and repeats its final P letters. Both machine and rank indices are zero-based, while cuts count jobs.
* `PlanData.Checked` is the upper certificate. It checks positive period, cuts at or before L, nonnegative slopes, the local load inequalities on finite sets of packable tests, count bounds through L+P and the per-period increment bounds. `PlanData.sound` proves periodicity and competitiveness for every such certificate.
* `accepted_optimal` proves that adding the lower check `c.r ≤ fluidRatio m (c.L+c.P)` gives exact optimality. `exact_data` proves that such finite data always exist, with equality on the lower check. `optimal_periodic` gives the resulting optimal word. These statements verify the mathematical basis of the second search of [Section 5](../proof.md#5-an-exact-algorithm).

The formal proof uses classical choice and real infima. The connection to executable finite arithmetic is on paper. In particular the Lean finite sets are specified by equations, and the elimination algorithm for enumerating them, the rational finite minimization, the Python program and its running time are outside the kernel proof. The refinement for prescribed beginnings is proved on paper.

## Argument map

1. The [supplied job equivalence](../base/base/lean/Jobs.lean) connects `competitive` for all nonnegative sorted jobs, all comparison schedules and positive capacities to unit-bin tests. In the latter model an `Input` is a list of pairs (k,y), each contributing y to the first k jobs. Contributions may be repeated and unordered. A schedule records monotone integer counts with total k at every k, which the supplied `word` theorem realizes by a rank word.
2. [Bounds.lean](Bounds.lean) defines `Rate`, `LocalRate` and `topRate`. For any strictly larger slope than the infimum, `eventuallyBelow` bounds all sufficiently late counts using the supplied threshold packing. [Sparse.lean](Sparse.lean) uses linear dependence to shorten any list of jumps to length at most m+2, preserving the m comparison loads, the tested load and volume. This permits the formal gap argument to work without vertex theory.
3. [Gap.lean](Gap.lean) inducts on the number of jumps above a threshold. If the next interval contains a jump the number beyond it decreases. Otherwise the earlier tests and the large-rank inequality combine. `finiteTop` gives a finite horizon allowing no larger slope. [Deadline.lean](Deadline.lean) uses the first such horizon. If a later count exceeded the line, one could raise the local slope uniformly. For a tiny final job one uses the larger slope allowed one step earlier. Otherwise one appends equal jobs sized in proportion to the residual. This proof does not yet need a minimizing vertex.
4. [Envelope.lean](Envelope.lean) proves safety of each line by truncating the job list and finds lines covering any feasible word. [Strict.lean](Strict.lean) proves strict improvement by interpolating counts with a truncation when the total slope exceeds one. [Stabilize.lean](Stabilize.lean) uses the supplied diagonal and attainment theorems to exclude strict improvement at all finite horizons.
5. [Vertices.lean](Vertices.lean) proves finite vertex domination, moving in a direction preserving tight constraints until another becomes tight. [Tests.lean](Tests.lean) uses sorted job coordinates with offline bin inequalities. A rational linear projection fixing one preserves every active equation, so a vertex equals its rational projection. [Finite.lean](Finite.lean) relates the resulting finite test set to `LocalRate`.
6. [Rational.lean](Rational.lean) gives a separate rationality argument. Each maximal slope has the form (r−A)/D with A,D rational and D positive. If r were irrational, every finite maximum would be strictly below r. Then total slope equals one by coverage and strict improvement, forcing r to be rational. [Repeat.lean](Repeat.lean) finds comparable spare-count vectors by the well quasi order on finite products of natural numbers and verifies arbitrary repetition of a suitable block.

The build prints axiom reports. The named results use only `propext`, `Classical.choice` and `Quot.sound`.
