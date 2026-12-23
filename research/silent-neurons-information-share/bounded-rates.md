# When the spike probability is bounded

> **Status: written by an AI referee and checked by two more AI sessions. No human review.** The referee of [proof.md](proof.md) wrote this note. The AI session that built this page read it line by line, repaired step 4 (see the end) and tested it with its own program. The second AI referee, on our other machine, read the whole note with the repaired step and found it sound. Proved by hand, not in Lean. It is a routine calculation, and its tool is known: Theorem 6 of Sason and Verdú (2016) bounds the ratio of two f-divergences when the densities are bounded. We did not search the literature for this statement and do not claim that it is new.

**Setting.** As in proof.md: f(s) = P(spike | s), with mean ρ, not almost surely constant. Let m and M be the essential infimum and supremum of f, so 0 ≤ m < ρ < M ≤ 1. Let d(f‖ρ) = f ln(f/ρ) + (1−f) ln((1−f)/(1−ρ)), and for f ≠ ρ

r(f) = [ (1−f) ln((1−f)/(1−ρ)) + f − ρ ] / d(f‖ρ), r(ρ) = ρ.

**Claim.** r is continuous and strictly increasing on [0,1], and

**r(m) < share of silence < r(M).**

For given ρ, m and M both ends are the best possible.

Since r(0) = 1 + ρ/ln(1−ρ) and r(1) = (1−ρ)/ln(1/ρ), and r increases, this contains the bounds of proof.md. If the spike probability varies little around ρ, both ends are close to ρ, so silence carries a share close to ρ.

**Proof.** With a, b as in proof.md, a + b = d(f‖ρ), and r = a/(a+b) increases exactly when a/b does.

1. a, b, a′, b′ all vanish at ρ, and a″/b″ = f/(1−f) is strictly increasing. By the monotone form of l'Hôpital's rule, used twice on each side of ρ, a′/b′ and then a/b are strictly increasing on (0,ρ) and on (ρ,1). At ρ, a/b → ρ/(1−ρ) from both sides, which gives r(ρ) = ρ. The ends 0 and 1 follow by continuity.
2. share = ∫a dP / ∫(a+b) dP is the average of r(f) with weight d(f‖ρ) dP. This weight is zero only where f = ρ, and has positive total. So r(m) ≤ share ≤ r(M).
3. Equality on the left needs f ∈ {m, ρ} almost everywhere. With mean ρ this makes f constant, which is excluded. The right end is the same.
4. Sharpness on the left: take three stimuli with spike probabilities m, ρ + t and M, where t > 0 is small. Give the third the weight t². The mean is ρ if the first has the weight w = (t + t²(M−ρ−t))/(ρ+t−m), and the second has the rest, 1 − w − t². So w is of order t. The first stimulus contributes w·d(m‖ρ), of order t, to the total weight in step 2. The second contributes at most d(ρ+t‖ρ), of order t², and the third t²·d(M‖ρ). So the share tends to r(m) as t → 0. The right end is the same, with spike probabilities M, ρ − t and m. ∎

Step 1 also gives a second proof of the bounds in proof.md.

| ρ | m, M | lower limit r(m) | upper limit r(M) | without m and M |
|---|---|---|---|---|
| 0.2 | 0.10, 0.40 | 0.1637 | 0.2617 | 0.1037 to 0.4971 |
| 0.2 | 0.15, 0.25 | 0.1827 | 0.2162 | 0.1037 to 0.4971 |
| 0.05 | 0.02, 0.20 | 0.0386 | 0.0896 | 0.0252 to 0.3171 |

The numbers are rounded.

**The repair in step 4.** The first version used two stimuli, with spike probabilities m and ρ + t. This shows that no better bound holds for all f with values in [m, M]. But there the largest probability is ρ + t, not M. The third stimulus closes that gap.

**Tests.** [checks/own_check.py](checks/own_check.py) (page builder): r increases on 300 random grids, 5,000 random models lie inside the bounds, and the three-stimuli families approach both ends. [audit-opus/code/ref.py](audit-opus/code/ref.py) (referee): 1,500 grids, 8,000 models, and the two-stimuli families. The table is recomputed by the first program and by [ext.py](audit-opus/code/ext.py).
