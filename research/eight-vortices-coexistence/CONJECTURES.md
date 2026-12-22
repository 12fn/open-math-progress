# Unproved patterns

**Nothing on this page is proved.** The evidence is numerical, including the search counts. The referee did not check these statements beyond one small experiment noted below. The commands assume NumPy 2.5.5 and SciPy 1.18.1, with one BLAS thread. Results near the points where stability changes may vary by platform. The names $`F`$, $`P`$, $`\mu_\star`$, $`H`$ and the two paths are those of the [README](README.md).

## 1. The lower of the two patterns is the best of all

**Conjecture.** For every $`F<\mu<P`$, the arrangements with the lowest energy $`H`$ among all those with momentum $`\mu`$ are, up to rotation about the vertical axis and relabelling, the lower of the two stable patterns constructed here. At $`\mu=\mu_\star`$ they are exactly these two.

**Evidence.** Run `OPENBLAS_NUM_THREADS=1 OMP_NUM_THREADS=1 python3 survey.py`. It minimizes $`H`$ over eight unit vectors with prescribed sum of heights. That is a larger set, because the horizontal momentum is left free. Each row has 64 random starts, with no mirror imposed. A run counts as a match if its energy agrees within $`10^{-8}`$ and its sorted heights and sorted pairwise distances agree within $`10^{-4}`$.

| $`\mu`$ | Twofold | Asymmetric | Other |
|---|---:|---:|---:|
| 3.052 | 30 | 34 | 0 |
| 3.060 | 21 | 43 | 0 |
| 3.073 | 19 | 45 | 0 |
| 3.074 | 17 | 47 | 0 |
| 3.090 | 19 | 45 | 0 |
| 3.120 | 4 | 60 | 0 |
| 3.125 | 0 | 62 | 2 |

The two unmatched runs at 3.125 ended about 0.00087452 above the better pattern and close in heights to the twofold one. Their energy agrees with that of the unstable asymmetric pattern, which at this momentum lies very close to the twofold one. A later search with 5,000 starts at the same momentum ended there 85 times, and found no third minimum. No run found a lower energy than the better of the two patterns. In a separate experiment by the referee, 60 random starts at 3.12 found only these two minima.

**Why this is not a proof.** Random starts can miss other minima. The rigorous part of this work covers only small regions around the two paths and says nothing about the rest of the configuration space.

## 2. The stable asymmetric path goes on

**Conjecture.** The stable asymmetric path continues beyond its certified end near $`\mu=3.1332`$ as a smooth family up to $`\mu=3.37`$. It stays a strict local minimum of energy, keeps its mirror plane, and keeps two vortices at separate heights and three pairs at equal heights.

**Evidence.** Run `OPENBLAS_NUM_THREADS=1 OMP_NUM_THREADS=1 python3 wider_search.py`. Searches at five fixed speeds gave patterns of this shape, each with a positive smallest eigenvalue in the numerical stability test.

| Speed $`\omega`$ | 1.94 | 1.95 | 1.96 | 2.00 | 2.10 |
|---|---|---|---|---|---|
| Momentum $`\mu`$ | 3.15117 | 3.16576 | 3.18020 | 3.23680 | 3.37216 |

A step at fixed momentum 3.20 gave speed about 1.97386 and smallest eigenvalue about 0.02116. Shapes and speeds vary smoothly in these samples into the proved range. A start point saved in the authors' public code (see [prior work](PRIOR_WORK.md)) may indicate that the asymmetric path eventually meets a twofold path again near $`\mu=4.08`$. We did not follow it that far.

**Why this is not a proof.** Separate searches can land on different paths, and samples cannot rule out a change of stability between them. The certified path was cut off once it covered the whole overlap.
