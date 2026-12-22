# What remains open?

## Larger arrays below the pitch threshold

For the mirror grid at 45°, what is the number of foldable assignments when the pitch is fixed strictly between 2 and 3 and the four margins are 2? In particular, what is the limiting growth rate per twist as both dimensions increase?

[Proposition 5](proof.md) answers the two-twist case. [Disjoint pairs](short-pitches.md) give an upper bound in every size. Imposing both rules of Proposition 5 at every link misses some folds on a 2 × 2 sheet and accepts some impossible assignments on a 1 × 3 strip.

## Two twists at other angles

Use the orientation and notation of [§7](proof.md). In pleat widths let $`k=\cot\theta\ge1`$, let all four margins be $`k+1`$, and set

```math
0<g=d-k-1<1,\qquad s=d-2=k-1+g.
```

Here $`s`$ is the folded center separation. The upward pleats U and V must have opposite signs by §5. Let H be the horizontal connecting pleat.

**Conjecture.** When $`s<1/k`$, at the end where the upward sign agrees with H, the downward sign must differ from H. Together with the opposite signs of U and V this suffices, giving 32 assignments. When $`s\ge1/k`$, opposite signs alone suffice, giving 64.

For $`k=1`$ only the 32 case occurs and [§7](proof.md) proves it. The distance $`1/k`$ is the reach of a corner triangle at the corridor entrance in §3. [A finite search](checks/explore.py) tested all 128 assignments at each of [27 rational parameter pairs](checks/explore.txt), including equality at interior transitions. All agree with the prediction. The general claim for $`k>1`$ remains conjectural.

## Which assumptions on lengths can be relaxed?

For the periodic pattern with one common parallelogram length there is no additional lower bound on that length at θ≤45° for square twists. Unequal gaps and longer outer arms are not covered and can fail.

Which unequal lengths still allow all assignments? For a given mixture of twist directions, can one improve on the uniform sufficient displacement in [Theorem 4](mixed.md)? The mirror examples show that a bound valid for every mixture cannot be lowered.
