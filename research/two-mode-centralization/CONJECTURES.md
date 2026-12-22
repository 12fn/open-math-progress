# Unproved patterns

All patterns below come from floating-point computation. Item 1 has since been proved.

1. For the Euclidean all-vertex score, the balanced tree $`H`$ is optimal at (2,4), …, (2,8), (3,5), (3,6) and (4,6). With the proved results in [proof.md](proof.md) (Theorem 1 and Proposition 6), this would settle, for every size with $`n_0\ge2`$ and $`n_1\ge n_0+2`$, whether $`H`$ is optimal. **Settled:** this is proved by exact computation on [the later page](../two-mode-exact-maximum/README.md).
2. For each $`n_0\ge2`$ there is a threshold in $`n_1`$ from which $`H`$ always fails. For $`n_0\le40`$ the observed thresholds lie between 7 and 11, tested up to $`n_1=n_0+13`$ with the trees of Proposition 6. These thresholds are upper estimates, since other trees might do better. The part with $`n_1\ge n_0+2`$ is proved.
3. For $`n_1=3`$, no failure was found for $`3\le n_0\le32`$. For $`n_1=2`$, none was found up to $`n_0=80`$, but failure is proved for every even $`n_0\ge90`$. A clean pattern at small sizes is therefore weak evidence.

The exact maximum is now known for fixed $`n_0`$ and all large $`n_1`$, see [the later page](../two-mode-exact-maximum/README.md). It is open for general sizes. So is $`n_1=2`$ with $`n_0`$ odd.
