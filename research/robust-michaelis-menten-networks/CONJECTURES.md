# Which noise parameters are possible at fixed size?

Fix the number $`n`$ of reachable enzyme states in the [model](proof.md#1-setting-and-main-results). Require the mean and noise laws for every choice of rates, with $`A,B>0`$. At a chosen assignment write $`t=1/x`$ and

```math
 \operatorname{Var}(T)=\frac{A^2}{N_S}+
 \frac{2\alpha AB}{N_LN_S}t+\frac{B^2}{N_L}t^2 .
```

**Which triples $`(N_L,N_S,\alpha)`$ can occur at this size?** Ask separately for one starting state and for a fixed random start.

[Section 8](proof.md#8-coefficient-bounds-and-their-sharp-range) gives necessary bounds. In particular $`N_L\le d`$ and $`N_S\le n-d`$, where $`d`$ is the common tree count of substrate edges. The two equalities can hold together.

If size is unrestricted, all positive endpoint pairs are possible. For one start the exact range is

```math
 \alpha>-\min\{N_LN_S,\sqrt{N_LN_S}\}.
```

Allowing a random start adds equality at $`-N_LN_S`$ exactly when $`N_LN_S<1`$. The construction can use many stages. It leaves the fixed-size question open. No conjecture about this range is needed for the graph tests.
