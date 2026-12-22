## 9. Are weighted Bernoullis extremal?

**Target.** For all $k\ge1$, prove or refute $r_k=\rho_k$, where $r_k$ permits any finite sequence of independent nonnegative integrable rewards in known fixed order with positive expected sum of the realized best $k$, and $\rho_k$ is as in #8. If true this gives the [single-root formula](../../grinds/prophet-one-poisson-all-k/README.md) for the full [ORdős 59](https://ordos-problems.github.io/problems/kunit-prophet-onl-off-adversarial.html) model. A negative answer would reveal a genuine role for mutually exclusive reward levels.

**Why it might extend.** [General laws §4](../../grinds/prophet-general-laws/proof.md) proves equality for $k\le3$. The [old warning](../../grinds/prophet-general-laws/base/base/ESCALATION.md) is real. Independent splitting at $(1,1/2,1/4,0)$ changes the fourth marginal from $1/4$ to $3/8$. The Poisson proof also found that statewise signs fail, then recovered them by averaging. The common object to try is the distribution of the rank of a uniform threshold.

1. Set $C=1/\rho_k$. In backwards row (8) let $a_{k+1}=0$, $`J_i(x)=\#\{j:a_j\ge x\}`$ before the insertion, with $x$ uniform on $(0,1)$. Then $\Pr(J_i=j)=a_j-a_{j+1}$. The updated rank law is a birth chain moving $j$ to $j+1$ with probability $q_j$ for $`j<k`$. Meanwhile the actual row exceeds level $x$ up to ties with probability $q_{J_i(x)}$. Derive the exact increment in $D-CA$ as
```math
\int_0^1 q_{J_i(x)}\Pr(N_i(x)<k)\,dx
-C\sum_{j<k}q_j(a_j-a_{j+1}),
```
where $N_i(x)$ counts already inserted ordinary offers at least $x$. The initial value is $1-C$. Preserve the floor label $q_k=1$.
2. Seek a telescoping upper bound using the Poisson continuation applied to the two copies. Decompose each ordered row into step vectors and pair neighboring transfers on fixed total-rank diagonals as in [§§4–5](../../grinds/prophet-one-poisson-all-k/proof.md). Test the needed monotonicity of $`\Pr(N_i(x)<k)`$ across rank intervals and the survival weights separately. The coupled offline count profile need not be determined by the rank distribution. Retain it until a valid domination inequality is proved.
3. In parallel try to break equality. [230 local searches](rows.log) inserted one arbitrary marginal row at all block boundaries for $k=4,5,6,8$, reoptimizing means with ten starts each. None beat the Poisson value by $10^{-9}$. Try two separated mixed rows and one inside a split block. Divide by capacity and insertion locations. Convert any strict candidate to rational rows, approximate Poissons by finite binomials, choose a finite terminal prize using (11), and compare exact rational values to the certified Bernoulli lower endpoint.

**Openness and value.** ORdős still marked the full question open when checked. [Type coverage, Theorem 1](https://arxiv.org/pdf/2205.00588#page=15) already optimizes the fixed-horizon problem, as the [prior review](../../novelty/prepub-fields48/NOVELTY.md) notes. The [removed Bernoulli/Poisson record](https://api.datacite.org/dois/10.5281/zenodo.24330777) remains a bibliographic uncertainty. The all-horizon reduction to a scalar root would be more consequential than a better discretization bound. The missing comparison is substantial, which explains the low T.

**Counts as success only if** there is an all-capacity proof or one rigorous strict separation with the same benchmark and order convention. A failed proof technique, a counterexample in a larger relaxation, or agreement at four slots is insufficient.

<a id="designs"></a>

