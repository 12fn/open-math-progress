## 4. Eliminate the break size from the polynomial exponent

**Target.** For arbitrary inputs $n\ge1,k\ge2$, compute the entire [base table](../../grinds/genome-distances-every-break/README.md) $H_k^h(n,d)$ of signed adjacency matchings, all $h,d$ under the same move convention as #1, in $f(k)(n+1)^C$ bit operations for a computable function $f$ and a single explicit absolute $C$. This asks for the distance projection. Listing every residue vector would itself defeat the bound.

**Why it can work.** The [contraction method](../../grinds/genome-distances-every-break/proof.md) has just three auxiliary variables. Its $n^{O(k)}$ cost comes from retaining marks for each residue. The packing optimum has a definable graph in integer addition and order (Presburger arithmetic). Use that graph to filter an exponential generating function in a single total-count variable.

1. With $q=k-1$, let $s(b)$ be the maximum number of disjoint groups summing to 1 modulo $q$, including singletons. Encode feasibility by the bounded group types of §4 and maximality by infeasibility at $s+1$. Construct the rational series $R(X,z)=\sum_{b\ge0}X^b z^{s(b)}$ using [Woods](https://arxiv.org/abs/1211.0020). Count each vector once regardless of how many optimal packings it admits. For $q=1$ use all cycles.
2. Form
$$
 H(t;A,z)=\sum_b z^{s(b)}t^{|b|}\prod_r A_r^{b_r}/b_r! .
$$
Take the constant term of $R(X,z)\exp(t\sum_r A_r/X_r)$ in the $X_r$. Equivalently use a diagonal with a separate variable per residue and then a total-degree specialization. Derive a nonzero polynomial recurrence in the index of $t$ over $\mathbb Q(A,z)$ by [effective D-finite closure](https://arxiv.org/abs/2506.22011). All elimination and finitely many symbolic initial values must depend only on $k$. Test the pairing and floor laws at $q=3,4$ before larger moduli.
3. In [equation (7)](../../grinds/genome-distances-every-break/proof.md) substitute $A_r=\sum_{1\le j\le n,\ j\equiv r\bmod q}(x^j+y^j-2w^j)/(2j)$ and sum the first $n+1$ coefficients in $t$. Extract degree $n$ in the three auxiliary variables, apply $\lambda_n/(n-1)!$, then bin $s$ by $\lceil(n-s)/q\rceil$. Evaluate on a rational interpolation grid for $x,y,w,z$ in parallel. Degree $n^2$ suffices in each auxiliary variable. Handle recurrence singularities by starting beyond all index roots of a fixed nonzero coefficient of the leading polynomial. At a bad specialization perturb $(A,z)$ along a generic line and interpolate at zero. Choose a direction avoiding the top homogeneous forms for all remaining indices, e.g. by a bounded-degree Kronecker substitution depending only on $k$ and avoiding finitely many roots. Bound denominator growth by products of leading coefficients, including interpolation costs.

**Openness and value.** [Alexeev–Pologova–Alekseyev §4.3](https://arxiv.org/pdf/1503.05285#page=12) already give the full combinatorial inventory. The [duality algorithms](https://doi.org/10.1016/j.tcs.2008.01.013) solve the one-pair problem after preprocessing. I found no parameter-independent polynomial exponent for distance counts. The diagonal idea needs a uniform bit proof. Applying a closure theorem after substituting logarithmic series into an arbitrary D-finite function would be unjustified. The gain is a parameterized counting theorem, potentially reusable for other statistics of cycle types. Large preprocessing may make the base code faster in practice.

**Counts as success only if** one uniform algorithm with explicit absolute exponent accounts for constructing the recurrence, exceptional parameters, bit sizes, all chromosomes and exact integer output. A separate polynomial for every fixed $k$ repeats the base result.


## Notes for this run
- Paths of the form ../../grinds/genome-distances-every-break/ mean ./base/ here.
- A prior-work audit dated 21 December 2026 found the counts and special cases (k = 2, 3, 4; one chromosome) already published, but no public claim to a full table in f(k)(n+1)^C bit operations with one absolute C. Credit Alexeev, Pologova and Alekseyev (arXiv 1503.05285) for the inventory. Repeat only a short check.
- Memory limit for this run is 5 GB in total, which replaces the 8 GB in the general rules. At most 4 cores.
- Check any implementation against the base code on every (n, k, h, d) both can reach, including k > n.
