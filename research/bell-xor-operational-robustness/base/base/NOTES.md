# Search and verification notes

## Discovery

The key observation is that a free phase used to extract an absolute value can itself become a real unit vector in the same form as the other four. The coefficient $(-1)^{|x|/2}$ is permutation invariant on the even strings. Choosing a different omitted bit then explains the proposed equalities before computing any optimum. This argument works with $n+1$ slots for any number $n$ of sites by the same Walsh expansion. The explicit enumeration and exact extrema here cover $n=4$.

* [groups.py](groups.py) constructs orbits directly, searches for symmetric blocks, and finds signed maps. A seed convenient for estimation can differ from the one with the largest block.
* [explore.py](explore.py) updates one vector at a time by normalizing the partial contraction, starting from random unit vectors. Fixing slot 0 to $(1,0)$ in an exploratory run for 301 made its otherwise variable-looking optima particularly simple. Recognizing the tangent ratios gave a direct algebraic witness. Multiple starts alone give no upper bound.
* I piloted the Gram approach on 27, 300, 301 and 857. Group off-diagonal entries of the two real parity blocks by equal monomial. [gram.py](gram.py) distributes each required sum equally. This particular choice violates positivity in all four pilots. Positivity of a different distribution is sufficient.
* [search.py](search.py) applies the Douglas–Rachford iteration. Project onto the coefficient constraints by shifting each group to the desired mean. Reflect through that projection, approximate the positive semidefinite projection by Jacobi rotations and clipping negative eigenvalues, then add the difference between the two projections to the iterate. In [kernels.py](kernels.py), row reduction and continued fractions suggest rational bases for the nullspaces.
* [generate.py](generate.py) imposes the guessed kernels and required coefficients by rational linear equations. Rounding the remaining free variables on small denominator grids and testing positivity yielded the 12 stored certificates. A guessed kernel need not be correct for this approach to be sound, since the final matrix need only pass the independent identity and positivity tests. The ranks in proof.md refer to the final rational matrices. Slow progress for 24 in this search gave no infeasibility result. Seed 129 made the entire family elementary.
* In [values.py](values.py), to find a value polynomial at a root of $f$, reduce $A^i B^{d-i}$ modulo $f$ for $0\le i\le d=\deg f$ and find a rational linear dependence. The first stationary equation for 281 included $y^2+3$ and a factor $y^2-2y-1$ outside the admissible interval. Keeping extraneous factors unnecessarily inflated the value equation. The quadratic in the final proof suffices. The derivative test for the three triple-and-pair forms can also give false candidates after squaring. The comparison retains them using the original objective and checks signs separately at the winner.
* The proof bypasses phase-box subdivision. All upper arguments are global identities or real-variable reductions on closed sets. Tangents only encode specific witnesses and play no role in excluding boundary points.

## Replay

Tested with Python 3.12.3. [run.sh](run.sh) uses the requested user systemd scope, MemoryMax=8G and taskset on CPUs 0–3. The scripts are single-process, use only the standard library and need no network. The proof checker is the only required verification command. If the wrapper is unavailable the underlying command is plain Python with assertions enabled.

~~~sh
./run.sh python -B check.py
./run.sh python -B crosscheck.py
./run.sh python -B mutate.py
./run.sh python -B strategy.py
./run.sh python -B generate.py --check
./run.sh python -B base/check.py base/certificates.json
~~~

All commands passed in this session. The optional generator in check mode reconstructs the Gram matrices and maps in memory. Without the flag it rewrites grams.json. The frozen matrices are authoritative for verification. The floating search can be sensitive to platform arithmetic.

The cross-check independently enumerates full groups, compares the rendered result rows to table.json and reads the four base value polynomials. For the Gram identities it checks every nonempty principal minor by cofactor expansion. It then evaluates both sides on the grid with first components 1 and second components in $`\{-1,0,1\}`$. At these points each phase is a power of $i$, so integer bins suffice for the Walsh sum. Clearing the norm denominator gives degree at most two in each variable. Three-point interpolation in each variable certifies the identity and homogeneity recovers arbitrary first components, including zero by continuity.

The negative controls exercise perturbations of the Gram data, maps, value intervals, witnesses and polynomial identities. The strategy replay uses decimal arithmetic at 76 digits and checks the modulus, the score equation, unitarity and agreement with the auxiliary projection up to sign. Neither negative controls nor approximate replay are premises of the proof.

The paper supplies the five-vector representation, the symmetry lemma, the analytic single-variable reductions, the reason the finite tests suffice and the GHZ realization. The exact verifier covers the enumerations, signed maps, rational witness identities and matrix certificates, diagonal coefficients, derivative factorizations, root counts, value comparisons, polynomial relations and modular tests. This division of labor leaves a short mathematical argument to read alongside the code. No formal proof assistant or external referee has checked the complete extension in this session.
