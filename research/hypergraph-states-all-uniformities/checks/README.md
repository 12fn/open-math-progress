# Exact check of the two formula tables

From the project root with Python 3.12 and the standard library, run

~~~sh
systemd-run --user --scope -q -p MemoryMax=8G taskset -c 0-3 bash checks/replay.sh
~~~

[replay.sh](replay.sh) regenerates [table.csv](table.csv) in a pipe, compares bytes, runs the independent reader with four workers split by uniformity, and tests deliberate mutations. This checks all 1,488 classes with $`2\le k\le32`$. Each row concerns an asymptotic class, so no large finite choice of $`N`$ is needed. The [paper proof](../proof.md) covers arbitrary $`k`$ independently of this certificate.

## Reading one row

Run `python3 -B checks/formula.py 6 18` from the project root for $`k=6`$ and the class of $`N=18`$, or omit the length for every class at that $`k`$. The command accepts any $`k\ge2`$. Its polynomial arithmetic uses dimension $`D/2`$, so for very large $`k`$ the compact product formulas in §1 are preferable. The stored certificate covers only $`2\le k\le32`$.

* The keys are uniformity **k**, period **D** and least nonnegative residue **n** of $`N`$ modulo $`2D`$.
* **centers** are all Fourier indices of largest coefficient modulus. **winners** are the indices attaining the best prediction after comparing signed equivalents. For these states, ties there are genuine equalities by the symmetries or the plateau proved in §§6–7. **zero_B** lists centers whose slope sequence vanishes identically on the class for $`N\ge2`$. Lists use spaces between indices and the empty field for the empty set.
* **C2** is $`C^2`$. **sign** is the eventual sign of $`M_N-C`$. At sign zero the last three fields are blank. Otherwise **b**, **lambda**, **twoCa** are $`b,\lambda,2Ca`$ in (1). Use the positive root for $`C`$.
* Each field for a real algebraic number (C2, lambda, twoCa) is a space-separated list of rational coefficients in **ascending** powers of $`Z=2\cos(\pi/D)`$. For example the fields of the row $`k=4,n=1`$ give $`C^2=Z^2/8`$, $`\lambda=1/2`$, $`2Ca=1-Z^2/4`$, and $`b=1`$.

## Construction and independent reading

[formula.py](formula.py) implements §1 and the center and slope tests in §§5–7. It reduces rational polynomials in $`Z`$ modulo $`H_{D/2}`$, given by $`H_1=X,\ H_{2j}=H_j^2-2`$. This polynomial annihilates $`Z`$ by cosine doubling. Its degree $`D/2`$ is minimal since $`\xi=\exp(i\pi/D)`$ has degree $`D`$ and satisfies $`X^2-ZX+1=0`$. Field inverses use the extended Euclidean algorithm. The sign of a cosine follows from the integer quadrant. For $`b=1`$ the generator uses the square of the leading slope modulus as $`2Ca`$.

[verify.py](verify.py) imports no generator code. It uses integers in $`\mathbb Z[X]/(X^D+1)`$ with $`X=\xi`$, using the irreducibility proof in §4. It reads a polynomial from the certificate by expanding $`(\xi+\xi^{-1})^j`$ by binomial coefficients. The following details specify its independent arithmetic.

1. Compute $`Dc_j`$ directly by transforming $`(-1)^{\binom tk}`$ using integer binomial coefficients. Identify all centers by exact comparison of their squared magnitudes.
2. Check $`(1+\xi^{2d})r_d=1-\xi^{2d}`$ for every $`-D/2<d<D/2`$. Here $`r_d=\beta_d/\alpha_d`$. For $`d\ne0`$, $`m=D/\gcd(d,D)`$ is divisible by four and $`(-\xi^{2d})^{m/2}=-1`$. Thus $`r_d=\sum_{i=1}^{m/2-1}(-\xi^{2d})^i`$. For $`d=0`$ use zero. Omit the antipodal term as in (8).
3. Form the coefficients of $`DA`$ and $`DB`$ by multiplying by $`\xi^{nd}`$ and, for the slope, $`r_d`$. Group equal single cosines. Expand both squared moduli with all cross terms, grouping by the exact keys $`4t_dt_e=(\xi^d+\xi^{-d})(\xi^e+\xi^{-e})`$. The factor four scales the keys for comparison only. Coefficients of the squared expressions are scaled by $`D^2`$.
4. Remove the constant $`D^2 C^2`$ and group and rank the remaining terms by §4. The comparison uses the sign first and reverses the base and degree order for negative corrections. The last comparison is always of the signed coefficient. Compare every field with the certificate, including all tied indices.
5. Real elements in the complex basis have the form $`a_0+\sum_{j=1}^{D/2-1}a_j\,2\cos(j\pi/D)`$, since the coefficient at $`D/2`$ vanishes and $`a_{D-j}=-a_j`$. Exact equality is equality of the basis vectors. For signs, enclose each cosine multiple by integer intervals divided by a power of two $`S`$. Use reflection and $`2\cos x=\sqrt{2+2\cos(2x)}`$ on $`[0,\pi/2]`$, rounding scaled roots outwards with integer square roots. Recursion reaches the axes because $`D`$ is a power of two. As $`S`$ increases, each interval shrinks in width to zero by continuity. Any nonzero sign is eventually separated.

As a check of the phase and slope conventions before squaring, the reader makes a second computation at $`N=2D+n`$ on every candidate disk. The chart on a string of weight $`t`$ contributes the polynomial $`\zeta^{-jt}(1+z)^{N-t}(1-z)^t`$ with the common factor $`2^{-N}s(t)`$ after contraction with the state. Hence
```math
2^N(A,NB)=\sum_{t=0}^N \binom Nt(-1)^{\binom tk}\zeta^{-jt}(1,N-2t).
```
The reader checks both complex identities at all 1,872 disks by integer vectors, using the binomial expansion of $`(\xi^e+\xi^{-e})^N`$ on the grouped side. The all-length grouping check does not require interpolation from these values.

## Replay results

| Outcome | Classes |
|---|---:|
| Actual plateau | 8 |
| Negative, $`b=0`$ | 650 |
| Positive, $`b=0`$ | 762 |
| Positive, $`b=1`$ | 68 |
| Total | 1,488 |

There were 256 classes with multiple winning centers. Over 1,872 center evaluations, 80 had zero slope throughout the class, 36 had identically vanishing center correction and 40 had the same largest base in both nonempty lists. [corrupt.py](corrupt.py) checked the original blocks first and the reader rejected all ten individual mutations. These checks exercise the arithmetic and case distinctions. The maximization estimate itself is proved analytically and also checked in [Lean](../lean/README.md).
