# Exact lower bounds at the two table entries that differ

The two text files contain integer certificates of **lower bounds**. They use no binomial formula or excess calculation. Together with [proof.md](proof.md), §§1–3, they certify distinct simple solutions. For the upper bounds see §4 there or [intersection.md](intersection.md).

## Reproduction

Run from this folder with Python 3.10 or later. Only the standard library is used.

```sh
python3 -B verify.py
python3 -B count.py
python3 -B count.py 9 3
```

The first command checks the witnesses. The second compares all 45 entries of [Table 2](https://arxiv.org/pdf/1705.06568v2#page=20) through a SHA-256 of the table, which we do not copy. It checks the rank-one formula through 40 oscillators, compares 21,320 partition-size contributions against the unsimplified Chern coefficients through 40 oscillators, and checks the first three deficits through rank 100. These finite tests are consistency checks. The last command evaluates one count. To write both witness files again, into an existing folder `DIR`, use

```sh
python3 -B generate.py DIR
```

For all $`2\le n\le10`$ and $`1\le r\le5`$, [all_chambers.py](all_chambers.py) regenerates witnesses in memory for every partition with $`1\in S`$. It checks their signs by evaluating the matrix entries with the geometric sum formula, verifies distinctness, compares each partition with (1), checks that the two files reproduce exactly, and doubles for the reverse orientations. Run it with

```sh
python3 -B all_chambers.py
```

## Verification argument

Use $`V_{ik}=i^{k-1}`$ for $`i=1,\ldots,n`$, $`k=1,\ldots,r`$ and $`K=VV^t`$. Choose $`h=1`$ and $`a=(1-n,1,\ldots,1)`$. Each line of [witnesses-8-2.txt](witnesses-8-2.txt) or [witnesses-9-3.txt](witnesses-9-3.txt) consists of

* a bit mask encoding $`S`$ with bit $`i-1`$ corresponding to index $`i`$, requiring $`1\in S`$ and $`T=[n]\setminus S\ne\varnothing`$,
* an integer vector $`x`$ on $`S`$, then an integer vector $`y`$ on $`T`$, both in increasing index order.

The witness $`y`$ is an auxiliary vector. For $`A=K_{S,T}`$, set $`L=A^t x`$ and $`u=-Ay`$. The [verifier](verify.py) checks
```math
x_1>0,\qquad u_1<0,\qquad x_i u_i>0\ (i\in S\setminus\{1\}),\qquad
L_j y_j>0\ (j\in T).
```
Thus $`x/x_1`$ is a point of the chamber specified by the signs of $`(x,L)`$ in the affine chart $`X_1=1`$. Throughout that chamber,
```math
\sum_{i\in S\setminus\{1\}} u_i X_i+\sum_{j\in T}y_j(A^t X)_j=-u_1.
```
All summands are positive by the prescribed signs, so each free coordinate satisfies $`|X_i|\le -u_1/|u_i|`$. This proves boundedness. The verifier rejects repeated pairs of partition and sign pattern, which suffice to identify chambers by convexity.

Each checked line therefore gives a different simple limiting zero. The reversed ordered bipartition also gives a simple zero by the exchange and common sign change in §3 of the proof. The two branches have different projective supports in the limit. Thus each line gives two distinct simple torus roots at the **same** parameters for all sufficiently small nonzero $`\varepsilon`$, since there are finitely many lines. These roots persist under small complex perturbations of the factors and frequencies by the implicit function theorem. Such a nonempty Euclidean open set meets the preimage of any dense Zariski open in the data under the surjective parametrization of §1. Hence the lower bounds apply to the generic count as well. This reasoning needs neither a no-escape argument nor a choice of numerical path-tracking tolerance.

| $`(n,r)`$ | Accepted lines grouped by $`p=1,\ldots,n-1`$ | Total lines | Generic lower bound | Table 2 |
|---|---|---:|---:|---:|
| $`(8,2)`$ | 1, 42, 189, 350, 315, 126, 7 | 1030 | 2060 | 2056 |
| $`(9,3)`$ | 1, 56, 588, 1736, 2170, 1176, 196, 8 | 5931 | 11862 | 11860 |

## Finding the certificates

[generate.py](generate.py) intersects the strict sign patterns of two real linear spaces
```math
(x,A^t x),\qquad ((Ay)_1,\ (-(Ay)_i)_{i\in S\setminus\{1\}},\ y)
```
in the coordinate order $`S,T`$, requiring positive first coordinate. The tests above give sufficiency. For necessity take a bounded chamber, use its critical point $`x`$ from §3, and set $`y_j=1/L_j(x)`$. Equation (4) gives $`u_i=1/x_i`$ for the free coordinates, and orthogonality gives $`u_1=1-n`$.

For each space with full-column-rank matrix $`B`$ of size $`n\times d`$, the generator enumerates common zero directions of $`d-1`$ independent rows, using determinants with one additional row to obtain the vector in the image. It retains both orientations and adds compatible vectors separately for each closed orthant. A sum without a zero coordinate realizes that strict sign pattern. To see why these directions suffice, the intersection with an orthant is a pointed cone. Its slice by the sum of signed coordinates equal to one is a compact polytope. Each vertex must have at least $`d-1`$ independent vanishing rows, since otherwise one could perturb in both directions within the slice. Every point in that slice is a convex combination of vertices. Thus if a strict pattern occurs, for each coordinate there is a compatible vertex strict in that coordinate, and the sum is strict in all. The generator uses integer determinants and primitive vectors. Completeness of generation is unnecessary to verify either lower bound.
