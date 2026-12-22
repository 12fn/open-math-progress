# Independent finite checks

The all-stage proof has no numerical premise. These tests verify the transcription, the graph convention and illustrative entropy intervals. From the project root run

```sh
set -o pipefail
checks/scope python3 -B checks/generate.py | cmp - checks/certificate.json
checks/scope python3 -B checks/verify.py checks/certificate.json
checks/scope python3 -B checks/mutate.py
```

The certificate contains exactly the ordered rows for $1\le d\le5$ and $1\le m\le4$. For $N=d+1$, entry $v_j$ in a row counts any **specified** pattern with $j$ occupied corners, without a binomial coefficient. Put $Q=10^{24}$. The verifier checks

```math
\texttt{lower} < Q L_m < \texttt{lower}+1,\qquad
\texttt{upper}-1 < Q U_m < \texttt{upper}.
```

The inferred open interval for $Qz$ uses the theorem in [proof.md](../proof.md). No decimal logarithm is trusted.

## Independent counting methods

The generator uses the stage-one matching recurrence and then loops over bit masks for the edges of a complete graph. The degrees determine the factors at the smaller stage. Its high-precision decimal calls only propose endpoint bins.

The standalone verifier starts over at each $(d,m)$. It constructs the actual elementary cliques in integer barycentric coordinates. If $e_i$ are unit vectors, the vertices of one clique have the form
```math
\sum_{k=0}^{m-1}2^k e_{i_k}+e_j,\qquad j\in A.
```
Use one clique for each word $(i_0,\ldots,i_{m-1})\in A^m$, merging equal coordinate vectors. To see the construction, start from a single clique at $m=0$. The high digit selects a translated copy with offset $2^{m-1}e_i$. Every vertex has nonnegative coordinates of sum $2^m$. A point common to two different translates must therefore be $2^{m-1}(e_i+e_j)$, and this point does occur as the specified corner of each. The new outer vertices are $2^m e_i$. This proves the coordinate realization by induction.

Initially a factor allows the empty choice and each singleton in a clique, all with weight one. A variable in two factors is an interior vertex and appears nowhere else. The program checks these multiplicities at construction. Each merge takes two incident factors, pairs rows only when all common bits agree and sums the product of their multiplicities over the common bits. This counts precisely the compatible extensions for each assignment left on the unshared variables. No eliminated bit occurs outside the two factors, and the new factor replaces them in the owner lists. The order by the lowest set binary digit only reduces cost. At the end the verifier requires all $2^N$ patterns and compares **each** entry against the certificate. It also checks the adjacent log-convexity inequalities directly. This method uses neither the matching recurrence nor an assumption of corner symmetry.

## Certified logs

For each argument $x\ge1$, write $x=2^k a/b$ using integer shifts, with $1\le a/b\le2$. Use the same series for $\ln 2$. Set $y=(a-b)/(a+b)$, so $0\le y\le1/3$. Integrating the geometric series for $2/(1-y^2)$ gives
```math
\ln(a/b)=2\sum_{j=0}^{53}\frac{y^{2j+1}}{2j+1}+R,\qquad
0\le R\le \frac{2y^{109}}{1-y^2}\le\frac{3}{3^{109}}<10^{-48}.
```
The program checks the last comparison by integer powers. With unit $H=10^{48}$ it starts at the exact interval $[H,H]$ for $Hy^0$. Each multiplication by the nonnegative rational $y$ rounds the lower endpoint down and the upper endpoint up. Each retained odd term also rounds outward after multiplication by $2/k$ for its odd exponent $k$. One more unit covers the tail. Thus the returned integers enclose the log multiplied by $H$. The two endpoint tests clear the positive denominators in $[2\ln v_0+N\ln(1+r^2)]/N^{m+1}$.

## Negative controls

`mutate.py` first requires a clean pass from the external verifier. It separately adds one to a count, raises a lower bin by one, lowers the last upper bin by one, and drops the last row. Each must fail with the corresponding diagnostic. A process crash or an unrelated failure does not pass the mutation test.
