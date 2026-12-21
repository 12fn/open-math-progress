# Independent two-site elimination and certificates

Run from the project root. The verifier uses only the standard library.

~~~bash
./scope.sh python3 -B checks/verify.py
~~~

The optional generator regenerates the three JSON files using three parallel workers and a driver.

~~~bash
./scope.sh python3 -B checks/generate.py
~~~

## Elimination with multiplicities

Work over $\mathbb Q$ or $\mathbb F_{32003}$ and count after passing to the algebraic closure. In these checks only, require $a_1b_2-a_2b_1\ne0$ in addition to (1). Set
$$
 h_i=m_i/r_i^{p_i},\quad L=1-h_1-h_2,\quad A=\sum a_i h_i,\quad B=\sum b_i h_i.
$$
The forces read $Lz=-A,Lw=-B$. In the quotient by $L$, $A=B=0$ forces $h_1=h_2=0$, contradicting their sum being one. Thus $L$ is a unit even scheme-theoretically. Take $x=h_1,h_2=1-L-x$. Write
$$
 D_i=(A+a_i L)(B+b_i L),\qquad
 F_i=h_i^{q_i} D_i^{p_i}-m_i^{q_i} L^{2p_i}.
$$
The original algebra is isomorphic to the quotient by $F_1,F_2$ with $L$ inverted. Indeed the forward calculation uses $(z-a_i)(w-b_i)=D_i/L^2$. Conversely, all $h_i,D_i$ are units in this quotient. Put $U_i=m_i/h_i,V_i=D_i/L^2$. Then $U_i^{q_i}=V_i^{p_i}$, and for integers $\alpha_i p_i+\beta_i q_i=1$ the unique $r_i$ is $U_i^{\alpha_i}V_i^{\beta_i}$. Raising it to either power verifies the construction, which also recovers the starting $r_i$. No root is chosen numerically.

Let $d_i^*=2p_i+q_i$. Each $F_i$ has total degree and $x$-degree $d_i^*$ with nonzero constant leading coefficient in $x$ by the coordinate differences. Compute
$$
 P(L)=\operatorname{Res}_x(F_1,F_2).
$$
The quotient by $F_1$ alone is free over the polynomial ring in $L$ by monic division after a constant rescaling. Multiplication by $F_2$ presents the quotient by both. Its determinant agrees with $P$ up to a nonzero constant, by the univariate resultant formula (equivalently, over the fraction field, multiply the values of $F_2$ at all roots of $F_1$ with multiplicities). When $P\ne0$, Smith normal form over the polynomial ring shows the length after inverting $L$ equals
$$
 \deg P-\operatorname{ord}_0 P .
$$
Indeed the cokernel is a direct sum of cyclic modules with product of invariant factors equal to the determinant up to units. Inverting $L$ removes the powers of $L$ in each factor. Over the algebraic closure, the order at each nonzero $L$ value is the sum of the local lengths there. This works even if different solutions have the same projection.

## Certificate format and replay

[The cases](cases.py) specify $(a_1,a_2,b_1,b_2,m_1,m_2)$ and both exponent pairs. Each of [part0](part0.json), [part1](part1.json) and [part2](part2.json) lists every third input starting at its zero-based part number and the full coefficients of $P$ in ascending powers, including initial zeros. Modulus zero denotes characteristic zero. The ordinary input is $(1,3,2,5,2,7)$. The singular case is given below.

* [Generation](generate.py) builds the specialized polynomials by repeated multiplication by linear factors, evaluates Sylvester determinants by elimination with pivoting, and interpolates at $0,\ldots,D$, where $D=d_1^*d_2^*$. Integer elimination uses exact Bareiss division.
* The bound $\deg P\le D$ follows directly from the Sylvester matrix. In a row shifted $k$ columns (zero-based) the entry at column $j$ has $L$-degree at most $j-k$ because the coefficients run from highest $x$ power down. In any determinant term the sum of column numbers minus the sum of shifts equals $D$.
* [Verification](verify.py) imports only the inputs from the computation. It reconstructs the specialized equations by binomial expansion and uses Euclidean remainders over the field. For $m=\deg f,n=\deg g$, $u=f\bmod g\ne0$, the rule is
  $$
  \operatorname{Res}(f,g)=(-1)^{mn}\operatorname{lc}(g)^{m-\deg u}\operatorname{Res}(g,u),
  $$
  by swapping the polynomials and evaluating $f$ on the roots of $g$. The constant and zero-remainder cases terminate the recursion. It tests the polynomial at $-1,\ldots,-D-1$. These are $D+1$ distinct points in each field, and the degree bound is checked, so agreement certifies the entire polynomial. The verifier also checks primality by trial division, input hypotheses, degree, order, the target length and a singular witness. It rejects two modified certificates that leave the leading degree and initial order unchanged.

| Field | $e_1$ | $e_2$ | Degree | Order at 0 | Length |
|---|---:|---:|---:|---:|---:|
| $\mathbb Q$ singular | 3/2 | 4/3 | 76 | 24 | 52 |
| $\mathbb Q$ | 3/2 | 5/4 | 96 | 30 | 66 |
| $\mathbb F_{32003}$ | 2 | 2 | 23 | 8 | 15 |
| | 3/2 | 2 | 36 | 12 | 24 |
| | 4/3 | 2 | 49 | 16 | 33 |
| | 3/2 | 5/2 | 88 | 30 | 58 |
| | 4/3 | 3/2 | 76 | 24 | 52 |
| | 5/3 | 7/4 | 210 | 70 | 140 |
| | 7/5 | 8/3 | 331 | 112 | 219 |
| | 6/5 | 8/7 | 321 | 96 | 225 |
| | 9/8 | 10/9 | 610 | 180 | 430 |
| | 3/2 | 5/4 | 96 | 30 | 66 |
| | 4/3 | 7/6 | 184 | 56 | 128 |
| | 5/4 | 7/6 | 232 | 70 | 162 |
| | 7/6 | 10/9 | 472 | 140 | 332 |
| | 5/4 | 9/8 | 300 | 90 | 210 |

The modular rows certify their own fibers in finite characteristic. The universal complex result is established separately in [the theorem](../proof.md).

## A genuine double solution

For the first row use data $(-72,-80,-18,-14,512,-1152)$ and solution
$$
 (z,w,r_1,r_2)=(-64,-10,8,4).
$$
Here $(h_1,h_2)=(1,-9/2)$ and $L=9/2$. The distance block in the root variables is invertible. After solving for those variables, logarithmic differentiation of each power equation gives
$$
 dh_i=-e_i h_i\left(\frac{dz}{z-a_i}+\frac{dw}{w-b_i}\right).
$$
Thus the force Jacobian has both diagonal entries $1+\sum_i(e_i-1)h_i$ and off-diagonal entries $\sum_i e_i h_i (z-a_i)/(w-b_i)$ and $\sum_i e_i h_i (w-b_i)/(z-a_i)$. It equals
$$
 \begin{pmatrix}0&-45/2\\0&0\end{pmatrix}.
$$
The solution has a nonzero tangent space, so its finite local algebra has length at least two. Exact polynomial evaluation gives $P(9/2)=P'(9/2)=0$, $P''(9/2)\ne0$. The entire projected contribution there is two, proving local length exactly two.

## Explaining both degree patterns

For these two-site hypotheses one can also prove the individual degree and order formulas without using the general theorem. Homogenize in $[h_1:h_2:T]$, writing $L'=T-h_1-h_2$. The equations become
$$
 h_i^{q_i}\big[(A+a_i L')(B+b_i L')\big]^{p_i}
 -m_i^{q_i}(L')^{2p_i}T^{q_i}=0.
$$
Here $A,B$ are the same linear forms. At $T=0$ the leading products are nonzero constants times $h_1^{q_1}h_2^{2p_1}$ and $h_2^{q_2}h_1^{2p_2}$. At $[1:0:0]$ in the chart $h_1=1$, the lowest homogeneous parts are a nonzero multiple of $T^{q_1}$ and a combination $c h_2^{q_2}+d T^{q_2}$ with $c\ne0$. These are coprime. The other point is symmetric. Each contributes $q_1 q_2$. Here we use the plane intersection rule for coprime tangent cones. To see it, for two local equations with coprime initial forms $f_a,g_b$, the initial ideal is generated by these forms. If the lowest terms in a representation $Uf+Vg$ cancel, the leading pair of coefficients is a multiple of $(g_b,-f_a)$ by coprimality. Subtract that multiple of $(g,-f)$ to raise the minimum order. For any nonzero represented element the process stops by its order. The associated graded quotient then has Hilbert series $(1-t^a)(1-t^b)/(1-t)^2$ by the homogeneous regular sequence, of total dimension $ab$.

The two intersections at infinity are isolated, excluding a common component since every projective plane curve meets the line at infinity. Bézout gives finite-chart length $D-2q_1q_2$, equal to $\deg P$ by the same determinant presentation before localization.

At $L=0$ in the affine chart both $h_i$ must be nonzero, since either endpoint would violate the other equation. The two possible points are $A=0$ and $B=0$ on that line, distinct by the extra determinant assumption. Near the first, $A,L$ are coordinates since $a_1\ne a_2$, and $B$ is a unit. The lowest terms of the equations are nonzero constants times $(A+a_i L)^{p_i}$, coprime. Near the other point use $B,L$ and the $b_i$. Each contributes $p_1p_2$, giving $\operatorname{ord}_0P=2p_1p_2$.
