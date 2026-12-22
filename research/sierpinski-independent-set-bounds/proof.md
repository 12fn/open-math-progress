# Independent-set entropy on ordinary Sierpiński gaskets

## Statement and conventions

Chang, Chen and Yan, [arXiv:1103.2203, §VII, (7.1)–(7.2), printed page 17](https://arxiv.org/pdf/1103.2203#page=19), write

> For the $d$-dimensional Sierpinski gasket $SG_d(n)$, we conjecture that similar upper and lower bounds for the asymptotic growth constant as in Lemma III.3 hold,

Their display for a positive integer $m$ is

```math
\begin{aligned}
\frac{2}{(d+1)^{m+1}}\ln[f_d(m)]
+\frac{1}{(d+1)^m}\ln[1+\alpha_d^2(m)]
&\le z_{SG_d}\\
&\le \frac{2}{(d+1)^{m+1}}\ln[f_d(m)]
+\frac{1}{(d+1)^m}\ln[1+\zeta_d^2(m)].
\end{aligned}\qquad\text{(7.1)}
```

For a positive integer $n$ the definitions are
```math
\alpha_d(n)=\frac{g_d(n)}{f_d(n)},\qquad
\zeta_d(n)=\frac{t_d(n)}{s_d(n)}.\qquad\text{(7.2)}
```

The [journal version, *Filomat* 27 (2013), p. 36](https://www.pmf.ni.ac.rs/filomat-content/2013/27-1/F27-1-4.pdf#page=14) prints these as (42)–(43). We use the all-occupied count for $t_d$, as specified by the formula and description, which has a stray subscript 4 in the prose. As in the paper's boundary recursions, $g_d$ specifies one particular occupied corner with every other corner empty. In particular $g_d(1)=f_{d-1}(1)$ under this convention, with the paper’s formal $f_0(1)=1$. All logs are natural.

**Theorem.** The limit defining $z_{SG_d}$ exists, and (7.1) holds for every integer $d\ge1$ and every positive integer $m$. The intervals are nested. Their widths are at most $\ln(2)/(d+1)^m$.

Fix $N=d+1\ge2$ and a set $A$ of $N$ labels. Stage zero is the complete graph on $A$. To form the next stage, take one copy per $i\in A$. Keep corner $i$ of copy $i$ as the new outer corner $i$. Identify corner $j$ of copy $i$ with corner $i$ of copy $j$ whenever $i\ne j$. Make no other identifications and take the union of the edge sets. This is the ordinary ($b=2$) gasket. There are $C=\binom N2$ distinct junctions. The vertex count satisfies $V_0=N$ and $V_{n+1}=N V_n-C$, whence $V_n=N(N^n+1)/2$ by induction.

For $S\subseteq A$ let $w_n(S)$ count independent sets with occupied outer set **exactly** $S$. The total is $M_n=\sum_S w_n(S)$. The desired limit is $\lim_{n\to\infty}\ln(M_n)/V_n$. At stage $m$, writing $w=w_m$, we have
```math
f=w(\varnothing),\qquad g=w(\{i\}),\qquad
s=w(A\setminus\{i\}),\qquad t=w(A).
```
The choice of $i$ is immaterial since any permutation of $A$ acts simultaneously on copies and their corner labels, starting with an automorphism of the complete graph.

## The gluing operation

Write $E=\binom A2$. Given an outer set $S$ and a set $T\subseteq E$ of occupied junctions, define
```math
R_i(S,T)=(S\cap\{i\})\cup\{j\ne i:\{i,j\}\in T\},\qquad
(Gw)(S)=\sum_{T\subseteq E}\prod_{i\in A} w(R_i(S,T)).
```
Here $R_i$ gives precisely the occupied corners of copy $i$. After fixing $S,T$, independent sets on the copies with these patterns agree at every shared vertex, and their union is independent since every edge lies in a copy. Conversely restriction uniquely recovers the choices. Thus $w_{n+1}=Gw_n$. The operator $G$ preserves pointwise inequalities between nonnegative functions.

Call a positive weight $w$ log-supermodular if
```math
w(S)w(U)\le w(S\cap U)w(S\cup U).\qquad\text{(1)}
```
We prove this property starting at stage one.

## Matchings at stage one

Each initial copy is complete. An occupied junction uses up both copies containing it, and a chosen outer corner uses up its own copy. Thus the allowed $T$ are precisely all matchings on $A\setminus S$, including the empty one. Write $I_k$ for the number of matchings on a complete graph of order $k$. Splitting by whether a given vertex is unmatched or is paired with one of the other vertices gives
```math
w_1(S)=I_{N-|S|},\qquad I_0=I_1=1,\qquad
I_{n+2}=I_{n+1}+(n+1)I_n\quad(n\ge0).
```
In particular all entries are positive. Set $r_n=I_{n+1}/I_n$. Then $r_0=1$ and $r_{n+1}=1+(n+1)/r_n$, so $r_n\ge1$.

We claim
```math
n+r_n\le r_n^2\le n+1+r_n.\qquad\text{(2)}
```
This holds at zero. Write $r=r_n$. Since
```math
r_{n+1}^2-r_{n+1}=\frac{(n+1)(r+n+1)}{r^2},
```
the upper bound on $r^2$ in (2) gives the lower bound $n+1$ on this difference. For the opposite direction use
```math
(n+2)r^2-(n+1)(r+n+1)\ge(n+2)(r+n)-(n+1)(r+n+1)=r-1\ge0.
```
This proves (2) by induction. Now $r^2\le r+n+1$ implies $r_n\le r_{n+1}$. For any integers $0\le c\le b$ and $k\ge0$, multiplication of $r_{c+j}\le r_{b+j}$ for $`0\le j<k`$ gives $I_{c+k}I_b\le I_c I_{b+k}$. Taking $c=N-|S\cup U|$, $b=N-|U|$ and $k=|S\cup U|-|S|$ proves (1) for $w_1$. Also $w_1$ is nonincreasing under inclusion since $r_n\ge1$.

## Summing out junctions

Each $R_i$ preserves intersections and unions in the joint coordinates $(S,T)$ because each of its output bits is one input bit. Thus if $w$ satisfies (1), the product in $Gw$ is positive and satisfies (1) on the disjoint union of the outer and junction coordinates.

For completeness, summing over any one bit preserves (1). Fix two configurations of the remaining bits. Write $a_j,b_j,c_j,d_j$ for the values at them, their intersection and their union, respectively, with the last bit set to $j=0,1$. We have $a_j b_j\le c_j d_j$. Put $u=a_0 b_1$, $v=a_1 b_0$, $X=c_0d_1$, $Y=c_1d_0$. Both $u,v\le X$ by (1), and $uv\le XY$ by multiplying the two same-bit inequalities. Consequently
```math
X(u+v)\le X^2+uv\le X(X+Y)
```
by $(X-u)(X-v)\ge0$. Divide by $X>0$ and add the same-bit inequalities to obtain $(a_0+a_1)(b_0+b_1)\le(c_0+c_1)(d_0+d_1)$. Repeating for all junction bits proves (1) for $Gw$.

Positivity and monotonicity under inclusion are preserved as well, by the product and sum formula. Thus every $w_m$ for $m\ge1$ is positive, symmetric, nonincreasing under inclusion and log-supermodular.

## Corner ratios and nested intervals

Let $w=w_m$, $\alpha=g/f$, $\zeta=t/s$ at a positive stage. For $i\notin S$, use (1) first on $`S,\{i\}`$ and then on $`S\cup\{i\},A\setminus\{i\}`$. Division by positive entries gives
```math
0<\alpha\le \frac{w(S\cup\{i\})}{w(S)}\le \zeta\le 1.\qquad\text{(3)}
```
The last inequality follows from decrease under inclusion. When $S$ is changed to $`S\cup\{i\}`$ in $Gw$, only the factor for copy $i$ changes for each fixed $T$. Applying (3) to that factor and summing gives the same two ratio bounds for $Gw$ with the **old** endpoints. In particular $\alpha_{m+1}\ge\alpha_m$ and $\zeta_{m+1}\le\zeta_m$, where the subscript here denotes stage at fixed $d$.

Applying (3) successively gives $f\alpha^{|S|}\le w(S)\le f\zeta^{|S|}$. For $h(S)=f r^{|S|}$, $r>0$, the identity $\sum_i |R_i(S,T)|=|S|+2|T|$ gives
```math
(Gh)(S)= f^N (1+r^2)^C r^{|S|}.
```
Hence $f_{m+1}=w_{m+1}(\varnothing)$ lies between $f_m^N(1+\alpha_m^2)^C$ and $f_m^N(1+\zeta_m^2)^C$. Put
```math
B_m(a,r)=\frac{2\ln a}{N^{m+1}}+\frac{\ln(1+r^2)}{N^m}.
```
This is increasing in each positive argument. Because $2C=N(N-1)$, direct substitution gives
```math
B_{m+1}\big(a^N(1+r^2)^C,r\big)=B_m(a,r).
```
With $L_m=B_m(f_m,\alpha_m)$ and $U_m=B_m(f_m,\zeta_m)$ it follows that
```math
L_m\le L_{m+1}\le U_{m+1}\le U_m,\qquad 0\le U_m-L_m\le\frac{\ln 2}{N^m}.
```

## Identification of the limit

The intervals shrink to one point $z$ since $N\ge2$. The number $a_m=2\ln(f_m)/N^{m+1}$ differs from $L_m$ by at most $\ln(2)/N^m$, so $a_m\to z$. Monotonicity under inclusion gives $f_m\le M_m\le 2^N f_m$. Thus $2\ln(M_m)/N^{m+1}$ differs from $a_m$ by at most $2\ln(2)/N^m$, and
```math
\frac{\ln M_m}{V_m}=\frac{2\ln(M_m)/N^{m+1}}{1+N^{-m}}\longrightarrow z.
```
It follows that $z=z_{SG_d}$, proving the two inequalities at every positive stage. $\square$

The proof uses no finite table. It also gives an exact characterization as $z=\sup_{m\ge1}L_m=\inf_{m\ge1}U_m$ with an explicit error bound. The separate high-dimensional expansion in the journal's (47) is outside this theorem.
