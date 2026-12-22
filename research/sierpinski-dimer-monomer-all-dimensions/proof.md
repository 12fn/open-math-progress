# Strict bounds for dimer–monomer entropy in every dimension

## 1. Statement and reduction

Use the ordinary unit-weight gasket of [Chang and Chen, §§II, III, VI](https://arxiv.org/pdf/cond-mat/0702071). Write $N=d+1\ge3$, $e=\binom N2$. Start with $K_N$ at stage zero. In the step to stage $m+1$, take $N$ copies of stage $m$, each with $N$ corners. Identify corner $j$ of copy $i$ with corner $i$ of copy $j$ for each $i<j$. Keep corner $i$ of copy $i$ as outer corner $i$.

Let $v_m(k)$ count matchings with exactly a **specified** set of $k$ outer corners covered. All other vertices except the remaining outer corners are unrestricted. Simultaneous relabelling of copies and corners gives the symmetry needed for this notation. Put
$$
 M_m=\sum_{k=0}^N\binom Nk v_m(k),\qquad
 f_m=v_m(0),\qquad
 \alpha_m=\frac{v_m(1)}{v_m(0)},\qquad
 \gamma_m=\frac{v_m(N)}{v_m(N-1)} .
$$
There are $V_m=N(N^m+1)/2$ vertices by $V_0=N$, $V_{m+1}=NV_m-e$.

**Theorem.** For every $d\ge2$ the limit $z=\lim_{m\to\infty}(\log M_m)/V_m$ exists. For every $m\ge1$,
$$
 L_m=\frac{2\log f_m+N\log(1+2\gamma_m)}{N^{m+1}}
 < z <
 U_m=\frac{2\log f_m+N\log(1+2\alpha_m)}{N^{m+1}} .
$$
In fact $L_m<L_{m+1}$, $U_{m+1}<U_m$, and
$$
 U_m-L_m\le\frac{4}{(N-1)N^m}\left(\frac14\right)^{2^{m-1}} .
$$
Every positive-stage row is positive and strictly log-concave.

We use the dimension-free induction in the [base proof](base/proof.md), reviewed in §8 below. Its precise hypotheses on $b_k=v_1(k)$ are
$$
 b_k>0,\qquad b_k b_{k+2}< b_{k+1}^2,\qquad
 (N-1)b_1 b_{N-1}\le N b_0 b_N .\qquad\text{(1)}
$$
Throughout, a condition on consecutive entries applies whenever all indices are between $0$ and $N$. Positivity follows by putting the labels on a directed cycle and matching each required outer corner to the junction with its successor. These junctions are distinct.

The new estimate, proved below for $N\ge20$, is
$$
 0<1-\frac{b_k b_{k+2}}{b_{k+1}^2}<\frac{1}{N^2}.\qquad\text{(2)}
$$
In terms of $r_k=b_{k+1}/b_k$ it gives $0<r_k-r_{k+1}<r_0/N^2$. Summing $N-1$ times gives $r_{N-1}>(1-1/N)r_0$, proving (1). Section 7 verifies (1) for $3\le N\le19$ by exact counting and also (2) for $7\le N\le19$.

The main issue is the first gluing. The input clique has zero counts at odd indices. The following argument represents its counts by Gaussian moments, rescales the edge factors, then separates two corners. A single negative square from their common junction has to dominate a positive square from averaging over the other corners. We control the latter in a product probability space. We give explicit estimates for the parts of the Gaussian integral with the wrong signs.

## 2. Change of variables

For independent standard normals $X_i$ and a set $T$ of size $k$,
$$
 b_k=\mathbb E\left[\prod_{i<j}(1+X_i+X_j)\prod_{i\in T}X_i\right].\qquad\text{(3)}
$$
Indeed a junction can be unused or covered by either incident clique. Expanding selects one such option at each junction. The normal moment of degree $s$ is the number of perfect pairings of $s$ labelled items, by integration by parts with initial values $1,0$. This pairs the selected junctions and any required outer corner within each clique. Pairings in distinct cliques combine uniquely.

From here through §6 assume $N\ge20$. Fix two distinguished indices outside $T$ and call the other $m_*=N-2$ indices the rest. Define
$$
 \delta=\begin{cases}-1/4&k\le m_*/2,\\17/20& k>m_*/2,\end{cases}
 \quad c(1+2c)=N-1+\delta,\quad c>0,\quad
 a=\frac1{1+2c},\quad D=(N-1)a^2=\frac{1-a}2-\delta a^2 .
$$
Thus $0<a\le0.151$ in the first case and $0<a\le0.147$ in the second, by substitution at $N=20$. The two centres reduce the mean of a sum used in §3.

Write $X+1/2=\pm y$, $y=1/(2a)+h\ge0$. Set
$$
 u=\frac h{1+ah},\qquad t=au,\qquad
 x=2a(y-1/2)=1-a+2ah,\qquad x_-=2a(y+1/2)=1+a+2ah .
$$
We have $|t|\le1$. Extract $(1+ah_i)(1+ah_j)/a$ from each junction. The remaining factor for two plus signs is $1-t_i t_j$, for two minus signs its negative, and for opposite signs $t_i-t_j$ with $i$ the plus index. In particular the absolute factor for opposite signs is the ordinary plus factor times
$$
 K(t_i,t_j)=\frac{|t_i-t_j|}{1-t_i t_j}\le1 .
$$
Null boundary sets can be discarded throughout.

On $h\ge-1/(2a)$ put
$$
 g(h)=e^{-ch-h^2/2}(1+ah)^{N-1},\qquad
 p(h)=g(h)e^{t^2/2},\qquad q(h)=p(h)e^{-y}.
$$
The density after extraction is proportional to $g$ on the plus side. The minus side has the extra $e^{-y}$ by comparison of the two Gaussian exponents. At each marked index extract $1/(2a)$ from its $X$, leaving $x$ or $-x_-$. Define
$$
 z_0=\int g,\quad P_j=\int p |x|^j\quad(j=0,1),\quad
 \nu(dh)=g\,dh/z_0,\quad \mu_j(dh)=p |x|^j\,dh/P_j .
$$
Use $\nu$ for a distinguished index. The rest are independent with laws $\mu_1$ for the marked and $\mu_0$ for the unmarked. Write $\bar h=\mathbb E_\nu h$, and set
$$
 r=c+\bar h,\qquad \ell=\mathbb E_\nu[(h-\bar h)u],\qquad
 \lambda=a\ell,\qquad F(X)=(X-r)/\lambda .
$$
Section 6 checks $r>0,\ \ell>1/2,\ |\bar h|<1$. On the plus side $F=(h-\bar h)/\lambda$, so $\mathbb E_\nu F=0$ and $\mathbb E_\nu Ft=1$.

Let $Z,H_1,H_2$ be the full integrals (3) with respectively no insertion, one insertion $F(X_i)$, and both insertions $F(X_i)F(X_j)$ at the distinguished sites, divided by the same positive factor
$$
 C_*=\left(e^{-c^2/2}/\sqrt{2\pi}\right)^N
       a^{-e}(2a)^{-k} z_0^2 P_0^{m_*-k}P_1^k .
$$
In particular
$$
 b_k=C_* Z,\qquad \frac{b_{k+1}}{b_k}=r+\lambda H_1/Z,\qquad
 \frac{b_{k+2}}{b_k}=r^2+2r\lambda H_1/Z+\lambda^2 H_2/Z .\qquad\text{(4)}
$$

## 3. The main integrals

First take all signs plus and replace $x$ by $|x|$ at the marked sites. Use the following weight and polynomial depending only on the rest,
$$
 W=e^{-\sum t_i^2/2}\prod_{i<j}(1-t_i t_j),\qquad
 G(s)=\prod_i(1-s t_i).
$$
Here and below these indices range over the rest unless otherwise specified. For a fresh plus variable of law $\nu$, define the four random variables
$$
 C=\mathbb E_\nu G(t),\quad E=\mathbb E_\nu tG(t),\quad
 A=\mathbb E_\nu FG(t),\quad B=\mathbb E_\nu FtG(t).
$$
The common junction between the distinguished indices gives the following three main terms,
$$
 \mathbb E W(C^2-E^2),\qquad
 \mathbb E W(CA-EB),\qquad
 \mathbb E W(A^2-B^2).\qquad\text{(5)}
$$
We will bound the errors in (5) against $Z,H_1,H_2$ by $\eta_0,\eta_1,\eta_2$, respectively.

### Weight and second moments

Write $m_i=\mathbb E t_i,\ s_i=\mathbb E t_i^2$. Take nonnegative upper bounds
$$
 J\ge|\textstyle\sum m_i|,\quad V\ge\textstyle\sum s_i,\quad
 v\ge\max |m_i|,\quad U\ge m_*\max|m_i|,\quad P\ge Uv .
$$
For $J,V$ we use the worst endpoints in the applicable half of $0\le k/m_*\le1$, since the sums are affine in this fraction. Let $S=\sum t_i$. Then
$$
 W=e^{-S^2/2}\prod_{i<j}\big[(1-t_i t_j)e^{t_i t_j}\big]
$$
where the product includes the exponentials. Since $1-z^2\le(1-z)e^z\le1$ for $|z|\le1$, we get $0\le W\le1$ and
$$
 w=\mathbb E W\ \ge\ \exp(-(V+J^2)/2)-V^2/2=:w_0^2>0.\qquad\text{(6)}
$$
Indeed we lose at most $\sum_{i<j}s_i s_j$ in the product, and apply Jensen's inequality to $e^{-S^2/2}$ as a function of $S^2$, using $\mathbb E S^2\le V+J^2$.

Here is the bound for the $L^2$ norms under the independent laws of the rest. Put
$$
 H=J+v,\qquad K_0=e^J\max(J^2/2,P),\qquad
 K_1=e^H\max(H^2/2,P),\qquad
 \mathcal N(d_0,d_1,d_2)=\sqrt{d_0^2+Vd_1^2+e^{2U}(e^V-1-V)d_2^2}.
$$
For the one-site moments let
$$
 e_1=|\mathbb E_\nu t|,\quad e_2=\mathbb E_\nu t^2,\quad e_3=\mathbb E_\nu |t|^3,\quad
 f_j=\mathbb E_\nu |F t^j|,\quad s'_j=|\mathbb E_\nu Ft^j|.
$$
Each norm in the first column is at most $\mathcal N$ of its three entries.

| Norm | $d_0$ | $d_1$ | $d_2$ |
|---|---|---|---|
| $\lVert C-1\rVert_2$ | $Je_1+K_0e_2$ | $e_1+He_2+K_1e_3$ | $e_2$ |
| $\lVert E\rVert_2$ | $e_1+Je_2+K_0e_3$ | $e_2+He_3+K_1e_3$ | $e_3$ |
| $\lVert A\rVert_2$ | $J+K_0f_2$ | $1+Hs'_2+K_1f_3$ | $f_2$ |
| $\lVert B-1\rVert_2$ | $Js'_2+K_0f_3$ | $s'_2+Hs'_3+K_1f_4$ | $f_3$ |

To prove the table, expand $G(t)$ in products of $t_i-m_i$. These products for distinct subsets are orthogonal by independence and centring. For insertion $Y=1,t,F,Ft$ the coefficient for a subset $I$ is
$$
 \mathbb E_\nu\left[Y(-t)^{|I|}\prod_{i\notin I}(1-tm_i)\right].
$$
For the empty subset subtract the indicated constant when necessary. With $M_I=\sum_{i\notin I}m_i$ the product differs from $1-tM_I$ by at most
$$
 t^2 e^{|M_I|}\max(M_I^2/2,P).
$$
In fact it lies between $e^{-tM_I}(1-t^2 P)$ and $e^{-tM_I}$ by the same product inequality as in (6). Use the tangent line and the second-order Taylor bound on the exponential. Now $|M_I|\le J$ for $I$ empty and $\le H$ for singletons. These give the first two entries of each row by the mean identities of §2, using $|t|^4\le |t|^3$ in the second row. For $|I|\ge2$, use the product bound $e^U$ and $|t|^{|I|}\le t^2$. This gives $e^U d_2$. The squared norms of the centred products sum over $|I|=j$ to at most $V^j/j!$ by expansion of the power. This proves the stated norm bound. A separate [asymptotic calculation](asymptotic.md) uses the same expansion to find the limiting scaled minor.


## 4. Bounds for the omitted signs

We give the formulas including the treatment of arbitrarily small $a$. For this section only, use
$$
 b=\max(a,1/50),\quad \rho=b/a,\qquad R=3/(2b).
$$
The purpose of the cap is to avoid multiplying an exponentially small integral by an unbounded power of $1/a$ in interval arithmetic. Take $m\ge m_*/\rho^2$ and an integer $n_0\le N$. The precise choices are in §6.

For absolute bounds we may tilt **all** sites by $e^{t^2/2}$. Indeed the product of all plus factors with the inverse tilt is at most one by the argument for $W$. We retain selected opposite-sign factors $K$ and bound any others by one. Normalize the distinguished test at each insertion by dividing $F$ by $\rho R=3/(2a)$. Its plus-side absolute value is $f_+=2|h-\bar h|/(3\ell)$. On the minus side it is $\rho f_-$ with
$$
 f_-=\frac{2|1+a(h+\bar h)|}{3b\ell}.
$$
Use the density
$$
 q_b=p\exp(-1/(2b)-h).
$$
For $\rho>1$, $q/q_b=e^{-25(\rho-1)}\le\rho^{-8}$, and the same bound holds for $\rho=1$. Therefore a minus site costs at most $\rho^{-7}$ times the integrals below for a distinguished site, or $\rho^{-8}$ for a rest site.

For a nonnegative function $L$ of $t$, put
$$
 I(L)=\frac{1}{z_0}\max\left(\int q_b L,\int q_b f_- L\right),\qquad
 J_-(L)=\max_{j=0,1}\frac{\int q_b x_-^j L}{P_j},
$$
$$
 X_*=\frac{1}{z_0}\max(P_0,\int p f_+),\quad
 Y_*=X_*+I(1),\quad \Delta=J_-(1).
$$
All these are upper bounds, so the maxima can be taken after integration. Take $s_{\max}\ge\max_i s_i$ and $v\ge\max_i |m_i|$ over **both** types of rest site, even if one type is absent. Define
$$
 \kappa(t)=\min\{1,\ t^2+(1-t^2)[2|t|v+(1+2|t|)s_{\max}]\}.
$$
For a plus rest site with variable $T'$ we have $\mathbb E K(t,T')^2\le\kappa(t)$. Use
$$
 1-K(t,T')^2=(1-t^2)(1-T'^2)/(1-tT')^2
 \ \ge\ (1-t^2)(1-T'^2)(1+2tT')
$$
and $|\mathbb E T'^3|\le\mathbb E T'^2$.

Use the following two functions,
$$
 L_1=\kappa^{\lfloor(n_0-3)/2\rfloor},\qquad
 L_2=\begin{cases}
 (\kappa+\Delta)^{\lfloor(n_0-4)/2\rfloor}&\kappa+\Delta\le1,\\
 e^{m\Delta/2}&\text{otherwise}.
 \end{cases}
$$
Using the second branch of $L_2$ anywhere is safe. Write $S_-$ for the upper bound in (8) below. The error bound is
$$
\begin{aligned}
 \eta={}& 2m\,S_- X_*^2/P_1\\
 &+ 2X_* I(L_1)+X_*^2 m J_-(L_1)\\
 &+\tfrac12\big(2 I(L_2)+Y_* m J_-(L_2)\big)^2,\qquad
 \eta_j=R^j\eta\quad(j=0,1,2).
\end{aligned}\qquad\text{(7)}
$$

To see this, sum the following three contributions in absolute value.

* **All plus.** Replacing a product of marked signs by one makes an error at most twice the sum of their negative indicators. Integration of each such indicator contributes $\int p\max(0,-x)/P_1$. There are at most $m_*$ of these. Both distinguished factors together cost at most $X_*^2$ after normalizing the tests.
* **Exactly one minus.** Select that site. Retain its $K$ factors with all plus rest sites. Each costs at most $\sqrt{\kappa}$ by Cauchy–Schwarz and there are at least $N-3$ of them. We have either two choices of distinguished site or $m_*$ choices of rest site. This gives the second line, with the powers of $\rho$ discussed below.
* **At least two minus.** Sum over unordered pairs of selected minus sites. For fixed selected variables $t,t'$, sum both possible signs at every unselected rest site. The cost there is at most
$$
 \sqrt{\kappa(t)\kappa(t')}+\Delta\rho^{-8}
 \le \sqrt{(\kappa(t)+\Delta\rho^{-8})(\kappa(t')+\Delta\rho^{-8})}.
$$
Indeed the plus integral uses Cauchy–Schwarz on the two retained $K$ factors. The minus integral uses its mass bound. The number $p_*$ of such sites lies between $N-4$ and $m_*$. The factor per selected site after this multiplication is bounded by $L_2$, since for the second branch
$$
 (\kappa+\Delta\rho^{-8})^{p_*/2}\le e^{p_*\Delta\rho^{-8}/2}\le e^{m\Delta/2}.
$$
Every unselected distinguished site costs at most $Y_*$. Thus before the powers of $\rho$, the three pair types cost at most $I(L_2)^2$, $2mY_* I(L_2)J_-(L_2)$ and $m^2Y_*^2 J_-(L_2)^2/2$. Their sum is bounded by the last line of (7).

In these bounds undo the normalization of $j$ tests by multiplying by $\rho^j R^j$. The first line is for up to two such tests and requires care with the cap. In fact, for the all-plus correction one needs
$$
 S_-\ \ge\ \rho^4\int p\max(0,-x) .\qquad\text{(8)}
$$
This covers both $\rho^j$ and $m_*/m\le\rho^2$. For the other two lines one selected minus contributes a factor at most $\rho^{-7}$ and two contribute a factor at most $\rho^{-14}$. These more than cover $\rho^j$ and up to two factors $\rho^2$ from site choices. This proves (7) with (8).

## 5. From the four norms to a local determinant

Divide the four bounds in the table, in order, by $w_0$ to obtain $c_0,d_0,a_0,b_0'$ and set $\epsilon_j=\eta_j/w_0^2$. For the norm with weight $W/w$, these four numbers still bound the norms of $C-1,E,A,B-1$, since $W\le1$ and $w\ge w_0^2$. In particular $C$ has norm between $1-c_0$ and $1+c_0$, and similarly for $B$.

Define
$$
 Z_0=(1-c_0)^2-d_0^2-\epsilon_0,\quad
 \mathcal M=(1-b_0')^2-a_0^2-\epsilon_2,\quad
 T_0=\frac{(1+c_0)a_0+d_0(1+b_0')+\epsilon_1}{Z_0},
$$
$$
 Q=\frac{(1+b_0'+T_0 d_0)^2+\epsilon_2+2T_0\epsilon_1+T_0^2\epsilon_0}{Z_0},
 \qquad R_0=\frac{N\lambda}{r},
 \qquad \mathcal G=Q\left(\frac{R_0}{1-R_0 T_0/n_0}\right)^2 .
$$
The computation in §6 proves $c_0,b_0'<1$, $Z_0>0$, $1-R_0 T_0/n_0>0$, and
$$
 \mathcal M>1/6,\qquad \mathcal G<19/20.\qquad\text{(9)}
$$

From (5) and (7) we have $Z/w\ge Z_0$, $H_2/w\le-\mathcal M$, and $|\theta|\le T_0$ for $\theta=H_1/Z$, by Cauchy–Schwarz. For a sharp upper bound use the exact combination
$$
 Z\left(\theta^2-H_2/Z\right)=-H_2+2\theta H_1-\theta^2 Z .
$$
Its main term is $\mathbb E W[(B-\theta E)^2-(A-\theta C)^2]$. Drop the subtracted square and apply the triangle inequality. Including all three errors gives
$$
 0<\theta^2-H_2/Z\le Q .
$$
Inserting this in (4) proves
$$
 0<N^2\left(1-\frac{b_k b_{k+2}}{b_{k+1}^2}\right)
 =\frac{N^2\lambda^2(\theta^2-H_2/Z)}{(r+\lambda\theta)^2}
 \le\mathcal G<1.
$$
This completes the analytic argument subject to the scalar checks.


## 6. Certification on a compact interval

This section specifies the computer-assisted part of the uniform proof. [uniform.cpp](uniform.cpp) with [intervals.h](intervals.h) checks the entire interval, including its small-$a$ end. [bands.txt](bands.txt) records the results. All arithmetic deciding a bound is integer arithmetic.

### Enclosures and scaling

For $\delta=-1/4$ use $151$ closed intervals $[i/1000,(i+1)/1000]$ starting at $i=0$, and for $\delta=17/20$ use $147$. The larger ranges include some points that do not correspond to admissible integers. Every admissible case is included. Use
$$
 N a^2=D+a^2,\qquad m_* a^2=D-a^2,\qquad
 N_b=(1-b)/(2b^2)+1-\delta.
$$
Take $n_0$ to be the maximum of 20 and the floor of a lower bound for $N_b$. This works because $N_b\le N$. Use an upper bound on $\max(18,N_b-2)$ for $m$ when the box is above $1/50$. Otherwise take $m=1250$ since $m_*/\rho^2=(D-a^2)/b^2\le1/(2b^2)$. We check $m\Delta/2\le1$.

Integrals use boxes of width $1/400$ for $-12\le h\le12$. Multiply an interval enclosure of the integrand by the width, then add. Skip intervals wholly below $ah=-1/2$. For boxes crossing that boundary restrict $ah$ to the allowed range and include zero in the density enclosure. This handles an integration domain depending on the parameter. In the code the cell fields `g,p,q` include the width and represent $g,p,q_b$. When $b=a$ the exponent $-1/(2b)-h$ is nonpositive on the domain. When $b>a$ it is negative everywhere on the grid. This justifies clipping the upper bound at zero there.

Use $v'=ah$ and
$$
 \mathcal L(v')=\frac{v'-\log(1+v')}{(v')^2},\qquad
 g=\exp(-h^2/2-\delta v'-D h^2\mathcal L(v')).
$$
The removable value at zero is $1/2$. The identity follows from $(N-1)a-c=-\delta a$. It avoids subtracting singular terms.

The following formulas avoid cancellation when computing the small means. With $h_0=-1/(2a)$, let
$$
 R_g=\int g t/a^2=\frac{-\delta z_0+g(h_0)/a-\int g h u}{1+D}.
$$
Indeed $g'/g=-h-\delta a-(N-1)a t$ and $h/a=t/a^2+h u$. For $a<1/25$, $g(h_0)/a\le e^{17/40-1/(8a^2)}/a<2^{-48}$ by monotonicity of the upper bound there. Otherwise use
$$
 g(h_0)/a=a^{-1}\exp\left(\delta/2-(1/8+D\mathcal L(-1/2)/4)/a^2\right).
$$
We have
$$
 R_p=\int p t/a^2=R_g+\int g\,t u^2\frac{e^{t^2/2}-1}{t^2}.
$$
The last quotient is between $1/2$ and $13/20$ by its power series. Thus the scaled rest means $m_i/a^2$ are enclosed by using
$$
 \frac{R_p}{P_0},\qquad
 \frac{(1-a)R_p+2\int p h u+[-2 S_-/b^2,0]}{P_1}
$$
for types zero and one respectively. In the second expression $|x|-x=2\max(0,-x)$, $t\le0$ whenever $x<0$, and (8) suffices. Compute $s_i/a^2$ from $u^2$. Use $m_*a^2$ for the sums of scaled means and second moments, and $a^2$ for individual bounds. For the distinguished moments use
$$
 \ell=\int g h u/z_0-\bar h a R_g/z_0,\quad
 ar=(1-a)/2+a\bar h,\quad
 R_0=(D+a^2)\ell/(ar),\quad
 Ft=(h-\bar h)u/\ell .
$$
In particular neither $F$ nor $1/a$ is needed in the grid quadrature.

### Tails

Each integral accumulator starts with $[-2^{-48},2^{-48}]$ to cover the combined omitted tails of that integral. We give details to make this allowance reproducible.

For $H'=|h|\ge12$, we have $|u|\le2H'$, $|t|\le1$, $|x|,x_-\le H'$, and
$$
 g\le e^{-(H')^2/2+0.13 H'},\qquad
 p,\ q_b\le 2e^{-(H')^2/2+1.13 H'} .
$$
Here $\mathcal L\ge0$ and $|\delta|a<0.13$. When $x<0$ we have $1/a<1+2H'$ and hence $\rho^4\le (H')^4$. On the grid $x<0$ is impossible if $a\le1/50$. Thus the grid sum for `small` with its upper tail allowance encloses the right side of (8) from above, using $\rho=1$ wherever this grid integrand can be nonzero. The first pass accumulates $g$ times $1,h,hu,u^2$, the correction to $R_g$, $p$ times $hu, |x|^j, |x|^ju^2$, the small negative part, and $q_b$ times $1,x_-$. These tail integrands are bounded in absolute value by
$$
 10^4 (H')^4 \exp(-(H')^2/2+1.13 H').\qquad\text{(10)}
$$
For the small part use $\max(0,-x)\le a$ on the allowed domain. The first pass establishes $\ell>1/2,\ |\bar h|<1,\ m\Delta/2\le1$. This also gives (10) for the second pass. Indeed $|Ft|\le4(H'+1)H'$, $f_+\le2(H'+1)$, $f_-\le 100(1+H')$, and $L_1,L_2\le e$. The remaining factors have absolute value at most one, apart from the densities and the $x_-$ already bounded. These estimates hold for the true integrals independently of cell overestimation.

The logarithmic derivative of (10) with respect to $H'$ is at most $-10$ for $H'\ge12$. Twice its value at 12 divided by 10 is less than $2^{-48}$, even using $e^{58}>2^{80}$ (for instance $e^{0.7}>2$ by four Taylor terms). This proves all the tail allowances.

### Arithmetic and replay

An interval endpoint is a signed integer times $2^{-48}$. Addition and subtraction are exact. Multiplication takes the least and greatest of four signed 128-bit products and rounds out by arithmetic shifts. Division by a positive interval uses the sign of each numerator endpoint to select its denominator and rounds using quotient and remainder. Range checks exclude narrowing overflow and the most negative 64-bit endpoint. Square root uses an integer binary search with the upper endpoint rounded up. The exponential uses degree 12 Taylor at $x/1024$ for $|x|\le256$, with a unit of error in the last place since $2/(4^{13}13!)<2^{-48}$, then raises to power 1024. For $w'=v'/(2+v')$ use
$$
 \mathcal L(v')=\frac1{2+v'}-
 \frac{2w'}{(2+v')^2}\sum_{j=0}^\infty\frac{(w')^{2j}}{3+2j}.
$$
This is the series for twice the inverse hyperbolic tangent in the logarithm. The code checks $|w'|\le1/2$ and after 24 terms bounds the residual between zero and $2(w')^{48}$.

The following correspondence locates the inequalities in the program. Upper endpoints can replace nonnegative majorants throughout. The expressions defining the majorants themselves are evaluated on intervals before taking the indicated endpoints.

| Code | Mathematical quantity |
|---|---|
| `D,N,M,bounds,lo,m` | $D,Na^2,m_*a^2,N_b,n_0,m$ |
| `z,zh,zhu,zu2,raw,corr,mag` | $z_0,\int gh,\int ghu,\int gu^2,R_g,R_p-R_g,\int phu$ |
| `mass,flip,t2` | $P_j,\int q_b x_-^j,\int p |x|^j u^2$ |
| `mmax,smax` | maximum absolute mean and maximum second moment, both divided by $a^2$ |
| `K,L,tail2` | $K_0,K_1,e^{2U}(e^V-1-V)$ |
| `C,E,A,B` after `norm` | the four upper bounds in §3 before division by $w_0$ |
| `k,diff,one,two` | $\kappa,\Delta$, integrals for $L_1,L_2$ with multipliers $1,x_-,f_-$ |
| `X,Y,err,err1,err2` | $X_*,Y_*,\eta_0,\eta_1,\eta_2$ |
| `W0,Z0,margin,tmax,Q,ratio,gap` | $w_0,Z_0,\mathcal M,T_0,Q,R_0,\mathcal G$ |

The check asserts positivity of denominators, the auxiliary bounds and (9) on every box. In `bands.txt` the first two columns are $i$ and the half-range flag (zero for the first case). The next six integers divided by $2^{48}$ give a lower bound on $\mathcal M$, then upper bounds on $\mathcal G,\eta_2,J,V,R_0$. The least margin bound is above $0.176$ and the largest gap factor bound is below $0.942$. The output is compared byte for byte on replay.


## 7. Small dimensions

For $3\le N\le19$ compute the polynomial $\sum_k\binom Nk b_k Y^k$ by processing the cliques one at a time. A remaining clique has load $p$ if it must cover $p$ specified junctions to cliques already processed. All its other junctions to processed cliques are forbidden. Only the sorted list of loads matters, since the unprocessed junctions form the complete system on the remaining labels, and the previously specified vertices are interchangeable inside each clique.

Remove the smallest load $p$. Choose the subset of remaining neighbours required to cover their junction to this clique. Increment their loads. At the other $t$ junctions this clique may cover or skip. Define $C(p,0)$ to be the pairing count on $p$ items and $C(p,t+1)=C(p,t)+C(p+1,t)$. This chooses which optional vertices to pair along with the forced ones. Multiply the continuation polynomial by
$$
 C(p,t)+Y C(p+1,t).
$$
Sum over the subsets, using multiplicity $\binom gu$ when $u$ of a group of $g$ equal loads are incremented. The empty list contributes 1. Every matching is recovered once, as the required cover choices and all local pairings are uniquely determined.

[enumerate.cpp](enumerate.cpp) encodes sorted loads $p_j$, starting at $j=0$, by set bits $p_j+j$. These are strictly increasing, and consecutive runs represent equal loads. Removing the lowest set bit and shifting right implements deletion. A run of length $g$ starting at bit $l$ becomes bits $l$ to $l+g$ inclusive except $l+g-u$, by incrementing the last $u$ of the group. Distinct runs remain disjoint. From $N$ zero loads, no bit ever exceeds $N-1$, as every deletion allows at most one increment per remaining clique. The same memoized continuation may therefore be shared across all sizes. The group multiplicities have product at most $2^{18}$. All local coefficients are bounded by the total matchings of $K_{19}$, checked below $2^{40}$. Their calculation by the displayed recurrence fits in 64 bits. Polynomial coefficients use arrays of 64-bit limbs with 128-bit multiply-add and a checked capacity of 18 limbs. One product of two limbs plus an incoming carry and an existing limb fits in 128 bits.

[check.py](check.py) verifies every polynomial coefficient by multiplication against the rows in [certificate.json](certificate.json), indexed by $d=N-1$, then checks positivity and (1) with integers. It checks (2) as well for $N\ge7$. The comparison with the overlapping base data is an extra check. [small.py](small.py) provides a slower independent implementation of the same recurrence with tuple states, deletion of the **largest** load and evaluation at $Y=2^s$, where $s=N(N+1)\lceil\log_2(2N-1)\rceil/2$. Each vertex has at most $2N-1$ choices to specify a partner or stay unmatched. Since $2N-1$ is odd and greater than one, the total number of matchings is strictly less than $2^s$. Thus the digits are the coefficients.

## 8. Propagation and the entropy limit

For completeness we recall the argument from the [refereed base proof](base/proof.md), including its allocation lemma. At a gluing, allocate each unordered pair as a ball which may go to either endpoint or be skipped. Write $x_i$ for the number allocated to $i$. A matching restricts to a matching in each copy and the allocation records which copy, if any, covers each junction. Conversely these data give a matching by union because no junction is used twice. Hence for a row $v$ and its successor $v'$,
$$
 v'(|T|)=\sum_{\text{allocations}}\prod_i v(x_i+{\bf1}_{i\in T}).\qquad\text{(11)}
$$

### Allocation comparison

For any sublist $B$ of balls allow also forbidden destinations, keeping the skip option. Write $Z_B(F)=\sum F(x)$ over allocations, $S_iF(x)=F(x+e_i)$. For positive product weights $F(x)=\prod_i w_i(x_i)$ with nonincreasing successive ratios $r_i(k)=w_i(k+1)/w_i(k)$,
$$
 Z_B(S_j S_i F)Z_B(F)\le Z_B(S_i F)Z_B(S_j F) .\qquad\text{(12)}
$$
This includes $i=j$.

Induct on list length. On any shorter list the inequality also holds with $F$ replaced by $C_k=F{\bf1}_{x_i=k}$. Multiply the weight by $t^{|x_i-k|}$, which has nonincreasing ratios for $0<t\le1$, and let $t$ decrease to zero in the finite sums. The cut is shifted along with the function. Put $P_L(k)=Z_L(C_k),\ Q_L(k)=Z_L(S_j C_k)$, omitting $L$ for the full list. Applying (12) on $L=B-b$ to $j$ and each possible destination of $b$, then including the skip term, gives
$$
 Q(k)P_L(k)\le Q_L(k)P(k).
$$
Sum this over deletions of a ball that can go to $i$. Marking a ball in bin $i$ and removing it gives, for the same deletions,
$$
 (k+1)P(k+1)=r_i(k)\sum_L P_L(k),\qquad
 (k+1)Q(k+1)\ge r_i(k)\sum_L Q_L(k).
$$
The second count omits marks on the extra prescribed ball when $i=j$. These arguments apply to the empty list as well. Thus $Q(k)P(k+1)\le Q(k+1)P(k)$. The support of $P$ is an initial interval by skipping, so $Q(k)P(t)\le Q(t)P(k)$ for $t>k$. The right side of (12) minus its left side equals
$$
 \sum_{k<t}(r_i(k)-r_i(t))(Q(t)P(k)-Q(k)P(t))\ge0 ,
$$
closing the induction.

For $i=j$ strictness follows from $r_i(0)>r_i(1)$ by the term $(0,1)$, since $P(0)>0$, $Q(0)=0$, $Q(1)>0$. For distinct $i,j$ with both first drops strict and a common ball, delete that ball. The comparison at $k=0$ is strict by the destination $j$ term, which uses the just-proved strict self-comparison at $j$ with destinations $i$ forbidden. The marking argument then gives $Q(0)P(1)<Q(1)P(0)$, so again the $(0,1)$ term is positive.

### Applying the comparison

Extend a positive log-concave row by repeating the last ratio. In (11) take the displayed product as $F$ and choose distinct $i,j$ outside $T$. Shifts at these indices add the corresponding outer corners. All arguments used for (11) are at most $N$. Hence (12) proves log-concavity of $v'$, strictly if the first drop of $v$ is strict. Positivity follows by skipping. This propagates (1)'s strict minors to every stage.

Let $\alpha,\gamma$ be the first and last successive ratios of $v$. Every ratio of $v'$ is a weighted mean of $v(x_i+1)/v(x_i)$, with $i$ outside the prescribed set. The all-skip allocation and sending exactly one ball to $i$ give strict inclusion in $(\gamma,\alpha)$ when the first drop is strict. Also $v(0)\gamma^k\le v(k)\le v(0)\alpha^k$. Formula (11) respects entrywise order and sends $a r^k$ to $a^N(1+2r)^e r^k$. Consequently
$$
 f_m^N(1+2\gamma_m)^e\le f_{m+1}\le f_m^N(1+2\alpha_m)^e.
$$
Since $2e=N(N-1)$, substitution and strict nesting of the ratios give $L_m<L_{m+1}$ and $U_{m+1}<U_m$. The endpoints have a common limit since $U_m-L_m\le N^{-m}\log((1+2\alpha_1)/(1+2\gamma_1))$. The same limit holds for $2\log f_m/N^{m+1}$ and for $\log M_m/V_m$ by $f_m\le M_m\le f_m(1+\alpha_1)^N$ and $2V_m/N^{m+1}\to1$. This proves both strict bounds.

Finally, under the probability proportional to $F$ write $R_i=v(x_i+1)/v(x_i)$ for two indices $i,j$ outside $T$ and $b=\mathbb E R_i=\mathbb E R_j=v'(k+1)/v'(k)$ with $k=|T|$. By (11), $\mathbb E R_i R_j=v'(k+2)/v'(k)$. For $c=\gamma$ and $c=\alpha$ we have $\mathbb E(R_i-c)(R_j-c)\ge0$, so
$$
 b^2-\mathbb E R_iR_j\le\min((b-\gamma)^2,(b-\alpha)^2)
 \le(\alpha-\gamma)^2/4 .
$$
Divide by $b\ge\gamma$ and sum the $N-1$ drops. Since $\gamma_{m+1}\ge\gamma_m$, the quantity $q_m=(N-1)(\alpha_m-\gamma_m)/(4\gamma_m)$ satisfies $q_{m+1}\le q_m^2$. By (1), $q_1\le1/4$. Applying $\log(1+x)\le x$ to the endpoint difference gives $U_m-L_m\le4q_m/((N-1)N^m)$, as required. $\square$

