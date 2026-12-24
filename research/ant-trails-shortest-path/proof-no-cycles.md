# Proofs: networks without directed cycles

> **Status: AI-generated, read by AI referees, no human review, no Lean.** An AI agent (Claude) wrote these proofs. Two separate AI referees (also Claude) read the author's text and found no mathematical error: one read S1, S2, S3, R and T ([report](audit/AUDIT-2.md)), the other read P ([report](audit/AUDIT-3.md)). The text here was rewritten for this page with the same constants and steps, and no referee has read it in this form.

This file is about a mathematical model, not about real ants. The model, the conventions, the scaling and the words *survival*, *share*, *best path* and *lossy cycles* are those of [proof.md](proof.md), section 0. As there, $`\varepsilon=1-\delta`$, scaled pheromone is used (equation (0.1)), $`\phi_u=F_u/\mathrm{out}_u`$ and $`\beta_v=B_v/\mathrm{in}_v`$. "Log" is the natural logarithm.

**Contents.** [P. Blocks in series, small evaporation, any losses](#p-blocks-in-series-small-evaporation-any-losses) · [S. Bypasses that may branch](#s-bypasses-that-may-branch) · [R. Tied paths](#r-tied-paths) · [T. An inflow that varies periodically](#t-an-inflow-that-varies-periodically) · [Weakest steps](#weakest-steps) · [Checks by program](#checks-by-program)

**What is open.** The conjecture for all networks without directed cycles. The smallest open network is $`s\to v\to d`$ with the two bypasses $`s\to x\to v`$ and $`v\to y\to d`$. By P it is settled for $`\delta\ge0.93`$. For $`\delta<0.93`$ it is open when the losses are close to a tie.

---

## P. Blocks in series, small evaporation, any losses

**The networks.** $`P^*`$ is a directed path from $`s`$ to $`d`$ with *blocks* on disjoint intervals. The end of one block may be the start of the next. A block runs from a vertex $`l`$ to a vertex $`r`$ of $`P^*`$. In it $`P^*`$ has a *stretch* of $`L\ge1`$ edges. Beside it there are $`k\ge1`$ *bypasses*: directed paths from $`l`$ to $`r`$ with $`H_1,\dots,H_k`$ edges. The stretch and the bypasses share only $`l`$ and $`r`$, and there are no parallel edges. So bypasses do not branch. There is nothing else in the network, and it has no directed cycle.

Let $`\Lambda`$ be the number of edges of a longest $`s`$-$`d`$ path. Let $`\mu_0`$ and $`\mu_j`$ be the product of the survivals of the interior vertices of the stretch and of bypass $`j`$ (1 for a single edge). The *gap* of bypass $`j`$ is $`G_j=\log(\mu_0/\mu_j)`$. Every $`l`$ and every $`r`$ is a cut vertex: all ants pass it.

**Theorem P.** Let $`c=\frac12`$ if every block has one bypass, and $`c=1`$ otherwise. Put $`\omega_0=\varepsilon(1-\varepsilon)^{-(2\Lambda-1)}`$ and assume

```math
4\,c\,\omega_0\,\Lambda^2<1.\qquad\text{(P.1)}
```

It is enough that

```math
\varepsilon\le\frac1{3\Lambda^2}\ \text{ (one bypass per block)},\qquad\text{or}\qquad \varepsilon\le\frac1{6\Lambda^2}\ \text{ (several)}.\qquad\text{(P.2)}
```

Then from every start with positive pheromone on all edges the shares on $`P^*`$ tend to 1, in each of these cases:

* **(a)** constant inflows $`f,b>0`$, and all $`G_j>0`$ (so $`P^*`$ is the unique best path);
* **(b)** inflows $`fA^t`$ and $`bA^t`$ with $`f,b>0`$, $`A>1`$, no leakage, and every bypass longer than its stretch (so $`P^*`$ is the unique shortest path); **here $`\varepsilon`$ means $`1-\delta/A`$**;
* **(c)** inflows $`f+f_1t`$ and $`b+b_1t`$ with $`f,b,f_1,b_1>0`$, and all $`G_j>0`$;
* **(d)** the inflows of (c), no leakage, and every bypass longer than its stretch.

**What it says and what it does not say.**

* The bound on $`\varepsilon`$ depends only on $`\Lambda`$. It does not depend on the inflows, on the start, or on how close the losses are to a tie. Theorem D of [proof.md](proof.md) and Theorem S3 below have bounds that get worse near a tie.
* The class of networks is smaller than in D and in S3: bypasses may not branch or overlap.
* For two parallel paths this is the theorem of the source, which holds for every $`\delta`$. More generally, for one block from $`s`$ to $`d`$, constant inflow or growth by a factor, Theorems E1 and E4 already give every $`\delta`$. The new content is several blocks in series, and blocks at interior places.
* The convergence in (d) is slow: $`X`$ and $`Y`$ below grow only like a constant times $`\log t`$, so the shares of the bypasses fall like a power of $`1/t`$, with a small exponent for small $`\varepsilon`$.

**Corollary P1 (the smallest open network).** On $`s\to v\to d`$ with $`s\to x\to v`$ and $`v\to y\to d`$, let $`\delta\ge0.93`$. Then the shares on $`P^*`$ tend to 1 for all constant inflows $`f,b>0`$ and all survivals $`0<m_v\le1`$, $`0<m_x,m_y<1`$, from every start with positive pheromone on all edges. The same proof covers the four cases of the theorem; in case (b) the condition is $`1-\delta/A\le0.07`$. The value $`\delta=0.9`$ of the simulations in the paper is **not** covered for this network near ties.

### Lemma P0. A bound on φ and β

**Lemma P0.** Let $`G`$ have no directed cycle, let every vertex lie on an $`s`$-$`d`$ path, and let the inflows be positive with $`F_s(t+1)/F_s(t)\to1`$ and $`B_d(t+1)/B_d(t)\to1`$. Let $`h(v)`$ be the largest number of edges of a path from $`s`$ to $`v`$, and $`h'(v)`$ of a path from $`v`$ to $`d`$. Then

```math
\limsup_{t\to\infty}\phi_v(t)\le(1-\varepsilon)^{-2h(v)}\ (v\ne d),\qquad \limsup_{t\to\infty}\beta_v(t)\le(1-\varepsilon)^{-2h'(v)}\ (v\ne s).
```

*Proof.* We prove the first half; the second is its mirror image. For $`s`$: $`\mathrm{out}_s(t+1)\ge(1-\varepsilon)\mathrm{out}_s(t)+\varepsilon F_s(t)`$. So $`g=\mathrm{out}_s/F_s`$ satisfies $`g(t+1)\ge[(1-\varepsilon)g(t)+\varepsilon]\,F_s(t)/F_s(t+1)`$, and $`\liminf g\ge1`$.

Let $`v\ne s,d`$. The forward ants on the in-edges of $`v`$ at time $`\tau`$ number $`F_v(\tau+1)/m_v`$, and the backward ants on the out-edges of $`v`$ at time $`\tau`$ number $`B_v(\tau+1)/m_v`$. Solve (0.1), summed over the in-edges and over the out-edges:

```math
\begin{aligned}
\mathrm{in}_v(t)&=(1-\varepsilon)^t\,\mathrm{in}_v(0)+\varepsilon\sum_{i=1}^{t}(1-\varepsilon)^{i-1}\Bigl[\frac{F_v(t+1-i)}{m_v}+B_v(t-i)\Bigr],\\
\mathrm{out}_v(t+1)&=(1-\varepsilon)^{t+1}\mathrm{out}_v(0)+\varepsilon\sum_{i=1}^{t+1}(1-\varepsilon)^{i-1}\Bigl[F_v(t+1-i)+\frac{B_v(t+2-i)}{m_v}\Bigr].
\end{aligned}
```

For $`1\le i\le t-1`$ the number $`B_v(t-i)`$ occurs in the second line with the factor $`\varepsilon(1-\varepsilon)^{i+1}/m_v`$, and in $`m_v\,\mathrm{in}_v(t)`$ with $`\varepsilon(1-\varepsilon)^{i-1}m_v`$. So $`m_v\,\mathrm{in}_v(t)\le(1-\varepsilon)^{-2}\,\mathrm{out}_v(t+1)+h_v(1-\varepsilon)^t`$ with a constant $`h_v`$. Since $`F_v(t+1)\le m_v\,\mathrm{in}_v(t)\max_u\phi_u(t)`$, where $`u`$ runs over the tails of the in-edges of $`v`$,

```math
\phi_v(t+1)\le\Bigl[(1-\varepsilon)^{-2}+\frac{h_v(1-\varepsilon)^t}{\mathrm{out}_v(t+1)}\Bigr]\max_u\phi_u(t).
```

The number $`\mathrm{out}_v(t)/(1-\varepsilon)^t`$ never decreases. If it tends to infinity, the bound passes from the $`u`$ to $`v`$, because $`h(v)\ge h(u)+1`$. If it stays bounded, then $`\log\mathrm{out}_v(t+1)-\log\mathrm{out}_v(t)\ge\log(1-\varepsilon+\varepsilon\phi_v(t))`$ shows that the sum over $`t`$ of $`\log\bigl(1+\varepsilon\phi_v(t)/(1-\varepsilon)\bigr)`$ is finite. So $`\phi_v\to0`$. Induction along the acyclic order proves the lemma. ∎

### P.1 An exact formula

Fix a bypass $`j`$ of a block from $`l`$ to $`r`$. Let $`p_0,p_j`$ be the pheromone on the first edge of the stretch and of the bypass, and $`\bar p_0,\bar p_j`$ on their last edges. Put

```math
X=\log\frac{p_0}{p_j},\qquad Y=\log\frac{\bar p_0}{\bar p_j},\qquad Z=Y-X .
```

$`X`$ and $`Y`$ belong to $`j`$; we write $`X_j,Y_j`$ if needed. Let $`\lambda_i`$ be the share of $`p_i`$ in $`\mathrm{out}_l`$, and $`\rho_i`$ the share of $`\bar p_i`$ in $`\mathrm{in}_r`$. Let $`a`$ and $`b_j`$ be the backward flow on the first edge of the stretch and of the bypass, each divided by the pheromone on that edge. By (0.2)

```math
X(t+1)-X(t)=\log\frac{1-\varepsilon+\varepsilon(\phi_l+a)}{1-\varepsilon+\varepsilon(\phi_l+b_j)} .\qquad\text{(P.3)}
```

The interior vertices of stretch and bypass have one in-edge and one out-edge. For $`t\ge\Lambda`$ all ants present at time 0 have left, as there is no cycle. So

```math
a\,p_0=\mu_0\,\rho_0(t-L+1)\,B_r(t-L+1),\qquad b_j\,p_j=\mu_j\,\rho_j(t-H_j+1)\,B_r(t-H_j+1).
```

With $`\bar p_0/\bar p_j=\rho_0/\rho_j`$ at time $`t`$ this gives

```math
\begin{aligned}
\log\frac{b_j}a&=-(G_j+Z(t))+\theta(t),\\
\theta(t)&=\log\frac{\rho_j(t-H_j+1)}{\rho_j(t)}-\log\frac{\rho_0(t-L+1)}{\rho_0(t)}+\log\frac{B_r(t-H_j+1)}{B_r(t-L+1)} .
\end{aligned}\qquad\text{(P.4)}
```

At the other end, with forward ants, the same holds with $`-Z`$ in place of $`Z`$ and with another error $`\hat\theta`$. We call $`\theta`$ and $`\hat\theta`$ the *lag errors*: they are there only because the ants on the stretch and on the bypass left $`r`$ (or $`l`$) at different times.

*From logarithms to steps.* We have $`|a-b_j|\le\max(a,b_j)\,|\log(a/b_j)|`$, and numerator and denominator in (P.3) are at least $`1-\varepsilon`$. The numbers $`a`$ and $`b_j`$ are values of $`\beta`$ at the heads of edges out of $`l`$. These heads are at most $`\Lambda-1`$ edges away from $`d`$. By Lemma P0, $`\limsup\beta\le(1-\varepsilon)^{-2(\Lambda-1)}`$ there, and the same for $`\phi`$ at the other end. Fix $`\omega>\omega_0`$ that still satisfies $`4c\,\omega\Lambda^2<1`$. Then from some time on

```math
X(t+1)-X(t)=w_1\,(G_j+Z-\theta),\qquad Y(t+1)-Y(t)=w_2\,(G_j-Z-\hat\theta),\qquad 0\le w_1,w_2\le\omega .\qquad\text{(P.5)}
```

(If the bracket is 0, so is the left side, and the weight may be chosen freely in $`[0,\omega]`$.) As $`\Lambda\ge2`$ and $`c\ge\frac12`$, we have $`\omega<1/(4c\Lambda^2)\le\frac18`$, so $`w_1+w_2\le\frac14`$.

### P.2 The lag error

Let $`M(t)`$ be the largest absolute change of $`X`$ or $`Y`$ in one step, over all bypasses of all blocks and the steps $`\tau\to\tau+1`$ with $`t-\Lambda\le\tau<t`$.

**Claim.** $`|\theta|`$ and $`|\hat\theta|`$ are at most $`c\,\Lambda^2M(t)`$, plus the inflow term below.

*Shares.* $`\rho_0=1/(1+\sum_ie^{-Y_i})`$, so $`\log\rho_0`$ changes by at most $`M`$ per step. $`\rho_j=e^{-Y_j}\rho_0`$, so $`\log\rho_j`$ changes by at most $`2M`$. If the block has one bypass, $`\rho_1=1/(1+e^{Y_1})`$, and $`M`$ is enough. In both cases a share changes by at most $`2cM`$ in the logarithm.

*Flows.* Let $`n`$ be the number of blocks to the right of $`r`$. $`B_r(t)`$ is a sum over the paths from $`r`$ to $`d`$. Each term is the inflow at $`d`$ some steps earlier, times the survival, times at most $`n`$ shares at earlier times, all within $`\Lambda`$ steps. So with constant inflow $`|\log B_r(t+1)-\log B_r(t)|\le2c\,nM`$.

*Counting.* Let $`h=\max(L,H_j)`$. The first two terms of $`\theta`$ are together at most $`2\cdot2c(h-1)M`$, and the third at most $`2c(h-1)nM`$. So $`|\theta|\le4c(h-1)(1+n)M`$. Every block contains a path of at least two edges, so $`h+2n\le\Lambda`$. Hence for $`\Lambda\ge3`$

```math
(h-1)(1+n)\le\frac{(h-1)(\Lambda-h+2)}2\le\frac{(\Lambda+1)^2}8\le\frac{\Lambda^2}4 .
```

For $`\Lambda=2`$ we have $`h=2`$, $`n=0`$, and the value is $`1=\Lambda^2/4`$. So $`|\theta|\le c\Lambda^2M`$. The other end is the mirror image.

*Inflow term.* In case (b) there is none: after the rescaling of E4 the inflow is constant. In (c) and (d) each inflow grows by the factor $`1+\frac1t+O(\frac1{t^2})`$ per step, so $`\theta`$ gets the extra term $`-(H_j-L)/t+O(1/t^2)`$, and $`\hat\theta`$ the same.

### P.3 Proof for (a), (b) and (c)

In case (b) rescale as in Theorem E4 of [proof.md](proof.md): the inflow becomes constant, every interior vertex gets the survival $`1/A`$, and $`\varepsilon=1-\delta/A`$. Then $`G_j=(H_j-L)\log A>0`$. So in all three cases $`G_j>0`$, and the inflow term tends to 0.

**Step 1. Z is bounded, and the weights are bounded below.** By (P.5)

```math
Z(t+1)=(1-w_1-w_2)Z+w_2(G_j-\hat\theta)-w_1(G_j-\theta),
```

so $`|Z(t+1)|\le(1-w_1-w_2)|Z|+(w_1+w_2)\bigl(G_j+\max(|\theta|,|\hat\theta|)\bigr)`$. By (P.3) and Lemma P0 the steps of $`X`$ and $`Y`$ are bounded, so $`\theta,\hat\theta`$ are bounded, and so is every $`Z`$.

$`\lambda_0`$ and $`\rho_0`$ are the same function of the $`X_i`$ and of the $`Y_i`$. So $`\rho_0/\lambda_0`$ is bounded below. The flow $`B_r`$ is at least the inflow at $`d`$, at most $`\Lambda`$ steps earlier, times the smallest survival of a path, because every backward ant passes $`r`$. And $`\mathrm{out}_l`$ is at most a constant times the inflow, because at most $`\Lambda`$ cohorts of each kind are at a vertex at the same time. (In (c) both inflows grow linearly, so they are comparable.) So $`a\ge\text{const}>0`$. As $`\log(b_j/a)`$ is bounded, $`b_j\ge\text{const}`$ too. With $`|a-b_j|\ge\min(a,b_j)|\log(a/b_j)|`$ and the upper bounds on $`\phi,\beta`$ we get $`w_1,w_2\ge c_1>0`$ from some time on.

**Step 2. The size of the changes.** Call a bypass *closed* if its shares at both ends are known to tend to 0, and *open* otherwise. At first all are open. Let $`G^*`$ be the largest gap of an open bypass, and $`M^*`$ the limsup of the largest one-step change of $`X`$ or $`Y`$ over the open bypasses. The $`X`$ and $`Y`$ of a closed bypass change by a bounded amount per step while its shares tend to 0. So its part in every change of $`\log\rho_0`$, of $`\log\rho_j`$ for open $`j`$, and of $`\log B`$ and $`\log F`$ tends to 0. Hence P.2 holds for open bypasses with $`M^*`$ and an error that tends to 0.

By Step 1 (a contraction, as $`w_1+w_2\ge2c_1`$), $`\limsup|Z|\le G^*+c\Lambda^2M^*`$ for open bypasses. By (P.5), $`M^*\le\omega(2G^*+2c\Lambda^2M^*)`$. Since $`2c\,\omega\Lambda^2<\frac12`$,

```math
M^*\le\frac{2\omega G^*}{1-2c\,\omega\Lambda^2},\qquad \limsup|\theta|,\ \limsup|\hat\theta|\ \le\ \zeta G^*,\qquad \zeta=\frac{2c\,\omega\Lambda^2}{1-2c\,\omega\Lambda^2}<1 .\qquad\text{(P.6)}
```

**Step 3. The open bypass with the largest gap closes.** Take an open $`j`$ with $`G_j=G^*`$, and $`g=\frac12(1-\zeta)G^*>0`$. For large $`t`$ both $`G^*-\theta`$ and $`G^*-\hat\theta`$ are at least $`g`$. If $`Z\ge0`$, then $`\min(X,Y)=X`$. By (P.5) $`X(t+1)\ge X+c_1g`$, and $`Y(t+1)\ge Y-\omega Z+c_1g\ge X+c_1g`$. If $`Z\le0`$, the same holds with $`X`$ and $`Y`$ exchanged. So $`\min(X,Y)`$ grows by at least $`c_1g`$ per step. Hence $`X,Y\to\infty`$. The shares of $`j`$ are at most $`e^{-X}`$ and $`e^{-Y}`$, so they tend to 0, and $`j`$ is closed.

Repeat Steps 2 and 3 with the bypasses that are still open. There are finitely many. At the end all are closed, and all shares on $`P^*`$ tend to 1. ∎ for (a), (b), (c)

### P.4 Proof for (d)

Now all $`G_j=0`$. By P.2, (P.5) holds with $`G_j`$ replaced by $`g_j/t`$, where $`g_j=H_j-L\ge1`$, and with $`|\theta|,|\hat\theta|\le c\Lambda^2M(t)+O(1/t^2)`$. Step 1 does not change: every $`Z`$ is bounded and $`w_1,w_2\ge c_1`$.

*The changes are of order 1/t.* Let $`D(t)`$ be the largest change of $`X`$ or $`Y`$ from $`t`$ to $`t+1`$, $`S(T)=\max_{t\le T}t\,D(t)`$, $`g^*=\max_jg_j`$ and $`w=w_1+w_2`$. Then $`t\,M(t)\le(1+O(\frac1t))\,S(t)`$. From Step 1,

```math
(t+1)\,|Z(t+1)|\le\Bigl(1+\frac1t\Bigr)\Bigl[(1-w)\,t\,|Z(t)|+w\bigl(g^*+c\Lambda^2\,t\,M(t)+O(\tfrac1t)\bigr)\Bigr].
```

As $`w\ge2c_1`$, $`(1+\frac1t)(1-w)\le1-w\bigl(1-\frac1{2c_1t}\bigr)`$. So for every $`\eta>0`$ there is a constant $`C`$ with $`t|Z(t)|\le C+(1+\eta)\bigl(g^*+c\Lambda^2S(t)\bigr)`$. (Enlarge $`\eta`$ a little to absorb the factor in front of $`S`$.) By (P.5)

```math
S(T)\le C'+(1+\eta)^2\,2c\,\omega\Lambda^2\,S(T)+2(1+\eta)^2\,\omega\,g^* .
```

For small $`\eta`$ the factor of $`S(T)`$ is below 1. So $`S`$ is bounded.

*End.* Repeat Steps 2 and 3 with $`M^*`$ the limsup of $`t`$ times the largest change over open bypasses, and with $`G^*`$ replaced by the largest $`g_j`$ of an open bypass. The weights $`t`$ and $`t+\Lambda`$ have a ratio that tends to 1, so the contraction and (P.6) are the same. In Step 3, $`\min(X,Y)`$ now grows by at least $`c_1g/t`$ per step for large $`t`$, with $`g=\frac12(1-\zeta)g_j`$; the terms of order $`1/t^2`$ are absorbed. The sum of $`1/t`$ diverges, so $`X,Y\to\infty`$. ∎

### P.5 The simple bounds, and Corollary P1

*(P.2) implies (P.1).* We use $`-\log(1-\varepsilon)\le\varepsilon/(1-\varepsilon)`$. For $`\varepsilon=1/(3\Lambda^2)`$

```math
\omega_0\Lambda^2\le\frac13\exp\Bigl(\frac{2\Lambda-1}{3\Lambda^2-1}\Bigr).
```

The exponent decreases for $`\Lambda\ge2`$ and equals $`\frac3{11}`$ at $`\Lambda=2`$. So $`\omega_0\Lambda^2\le0.438<\frac12`$. For $`\varepsilon=1/(6\Lambda^2)`$, $`\omega_0\Lambda^2\le\frac16\exp(\frac3{23})<0.19<\frac14`$. And $`\omega_0`$ increases with $`\varepsilon`$.

*Proof of P1.* Count the lags directly. At $`s`$ the first and the third term of (P.4) are at most $`M`$ each, and the second is 0, because $`L=1`$. So $`|\theta|\le2M`$. The other three ends are not worse. The head of an edge out of $`s`$ is at most 3 edges from $`d`$, so $`\omega_0=\varepsilon(1-\varepsilon)^{-7}`$. Step 2 gives $`M^*\le2\omega(G^*+2M^*)`$, and Step 3 needs $`2M^*<G^*`$. Both hold if $`\omega_0<\frac18`$. For $`\varepsilon=0.07`$, $`\omega_0=0.1163\ldots<0.125`$. ∎

---

## S. Bypasses that may branch

These three theorems are extensions of Theorems E1 and D of [proof.md](proof.md), with constant inflows $`f,b>0`$. E1 needs that the best path meets the rest only at $`s`$ and $`d`$. S1 and S2 allow bypasses at interior places, still for every $`\delta`$. Theorem D has a bound on $`1-\delta`$ that depends on the inflow and is far smaller than the one in S3.

$`P^*=v_0v_1\dots v_k`$ is the unique best path, $`v_0=s`$, $`v_k=d`$, with edges $`e_j=(v_{j-1},v_j)`$ and pheromone $`p_j`$. All $`p_j(0)>0`$. Write

```math
y_e(t)=\phi_u(t)\,p_e(t),\qquad z_e(t)=\beta_v(t)\,p_e(t)\qquad(e=(u,v))
```

for the forward and the backward flow on $`e`$. An ant that uses $`e_i`$ at time $`t`$ and stays on $`P^*`$ uses $`e_{i+1}`$ (forward) or $`e_{i-1}`$ (backward) at time $`t+1`$.

**Bypass networks.** Let $`0\le l<r\le k`$. A *bypass network* $`N`$ on $`[l,r]`$ is a union of directed walks from $`v_l`$ to $`v_r`$ that share only $`v_l`$ and $`v_r`$ with $`P^*`$. It is *synchronous* if every directed walk from $`v_l`$ to $`v_r`$ inside $`N`$ has exactly $`r-l`$ edges. A synchronous $`N`$ has no directed cycle, since a cycle would lie on walks of different lengths. In $`N`$, $`v_l`$ has only out-edges and $`v_r`$ only in-edges. The routes in $`N`$ may split and merge in any way.

**Theorem S1.** Let $`G`$ consist of $`P^*`$, of synchronous bypass networks $`N_1,\dots,N_n`$ on intervals $`[l_i,r_i]`$ with $`r_i\le l_{i+1}`$, and of a further part $`\mathcal H`$ that shares with $`P^*`$ and the $`N_i`$ only the vertices $`s`$ and $`d`$. $`\mathcal H`$ is arbitrary except that its directed cycles have survival $`<1`$; it may be empty. Then for every $`\delta\in(0,1)`$, every $`f,b>0`$ and every start with positive pheromone on $`P^*`$, all shares on $`P^*`$ tend to 1.

So $`P^*`$ may be bypassed at any number of places, by routes of the same length. $`\mathcal H`$ may have routes of any lengths. With $`n=0`$ this is E1 for lossy cycles.

**Theorem S2.** The same holds if $`\mathcal H`$ is attached at $`v_a`$ and $`v_c`$ instead of $`s`$ and $`d`$, for any $`a<c`$ such that no interval $`[l_i,r_i]`$ has $`a`$ or $`c`$ in its interior, provided $`\mathcal H`$ is a union of directed paths from $`v_a`$ to $`v_c`$ and has no directed cycle. ($`\mathcal H`$ and the $`N_i`$ share no vertices except vertices of $`P^*`$.)

In particular, with no $`N_i`$ at all: **one** bypass network of any kind without directed cycles, around any stretch of $`P^*`$, for every $`\delta`$.

**Theorem S3.** Let $`G`$ consist of $`P^*`$ and bypass networks $`N_1,\dots,N_n`$ on intervals $`[l_i,r_i]`$, $`r_i\le l_{i+1}`$. Each is a union of directed paths from $`v_{l_i}`$ to $`v_{r_i}`$ without directed cycles, of any lengths. Let $`\Lambda`$ be the number of edges of a longest $`s`$-$`d`$ path. Let $`\mu_i`$ be the survival of the stretch of $`P^*`$ from $`v_{l_i}`$ to $`v_{r_i}`$ (interior vertices only), $`\mu_i'`$ the largest survival of a path in $`N_i`$, and $`\kappa=\max_i\mu_i'/\mu_i<1`$. If

```math
\kappa\,\Gamma^{(\Lambda-1)(\Lambda+2)}<1,\qquad \Gamma=1+2\varepsilon(1-\varepsilon)^{-2\Lambda-1},\qquad\text{(S.1)}
```

then for every $`f,b>0`$ and every start with positive pheromone on $`P^*`$ all shares on $`P^*`$ tend to 1, exponentially fast. For $`\Lambda\ge2`$, (S.1) holds if

```math
\varepsilon\le\min\Bigl(\frac1{4\Lambda},\ \frac{\log(1/\kappa)}{5\Lambda^2+5\Lambda}\Bigr).\qquad\text{(S.2)}
```

The bound does not depend on $`f`$, $`b`$, the start, or the losses other than through $`\kappa`$. For any fixed $`\varepsilon\in(0,1)`$, (S.1) holds as soon as every bypass is lossy enough.

### S.1 Proof of Theorem S1

**Constants.** $`\mu_i,\mu_i',\kappa`$ are as in S3, with walks in $`N_i`$. Since $`P^*`$ is the unique best path, $`\mu_i'<\mu_i`$ and $`\kappa<1`$. Let $`\mu_2<\mu^*`$ be the largest survival of an $`s`$-$`d`$ walk other than $`P^*`$. (It is a finite maximum: a walk through $`\mathcal H`$ survives at most as well as a path in it, and there are finitely many others.) $`C,C_1,\dots`$ and $`c,c_1,\dots>0`$ depend on $`G,f,b,\varepsilon`$ and the start, never on time.

For block $`i`$, with $`l=l_i`$ and $`r=r_i`$, let $`P_i`$ and $`Q_i`$ be the total pheromone on the edges of $`N_i`$ out of $`v_l`$ and into $`v_r`$. Put

```math
x_i(t)=\frac{P_i(t)}{p_{l+1}(t)},\qquad X_i(t)=\frac{Q_i(t)}{p_r(t)},\qquad R(t)=\max_{i,\ t-k\le\tau\le t}\max\bigl(x_i(\tau),X_i(\tau)\bigr).
```

**Step 1. R does not increase.** Let $`t\ge2k`$ and $`L=r-l`$. Ants that were inside $`N_i`$ or on $`P^*`$ at time 0 have left it. A backward ant that leaves $`v_r`$ through $`e_r`$ at time $`t-L+1`$ uses $`e_{l+1}`$ at time $`t`$ if it survives, and only such ants do. Backward ants on the edges of $`N_i`$ out of $`v_l`$ at time $`t`$ left $`v_r`$ into $`N_i`$ all at the same time $`t-L+1`$, because $`N_i`$ is synchronous. So

```math
z_{e_{l+1}}(t)=\mu_i\,\beta_{v_r}(t-L+1)\,p_r(t-L+1),\qquad (\text{backward flow on the edges of }N_i\text{ out of }v_l)\le\mu_i'\,\beta_{v_r}(t-L+1)\,Q_i(t-L+1).
```

Put $`w_i(t)=\varepsilon z_{e_{l+1}}(t)/p_{l+1}(t+1)\in[0,1)`$ and $`W_i(t)=\varepsilon y_{e_r}(t)/p_r(t+1)`$. By (0.2), $`(1-\varepsilon+\varepsilon\phi_{v_l}(t))\,p_{l+1}(t)=(1-w_i)\,p_{l+1}(t+1)`$. Hence

```math
\begin{aligned}
x_i(t+1)&\le(1-w_i(t))\,x_i(t)+w_i(t)\,\kappa\,X_i(t-L+1),\\
X_i(t+1)&\le(1-W_i(t))\,X_i(t)+W_i(t)\,\kappa\,x_i(t-L+1),
\end{aligned}\qquad\text{(S.3)}
```

the second by the same argument for forward ants. The unknown numbers $`\phi_{v_l}(t)`$ and $`\beta_{v_r}(t-L+1)`$ are the same for the path and for the bypass. This is where equal lengths are used. So each of $`x_i(t+1),X_i(t+1)`$ is at most $`R(t)(1-(1-\kappa)\cdot\text{weight})`$. In particular $`R(t+1)\le R(t)\le R_0:=R(2k)`$. So at every interior vertex of $`P^*`$ the share of the $`P^*`$-edge, among out-edges and among in-edges, is at least $`1/(1+R_0)`$ for $`t\ge2k`$.

**Step 2. R tends to 0.** Let $`A(t)=p_1(t)+p_k(t)`$.

*(a)* $`\mathrm{out}_s`$ and $`\mathrm{in}_d`$ are bounded above, because arrivals are bounded: an ant is still in the network after $`q`$ steps with probability at most $`\min(1,\Theta^{q-N})`$, where $`N`$ is the number of vertices and $`\Theta<1`$ (each long walk contains lossy cycles). Also $`\mathrm{out}_s(t)\ge\varepsilon f`$ and $`\mathrm{in}_d(t)\ge\varepsilon b`$ for $`t\ge1`$.

*(b) Lower bounds for the flows.* Forward ants enter $`e_1`$ at time $`t`$ at rate $`fp_1(t)/\mathrm{out}_s(t)\ge c\,p_1(t)`$. At every split of $`P^*`$ they stay on $`P^*`$ with probability at least $`1/(1+R_0)`$. So $`y_{e_j}(t+j-1)\ge c_1p_1(t)`$ for all $`j`$, and likewise $`z_{e_j}(t+k-j)\ge c_1p_k(t)`$.

*(c) Upper bounds.* A forward ant at an interior vertex $`v_{j-1}`$ at time $`t`$ left $`s`$ exactly at time $`t-j+1`$, through $`e_1`$, or through $`N_1`$ if $`l_1=0`$. ($`\mathcal H`$ does not lead to interior vertices of $`P^*`$, and all $`N_i`$ are synchronous.) So $`y_{e_j}(t)\le(f/\mathrm{out}_s)(1+R_0)p_1`$ at time $`t-j+1`$. This is at most $`C_1p_1(t)`$, as $`p_1(t)\ge(1-\varepsilon)^kp_1(t-j+1)`$. The same for backward ants: $`z_{e_j}(t)\le C_1p_k(t)`$. So all deposits on $`P^*`$ at time $`t`$ are at most $`C_1A(t)`$, and $`A(t+1)\le C_2A(t)`$.

*(d)* $`p_k(t+k)\ge\varepsilon y_{e_k}(t+k-1)\ge\varepsilon c_1p_1(t)`$ and $`p_k(t+k)\ge(1-\varepsilon)^kp_k(t)`$. So $`p_k(t+k)\ge c_2A(t)\ge c_3A(t+k)`$. The same holds for $`p_1`$. So $`p_1(t),p_k(t)\ge c_3A(t)`$ for $`t\ge3k`$.

*(e)* For every $`j`$, $`p_j(t+1)\le(1-\varepsilon)p_j(t)+\varepsilon C_1A(t)`$ and $`A(t+1)\ge(1-\varepsilon)A(t)`$. So $`p_j/A`$ grows by at most $`\varepsilon C_1/(1-\varepsilon)`$ per step, and $`p_j(t)\le C_3(1+t)A(t)`$.

*(f)* By (b) and (d) every deposit $`y_{e_j}(t)`$, $`z_{e_j}(t)`$ is at least $`c_4A(t)`$ for $`t\ge4k`$ (use $`A(t-k)\ge C_2^{-k}A(t)`$). By (e), $`p_j(t+1)\le C_4(1+t)A(t)`$. So all weights in (S.3) are at least $`c_5/(1+t)`$. Every value that enters $`R(t+k+1)`$ comes from one of these steps out of values at most $`R(t)`$. So $`R(t+k+1)\le R(t)\bigl(1-(1-\kappa)c_5/(2+t+k)\bigr)`$. The sum of $`1/(2+t+k)`$ over $`t=t_0+j(k+1)`$, $`j=0,1,2,\dots`$, diverges. So $`R(t)\to0`$.

**Step 3. The functional of E1, with an error R.** If $`k=1`$ there are no blocks, and E1 applies. Let $`k\ge2`$. As in the proof of E1 let $`a=p_1/\mathrm{out}_s`$, $`c=p_k/\mathrm{in}_d`$, $`o^*=f+b\mu^*`$, $`i^*=b+f\mu^*`$. Of the backward ants that leave $`d`$ through $`e_k`$ at time $`t-k+1`$, the part $`\mu^*\chi(t)`$ uses $`e_1`$ at time $`t`$ without having left $`P^*`$. Here $`\chi(t)`$ is a product of at most $`n`$ shares $`1/(1+X_i)`$ at times in $`[t-k,t]`$. So $`\log\chi(t)\ge-nR(t)`$. Other backward ants on $`e_1`$ only add. So

```math
p_1(t+1)\ge(1-\varepsilon)p_1(t)+\varepsilon\bigl(f\,a(t)+b\mu^*\chi(t)\,c(t-k+1)\bigr).
```

(If $`l_1=0`$ or $`r_n=k`$, the pheromone of $`N_1`$ or $`N_n`$ at $`s`$, $`d`$ is part of $`\mathrm{out}_s`$, $`\mathrm{in}_d`$, and nothing changes.) This is (E.1) with one more factor $`\chi`$. Go through (E.2) to (E.4) word by word: the factor appears once, inside the logarithm that has the weight $`w=b\mu^*/o^*`$, and (E.2) is then multiplied by $`1/w`$. So with the same $`U`$

```math
U(t+1)-U(t)\ge\varepsilon\Bigl[\frac{b\mu^*-\mathrm{arr}_s(t)}{b\mu^*}+\frac{f\mu^*-\mathrm{arr}_d(t)}{f\mu^*}-2nR(t)\Bigr].\qquad\text{(S.4)}
```

$`U`$ is bounded above as before. An ant that leaves $`d`$ at time $`\tau`$ stays on $`P^*`$ up to $`s`$ with probability at most $`c(\tau)`$, and otherwise survives to $`s`$ with probability at most $`\mu_2`$. So the sums over arrivals in E1 hold unchanged. With $`\gamma=1-\mu_2/\mu^*`$

```math
\gamma\sum_{t\le T}\bigl[(1-a(t))+(1-c(t))\bigr]\le C_5+2n\sum_{t\le T}R(t).\qquad\text{(S.5)}
```

**Step 4. End.** $`R\to0`$, so by (S.5) the average of $`(1-a)+(1-c)`$ over $`[0,T]`$ tends to 0. Call $`t`$ *good* if $`a,c\ge\frac12`$ at all times in $`[t-k,t]`$. The proportion of good times in $`[0,T]`$ tends to 1. At a good time at least $`f/2`$ and $`b/2`$ ants per step entered $`P^*`$ at $`s`$ and $`d`$ during $`[t-k,t]`$, so all $`y_{e_j}(t),z_{e_j}(t)`$ are at least $`c_6`$. And $`p_j`$ is bounded, since at most $`f`$ forward and $`b`$ backward ants use $`e_j`$ per step (by Step 2(c) one cohort each). So all weights are at least $`c_7`$ at good times. If $`t,\dots,t+k`$ are all good, then $`R(t+k+1)\le(1-(1-\kappa)c_7)R(t)`$. Of the windows $`[j(k+1),(j+1)(k+1))`$ in $`[0,T]`$, a proportion that tends to 1 consists of good times only. So $`R(T)\le e^{-c_8T}`$ for large $`T`$, and $`\sum R<\infty`$. By (S.5) $`\sum[(1-a)+(1-c)]<\infty`$, so $`a,c\to1`$. With $`x_i,X_i\to0`$ all shares on $`P^*`$ tend to 1. ∎

### S.2 Proof of Theorem S2

Every vertex lies on an $`s`$-$`d`$ path and $`G`$ has no directed cycle, so ants are lost only by leakage. Let $`m_0>0`$ be the smallest survival of an $`s`$-$`d`$ path and $`\Lambda`$ the largest number of edges of one. Step 1 of S.1 holds for all blocks, also when $`a`$ or $`c`$ is an end of the block: $`\mathcal H`$ at $`v_a`$ then changes $`\phi_{v_a}`$, which cancels in the ratio. All flows and pheromones are bounded, as at most $`\Lambda`$ cohorts of each kind can be at one vertex.

*Blocks in $`[0,a]`$.* All forward ants reach $`v_l`$, $`l\le a`$, exactly $`l`$ steps after $`s`$. So $`F_{v_l}(t)\ge fm_0`$, and $`W_i(t)\ge c`$, as the shares on $`P^*`$ are at least $`1/(1+R_0)`$ there. Backward ants that leave $`d`$ at time $`\tau`$ reach $`v_a`$ between $`\tau+1`$ and $`\tau+\Lambda`$, a fraction at least $`m_0`$ of them. So in each time window of length $`\Lambda`$ there is a time at which at least $`bm_0/\Lambda`$ backward ants are at $`v_a`$. Followed down to $`v_l`$ this gives, in each window of length $`\Lambda`$, a time with $`w_i\ge c`$. Let $`R_i`$ be the maximum of $`x_i,X_i`$ over the last $`\Lambda+k`$ times. By (S.3) $`x_i(t+1)\le R_i(1-(1-\kappa)c)`$ after such a step. Later steps cannot take it above this bound: each is an average of the old value and of a number at most $`\kappa R_i`$ (decrease $`c`$ so that $`1-(1-\kappa)c\ge\kappa`$). So $`R_i(t+2(\Lambda+k))\le(1-(1-\kappa)c)R_i(t)`$: exponential decay. The mirror image holds for blocks in $`[c,k]`$.

*The middle.* Hence $`F_{v_a}(t)=f'+O(q^t)`$ and $`B_{v_c}(t)=b'+O(q^t)`$ with $`q<1`$, where $`f'`$ is $`f`$ times the survival of the piece of $`P^*`$ from $`s`$ to $`v_a`$, $`m_{v_a}`$ included, and $`b'`$ likewise. (The flow that takes a bypass is $`O(q^t)`$.) Apply Steps 1 to 4 of S.1 on $`[a,c]`$ with $`v_a,v_c`$ in place of $`s,d`$ and inflows $`f(t)=f'+O(q^t)`$, $`b(t)=b'+O(q^t)`$. A block that starts at $`a`$, or ends at $`c`$, is treated as at $`s`$, or $`d`$, in S1. The changes are these. In Step 2 only lower and upper bounds of the inflows are used. In Step 3 $`f(t)/f'`$ and $`b(t)/b'`$ appear in the logarithms, and $`f'-f(t)`$ and $`b'-b(t)`$ in (E.3). Each is $`O(q^t)`$, so the total error is a constant, absorbed in $`C_5`$. In the count of arrivals $`\sum_\tau|b(\tau)-b'|`$ is finite. Step 4 does not change. So all shares in $`[a,c]`$ tend to 1. ∎

### S.3 Proof of Theorem S3

$`G`$ has no directed cycle, and every vertex lies on an $`s`$-$`d`$ path.

**(a) Slow change.** In Lemma P0, $`h(v)\le\Lambda-1`$ for $`v\ne d`$ and $`h'(v)\le\Lambda-1`$ for $`v\ne s`$. Since $`(1-\varepsilon)^{-2(\Lambda-1)}<(1-\varepsilon)^{-2\Lambda}`$, from some time $`t_0`$ on $`\phi_u+\beta_v\le2(1-\varepsilon)^{-2\Lambda}`$ on every edge. By (0.2), for all edges and hence for all $`\mathrm{out}_v,\mathrm{in}_v`$,

```math
1-\varepsilon\le\frac{p_e(t+1)}{p_e(t)}\le g,\qquad g=1-\varepsilon+2\varepsilon(1-\varepsilon)^{-2\Lambda}\ge1,\qquad\frac g{1-\varepsilon}=\Gamma .
```

So over $`h`$ steps the numbers $`p_e,\mathrm{in}_v,\mathrm{out}_v`$ and the shares $`p_e/\mathrm{in}_v`$ and $`p_e/\mathrm{out}_u`$ change by a factor in $`[\Gamma^{-h},\Gamma^h]`$.

**(b) Comparison of ants that left at different times.** Fix a block, $`l,r,L=r-l`$, $`N,\mu,\mu'`$. Let $`D`$ be the largest number of edges of a path from $`v_l`$ to $`v_r`$ in $`N`$ or $`P^*`$, and $`\Lambda'`$ the largest number of edges of a path from $`v_r`$ to $`d`$. Then $`D+\Lambda'\le\Lambda`$. Let $`t\ge t_0+2\Lambda`$.

*The flow at $`v_r`$ at different times.* $`B_{v_r}(t)`$ is a sum over the paths from $`v_r`$ to $`d`$, walked backwards. Each term is $`b`$, times a product of survivals, times at most $`\Lambda'`$ in-shares at the times of passage $`t-1,t-2,\dots`$. If $`t`$ is replaced by $`t'`$, all these times shift by $`t'-t`$. So $`B_{v_r}(t')\le\Gamma^{\Lambda'|t-t'|}B_{v_r}(t)`$, and

```math
\beta_{v_r}(t')\le\Gamma^{(\Lambda'+1)|t-t'|}\,\beta_{v_r}(t).
```

(If $`r=k`$, $`B`$ is the constant $`b`$ and $`\Lambda'=0`$.)

*The bypass.* Let $`Z(t)`$ be the backward flow on the edges of $`N`$ out of $`v_l`$ at time $`t`$. An ant that came along a path $`\pi`$ with $`j`$ edges left $`v_r`$ at time $`t-j+1`$. So

```math
Z(t)=\sum_\pi\beta_{v_r}(t-j+1)\,p_{\text{last edge of }\pi}(t-j+1)\,\mu(\pi)\prod(\text{in-shares of the other }j-1\text{ edges at times }t-j+2,\dots,t).
```

Replace the pheromone and all shares by their values at time $`t`$. This costs at most the factor $`\Gamma^{(j-1)+(j-2)+\dots+1}=\Gamma^{j(j-1)/2}\le\Gamma^{D(D-1)/2}`$. Then the sum over $`\pi`$ of (pheromone on the last edge at $`t`$) times (product of the shares at $`t`$) is at most $`Q(t)`$: it is $`Q(t)`$ times the probability that a backward walk with the fixed transition probabilities of time $`t`$ follows one of the $`\pi`$. Also $`|(t-j+1)-(t-L+1)|\le D-1`$. So

```math
Z(t)\le\mu'\,Q(t)\,\beta_{v_r}(t-L+1)\,\Gamma^{D(D-1)/2+(D-1)(\Lambda'+1)} .
```

*The best path.* $`z_{e_{l+1}}(t)=\mu\,\beta_{v_r}(t-L+1)\,p_r(t-L+1)\ge\mu\,\beta_{v_r}(t-L+1)\,p_r(t)\,\Gamma^{-(D-1)}`$.

The exponents add up to $`(D-1)(\frac D2+\Lambda'+2)\le(\Lambda-1)(\Lambda+2)`$. So with $`\kappa'=\kappa\,\Gamma^{(\Lambda-1)(\Lambda+2)}<1`$

```math
\frac{Z(t)}{z_{e_{l+1}}(t)}\le\kappa'\,\frac{Q(t)}{p_r(t)}=\kappa'X(t),\qquad\text{and in the mirror}\qquad\frac{\text{forward flow on the edges of }N\text{ into }v_r}{y_{e_r}(t)}\le\kappa'x(t).
```

(The mirror uses the longest path from $`s`$ to $`v_l`$ and $`F_{v_l}`$.)

**(c) End.** As in (S.3), $`x(t+1)\le(1-w)x(t)+w\kappa'X(t)`$ and $`X(t+1)\le(1-W)X(t)+W\kappa'x(t)`$. So $`R(t)`$, now the maximum of $`x,X`$ over the blocks at time $`t`$, does not increase. All shares on $`P^*`$ are at least $`1/(1+R(t_1))`$ for $`t\ge t_1=t_0+2\Lambda`$. Following $`P^*`$ alone, all deposits $`y_{e_j},z_{e_j}`$ on $`P^*`$ are bounded below. All pheromone is bounded above (at most $`\Lambda`$ cohorts per vertex). So $`w,W\ge c>0`$ and $`R(t+1)\le(1-(1-\kappa')c)R(t)`$. ∎

*The explicit condition.* Let $`\varepsilon\le1/(4\Lambda)`$ and $`\Lambda\ge2`$. Then $`\varepsilon\le\frac18`$, $`-\log(1-\varepsilon)\le\frac87\varepsilon`$, and $`(2\Lambda+1)\frac87\varepsilon\le(\frac12+\frac18)\frac87=\frac57`$. As $`e^{5/7}<2.05`$, $`\log\Gamma\le4.1\,\varepsilon`$. And $`4.1(\Lambda-1)(\Lambda+2)\le4.1(\Lambda^2+\Lambda)<5\Lambda^2+5\Lambda`$, so (S.1) follows from (S.2). ∎

---

## R. Tied paths

**Theorem R.** Let $`G`$ have no directed cycle, let every vertex lie on an $`s`$-$`d`$ path, and let **all** $`s`$-$`d`$ paths have the same survival $`\mu`$ (the losses are otherwise arbitrary). The inflows $`f,b>0`$ are constant. Take a steady state with $`p_e>0`$ on all edges. Let $`M`$ be the number of edges and $`n`$ the number of vertices. For every $`\delta\in(0,1)`$ the linearised map at this state has the eigenvalue 1, semisimple, with multiplicity $`M-n+1`$. This is the dimension of the set of such steady states. All other eigenvalues have modulus below 1. So every start near such a state converges to a steady state near it.

The last sentence is the usual theorem on a manifold of fixed points whose transverse eigenvalues lie inside the unit circle. **Not covered:** starts far from a tied state, tied states in which some edge is unused, and networks in which only some paths tie. For paths that meet the rest only at $`s`$ and $`d`$, Theorem E3 of [proof.md](proof.md) gives more: convergence from every start.

**Notation.** By (A.2) of [proof.md](proof.md), $`\phi_u+\beta_v=1`$ on every edge $`(u,v)`$. Put $`c_e=\phi_u`$, so $`\beta_v=1-c_e`$. So $`c_e`$ is constant on the out-edges of a vertex and on the in-edges of a vertex. Let $`M_u`$ be the survival from $`s`$ to $`u`$, $`u`$ included, with $`M_s=1`$ (all paths to $`u`$ agree). Put $`\pi_e=p_ec_e/M_u`$. As $`F_u=c_e\,\mathrm{out}_u`$, $`F_u/M_u`$ is the sum of $`\pi`$ over the out-edges of $`u`$. As $`F_v=m_v\sum_{\mathrm{in}}\phi p`$, $`F_v/M_v`$ is the sum of $`\pi`$ over the in-edges of $`v`$. So $`\pi`$ is a flow. Let $`N_v`$ be its throughput at $`v`$. In the same way the backward flow on $`e`$, divided by the survival from $`d`$, is a constant multiple of $`\pi_e`$: the ratio $`(1-c)/c`$ times $`M_u^2`$ is constant over $`G`$, by (A.3). Averages of an edge function $`g`$:

```math
(\mathsf Ag)_v=\frac1{N_v}\sum_{e\text{ into }v}\pi_eg_e,\qquad(\mathsf Cg)_u=\frac1{N_u}\sum_{e\text{ out of }u}\pi_eg_e .
```

We write $`\mathsf Ag`$ and $`\mathsf Cg`$ also for the edge functions with these values at the head and at the tail. Relative deviations from the steady state: $`x_e`$ for $`p_e`$, $`S_v`$ for $`F_v`$ (with $`S_s=0`$), $`T_v`$ for $`B_v`$ (with $`T_d=0`$). Put $`\psi_u=S_u-(\mathsf Cx)_u`$ (the relative change of $`\phi_u`$) and $`\chi_v=T_v-(\mathsf Ax)_v`$ (of $`\beta_v`$). Differentiating (0.2) and the equations for the flows gives, with a prime for the next time,

```math
x'_e=x_e+\varepsilon\bigl(c_e\psi_u+(1-c_e)\chi_v\bigr),\qquad S'_v=\mathsf A(\psi+x)_v\ (v\ne s),\qquad T'_u=\mathsf C(\chi+x)_u\ (u\ne d).\qquad\text{(R.1)}
```

**An energy.** Let

```math
V=\sum_{v\ \text{interior}}N_v(S_v^2+T_v^2)+\frac1\varepsilon\sum_e\pi_e\Bigl[\frac{(x_e-(\mathsf Ax)_v)^2}{c_e}+\frac{(x_e-(\mathsf Cx)_u)^2}{1-c_e}\Bigr].
```

Let $`S'_d`$ and $`T'_s`$ also be defined by (R.1). Then, exactly,

```math
\begin{aligned}
V(t+1)-V(t)=&-\sum_e\pi_e\Bigl[(1-\varepsilon c_e)\bigl(\psi_u-(\mathsf A\psi)_v\bigr)^2+\bigl(1-\varepsilon(1-c_e)\bigr)\bigl(\chi_v-(\mathsf C\chi)_u\bigr)^2\Bigr]\\
&-N_d(S'_d)^2-N_s(T'_s)^2 .
\end{aligned}\qquad\text{(R.2)}
```

*Proof of (R.2).* Let

```math
\Delta=\sum_{u\ne d}N_uS_u^2+\sum_{v\ne s}N_vT_v^2-\sum_{v\ne s}N_vS_v'^2-\sum_{u\ne d}N_uT_u'^2 .
```

For an edge function $`g`$ and a vertex function $`r`$, $`\sum_vN_v(\mathsf Ag)_vr_v=\sum_e\pi_eg_er_v`$, and the same for $`\mathsf C`$ with the tails. Insert $`S=\psi+\mathsf Cx`$, $`T=\chi+\mathsf Ax`$, $`S'=\mathsf A\psi+\mathsf Ax`$ and $`T'=\mathsf C\chi+\mathsf Cx`$.

* The terms in $`x`$ alone cancel: $`(\mathsf Cx)^2`$ with $`(\mathsf Cx)^2`$ and $`(\mathsf Ax)^2`$ with $`(\mathsf Ax)^2`$.
* The squares give $`\sum\pi[\psi_u^2-(\mathsf A\psi)_v^2+\chi_v^2-(\mathsf C\chi)_u^2]=\sum\pi[(\psi_u-(\mathsf A\psi)_v)^2+(\chi_v-(\mathsf C\chi)_u)^2]`$.
* The mixed terms give $`2\sum\pi[\psi_u(\mathsf Cx)_u-(\mathsf A\psi)_v(\mathsf Ax)_v+\chi_v(\mathsf Ax)_v-(\mathsf C\chi)_u(\mathsf Cx)_u]=2\sum\pi[\psi_u(x-\mathsf Ax)+\chi_v(x-\mathsf Cx)]`$. Here $`\sum\pi\psi_u(\mathsf Cx)_u=\sum\pi\psi_ux`$ and $`\sum\pi(\mathsf A\psi)_v(\mathsf Ax)_v=\sum\pi\psi_u(\mathsf Ax)_v`$ were used, and the same two rules for $`\chi`$.

So

```math
\Delta=\sum\pi\bigl[(\psi-\mathsf A\psi)^2+(\chi-\mathsf C\chi)^2\bigr]+2\sum\pi\bigl[\psi_u(x-\mathsf Ax)+\chi_v(x-\mathsf Cx)\bigr].
```

Now the second sum in $`V`$. On the in-edges of $`v`$, $`c_e`$ and $`\chi_v`$ are constant, so $`x'-\mathsf Ax'=(x-\mathsf Ax)+\varepsilon c(\psi_u-(\mathsf A\psi)_v)`$. Since $`x-\mathsf Ax`$ has mean 0 on every in-star,

```math
\frac1\varepsilon\sum\frac\pi c\bigl[(x'-\mathsf Ax')^2-(x-\mathsf Ax)^2\bigr]=2\sum\pi\,\psi_u(x-\mathsf Ax)+\varepsilon\sum\pi\,c\,(\psi_u-\mathsf A\psi)^2 .
```

The mirror image holds for $`\mathsf C`$, $`\chi`$ and $`1-c`$. As $`S_s=T_d=0`$, $`V(t+1)-V(t)`$ is the change of the second sum, minus $`\Delta`$, minus $`N_d(S'_d)^2`$, minus $`N_s(T'_s)^2`$. The terms with $`x`$ cancel. This is (R.2).

**Eigenvalues of modulus at least 1, other than 1.** $`V\ge0`$, and $`V=0`$ only if $`S=T=0`$ and $`x`$ is constant along in-stars and out-stars, hence constant on $`G`$ (connected). Let $`\lambda\ne1`$, $`|\lambda|\ge1`$, be an eigenvalue with eigenvector $`(x,S,T)`$. Use $`V`$ and (R.2) for complex vectors with $`|\cdot|^2`$. $`V`$ is multiplied by $`|\lambda|^2\ge1`$, and the right side of (R.2) is $`\le0`$. So the right side is 0: $`\psi`$ is constant on in-stars, $`\chi`$ is constant on out-stars, and $`S'_d=T'_s=0`$. By (R.1), $`x_e=\kappa_0(c\psi_u+(1-c)\chi_v)`$ with $`\kappa_0=\varepsilon/(\lambda-1)`$. So $`x`$ is constant on in-stars and on out-stars. Then $`S'_v=\psi_u+x_e=\psi_u+(\mathsf Cx)_u=S_u`$, that is $`\lambda S_v=S_u`$ on every edge. From $`S_s=0`$ we get $`S=0`$. In the same way $`T=0`$. So $`\psi_u=-(\mathsf Cx)_u=-x_e`$ and $`\chi_v=-x_e`$, and $`x_e=-\kappa_0x_e`$. As $`1+\kappa_0=(\lambda-1+\varepsilon)/(\lambda-1)\ne0`$ for $`|\lambda|\ge1`$, $`x=0`$. This is a contradiction.

**The eigenvalue 1.** Again the right side of (R.2) is 0, and $`c\psi_u+(1-c)\chi_v=0`$. Write $`\psi_u=(1-c)\tau_e`$ and $`\chi_v=-c\,\tau_e`$. $`\tau`$ is constant on out-stars and on in-stars, because $`\psi`$ and $`\chi`$ are (by definition or by (R.2)). So $`\tau`$ is constant on $`G`$. For an in-edge of an interior $`v`$: $`S_v=S'_v=\psi_u+(\mathsf Ax)_v`$ and $`T_v=\chi_v+(\mathsf Ax)_v`$, so $`S_v-T_v=\tau`$. At $`d`$ in the same way $`S'_d-T_d=\tau`$, with $`T_d=0`$ and $`S'_d=0`$. So $`\tau=0`$ and $`\psi=\chi=0`$. Then $`S_u=(\mathsf Cx)_u`$ and $`S_v=(\mathsf Ax)_v`$. So $`g_e=\pi_ex_e`$ satisfies conservation at interior vertices, and its sum over the edges out of $`s`$ is $`N_sS_s=0`$. These $`x`$ form a space of dimension $`M-(n-2)-1=M-n+1`$, and each gives an eigenvector. By Theorem A1 the steady states with every edge in use are parametrised by the positive flows $`\pi`$ of the value fixed by $`f,b,\mu`$. That is also $`M-n+1`$ dimensions.

**Semisimple.** Let $`\mathcal L`$ be the linearised map, $`(\mathcal L-1)\zeta_2=\zeta_1`$, $`(\mathcal L-1)\zeta_1=0`$, $`\zeta_1\ne0`$. Then $`\mathcal L^t\zeta_2=\zeta_2+t\zeta_1`$, and $`V`$ does not increase, so $`V(\zeta_1)=0`$. So $`\zeta_1`$ has $`S=T=0`$ and constant $`x`$. Then $`0=S_u=(\mathsf Cx)_u`$ gives $`x=0`$ and $`\zeta_1=0`$, a contradiction. ∎

---

## T. An inflow that varies periodically

**This is outside the conjecture**, which has constant or growing inflows. It shows why bypasses of different lengths at several places are hard: each one sees an inflow that varies in time because of the others.

**Theorem T.** Let $`G`$ be the edge $`e_0=(s,d)`$ and the path $`s\to x\to d`$ with survival $`m_x=K<1`$. So $`e_0`$ is the better path; it loses nothing and is shorter. Let $`f(t)=1`$, and let $`b(t)=2B`$ for even $`t`$ and $`b(t)=0`$ for odd $`t`$, with $`B>0`$. For $`\varepsilon\in(0,1)`$ put

```math
K_0^2=\frac{2B(1-\varepsilon)+2-\varepsilon}{2B(1-\varepsilon+\varepsilon^2)+2-\varepsilon}\ <1 .\qquad\text{(T.1)}
```

If $`K_0<K<1`$, then from every start with positive pheromone on all edges the shares of $`e_0`$ at $`s`$ and at $`d`$ do **not** both tend to 1.

With constant inflows of the same mean, Theorem E2 gives convergence to $`e_0`$.

*Proof.* Suppose both shares tend to 1. Let $`p,P,Q`$ be the pheromone on $`e_0`$, $`(s,x)`$, $`(x,d)`$. Then $`\mathrm{out}_s/p\to1`$ and $`\mathrm{in}_d/p\to1`$, and $`p(t+1)=(1-\varepsilon)p(t)+\varepsilon(1+b(t))+o(1)`$. So $`p(2j)\to p_{\mathrm e}`$ and $`p(2j+1)\to p_{\mathrm o}`$ with

```math
\begin{aligned}
p_{\mathrm o}&=(1-\varepsilon)p_{\mathrm e}+\varepsilon(1+2B),\qquad p_{\mathrm e}=(1-\varepsilon)p_{\mathrm o}+\varepsilon,\\
(2-\varepsilon)p_{\mathrm e}&=\Xi:=2B(1-\varepsilon)+2-\varepsilon,\qquad(2-\varepsilon)p_{\mathrm o}=2B+2-\varepsilon .
\end{aligned}
```

An ant that uses one edge of the long path at time $`t`$ uses the other one at $`t+1`$ with probability $`K`$. For $`t\ge2`$

```math
\begin{aligned}
P(t+1)&=\Bigl(1-\varepsilon+\frac\varepsilon{\mathrm{out}_s(t)}\Bigr)P(t)+\varepsilon K\,\frac{b(t-1)\,Q(t-1)}{\mathrm{in}_d(t-1)},\\
Q(t+1)&=\Bigl(1-\varepsilon+\frac{\varepsilon\,b(t)}{\mathrm{in}_d(t)}\Bigr)Q(t)+\varepsilon K\,\frac{P(t-1)}{\mathrm{out}_s(t-1)} .
\end{aligned}
```

So the column $`u(j)=(P(2j),Q(2j),P(2j-1))`$ satisfies $`u(j+1)=M_ju(j)`$ with $`M_j\to M`$. Put $`A=1-\varepsilon+\varepsilon/p_{\mathrm e}`$, $`A'=1-\varepsilon+\varepsilon/p_{\mathrm o}`$ and $`g=1-\varepsilon+2B\varepsilon/p_{\mathrm e}`$. Then

```math
M=\begin{pmatrix}A'A&2B\varepsilon K/p_{\mathrm e}&0\\ \varepsilon K/p_{\mathrm e}&(1-\varepsilon)g&(1-\varepsilon)\varepsilon K/p_{\mathrm o}\\ A&0&0\end{pmatrix},
```

and $`M_j`$ has zeros where $`M`$ has. $`M`$ is nonnegative and irreducible: the entries (1,2), (2,1), (2,3) and (3,1) are positive.

*$`M`$ has an eigenvalue above 1.* From the equations for $`p_{\mathrm e},p_{\mathrm o}`$: $`A'=p_{\mathrm e}/p_{\mathrm o}`$ and $`A=(p_{\mathrm o}-2B\varepsilon)/p_{\mathrm e}`$, so $`1-A'A=2B\varepsilon/p_{\mathrm o}`$. Also $`g=(p_{\mathrm o}-\varepsilon)/p_{\mathrm e}`$, so $`1-(1-\varepsilon)g=\bigl(p_{\mathrm e}-(1-\varepsilon)p_{\mathrm o}+\varepsilon(1-\varepsilon)\bigr)/p_{\mathrm e}=\varepsilon(2-\varepsilon)/p_{\mathrm e}`$. Hence

```math
\begin{aligned}
\det(I-M)&=(1-A'A)\bigl(1-(1-\varepsilon)g\bigr)-\frac{2B\varepsilon K}{p_{\mathrm e}}\Bigl[\frac{\varepsilon K}{p_{\mathrm e}}+\frac{(1-\varepsilon)\varepsilon KA}{p_{\mathrm o}}\Bigr]\\
&=\frac{2B\varepsilon^2}{p_{\mathrm e}p_{\mathrm o}}\Bigl[(2-\varepsilon)-K^2\,\frac{(2-\varepsilon)p_{\mathrm o}-2B\varepsilon(1-\varepsilon)}{p_{\mathrm e}}\Bigr]\\
&=\frac{2B\varepsilon^2}{p_{\mathrm e}^2p_{\mathrm o}}\Bigl[\Xi-K^2\bigl(2B(1-\varepsilon+\varepsilon^2)+2-\varepsilon\bigr)\Bigr].
\end{aligned}\qquad\text{(T.2)}
```

This is negative exactly for $`K>K_0`$. As $`\det(\lambda I-M)\to+\infty`$ for $`\lambda\to+\infty`$, $`M`$ has a real eigenvalue above 1. So its spectral radius $`\rho`$ is above 1. By Perron and Frobenius there is a row vector $`h`$ with positive entries and $`hM=\rho h`$. For large $`j`$, $`M_j\ge\rho^{-1/2}M`$ entrywise. So $`h\,u(j+1)\ge\rho^{1/2}\,h\,u(j)`$, and $`h\,u(j)>0`$. So $`u(j)`$ is unbounded. But $`P\le\mathrm{out}_s`$ and $`Q\le\mathrm{in}_d`$ are bounded. This is a contradiction. ∎

*Remarks.* (i) For $`B\to\infty`$, $`K_0^2\to(1-\varepsilon)/(1-\varepsilon+\varepsilon^2)`$. For $`\varepsilon=0.9`$ this is $`K_0=0.3315\ldots`$, so the longer path may lose about two thirds of its ants. For small $`\varepsilon`$, $`1-K_0^2`$ is of order $`\varepsilon^2`$. (ii) The spectral radius is continuous, so a small positive inflow at odd times is also allowed, with a slightly changed threshold.

---

## Weakest steps

These are the places where a hidden error would do most harm.

1. **The count in P.2.** It is index bookkeeping. A mistake by a factor 2 there would **not** be noticed by our programs: the measured lag error never exceeds half of the proved bound. The referee recounted it by hand at both ends and reports that the bound with $`c/2`$ in place of $`c`$ is reached for $`\Lambda=2`$.
2. **Closing the bypasses one after the other** (P.3, Step 2). The argument that closed bypasses stop mattering is a limit argument, and the programs see it only as finite runs.
3. **Case (d)** (P.4). The weights $`t`$ and the logarithmic speed make the limit invisible in direct simulation. The programs test only that $`\min(X,Y)`$ grows.
4. **S1, Step 2.** The lower bound $`c_5/(1+t)`$ on the weights is just enough for a divergent sum. **No program on this page tests S1, S2 or S3.** They rest on the text and on the referee's reading.
5. **R is local.** It says nothing on how near "near" is.

## Checks by program

The proofs are on paper. The programs test the inequalities and formulas on examples.

* `checks/check_series.cpp` steps the original model on random networks of blocks in series, for the cases (a) to (d). At every step after a first phase it computes $`\theta`$ and $`\hat\theta`$ from the arrivals and asserts the bound of P.2 (for growing inflow with a term $`2\Lambda/t`$ added), the bounds of Lemma P0, and (P.5). Late in the run it asserts the bound (P.6) on the changes, and that $`\min(X,Y)`$ grows for the largest gap in use. Final shares above 0.99 are asserted in (a), (b) and (c). In the complete run of 160 networks one of them is stopped before it is finished, with share 0.964. In (d) only the growth of $`\min(X,Y)`$ is asserted.
* `checks/check_smallest.py`, written separately, does the same for the smallest open network with $`\varepsilon\le0.07`$, 60 starts, and $`|\theta|\le2M`$. Two of the starts have not reached the share 0.99 after 150,000 steps.
* `checks/check_ties.py` tests (R.2), the multiplicity and the other eigenvalues on random networks. The derivatives come from exact dual numbers sent through the unscaled model.
* `checks/check_periodic.py` tests (T.2) and the sign in exact fractions. `checks/check_periodic_run.cpp` steps the model just above and well below the threshold.

What these programs cannot see: (P.5) and (P.6) alone are weak tests, because they still pass when $`\theta`$ is set to 0. That is why $`\theta`$ is measured directly. The referee also found that an earlier version of `check_series.cpp` did not notice if backward ants leave only 90 percent of their scent. (The changed rule also converges, so this says nothing against the proof.) A direct test of the total scent after every step has been added since. `checks/altered.py` plants this error, and it is now noticed.
