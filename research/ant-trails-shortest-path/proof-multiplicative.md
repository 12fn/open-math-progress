# Proof: with slow multiplicative growth the shortest path can be missed

> **Status: AI-generated, read by one AI referee, no human review.** An AI agent (Claude) wrote this proof. A second AI agent (also Claude), which wrote this page, read it step by step and found no error. A separate AI referee (also Claude) checked every line and constant of the author's text, there called Theorem 6, with its own programs, and found no error ([report](audit/AUDIT-2.md)). The text here has the same constants and steps.

This file is about a mathematical model, not about real ants. The model and the words *share* and *steady state* are those of [proof.md](proof.md), section 0. No ant is lost here, and the inflow grows by the factor $`A`$ in every step.

**The limits first.**

* Only growth factors close to 1 are covered here: at most $`1+(1-\delta)^2/48`$, and often less. With a long cycle larger factors can fail too: [Corollary Q1](proof-long-cycle-and-empty-starts.md#q-a-long-cycle-visited-by-two-bunches).
* Ants are inside at time 0, in unequal groups, and the shortest path starts with very little pheromone. This is a special start. ([Theorem N′](proof-long-cycle-and-empty-starts.md#n-the-trap-of-theorem-n-from-a-start-without-ants) has starts without ants inside, with very much pheromone on the pair of edges.)
* The graph has a pair of opposite edges, so it has a directed cycle.
* The simulations in the paper use $`\delta=0.9`$ and $`A=1.1`$. For $`\delta=0.9`$ the theorem stops at $`A=1.00021`$. So they lie far outside the range of Theorem N. They are only just outside the range of Q1; what separates them from Q1 is mainly the start and the long cycle.

## The statement

**Graph.** $`s\to v\to d`$, a pair $`v\to x\to v`$, and a path $`s\to w_1\to\dots\to w_{L-1}\to d`$ with $`L\ge3`$ edges. The only $`s`$-$`d`$ paths are $`P^*=s\to v\to d`$ with 2 edges and the one with $`L`$ edges. So $`P^*`$ is the unique shortest path. For $`L=3`$ this is the network drawn in the [README](README.md), with $`v=u`$, $`w_1=a`$, $`w_2=b`$.

**Inflow.** $`F_s(t)=fA^t`$ and $`B_d(t)=bA^t`$ with $`f,b>0`$ and $`A>1`$. We measure ants and pheromone in units of $`f+b`$, so we may take $`f=\rho`$, $`b=1-\rho`$, $`0<\rho<1`$.

**Rescaling.** Put $`m=1/A`$ and $`\varepsilon=1-\delta/A`$. Divide all flows by $`A^t`$, and multiply all pheromone by $`A^{-t}\varepsilon/(1-\varepsilon)`$. Shares do not change. The new quantities follow the scaled model with constant inflows $`\rho`$ and $`1-\rho`$, with this $`\varepsilon`$, and with survival $`m`$ at **every** interior vertex. All quantities below are the rescaled ones, unless we say "original units".

**Constants.** Fix $`\sigma`$ with $`0<|\sigma|\le\min(\rho,1-\rho)`$. So $`|\sigma|\le\frac12`$. This number measures how unequal the two groups in the cycle are. Put

```math
q=\varepsilon^2\sigma^2,\qquad \eta=\frac{\varepsilon\,\sigma^2}{100},\qquad y_0=\frac{\varepsilon^3\sigma^4}{1100},\qquad K=m^{L-1},
```

and assume

```math
1<A\le1+\frac{(1-\delta)^2\sigma^2}{4L}.\qquad\text{(N.0)}
```

Since $`1-\frac1A\le A-1`$ and $`\varepsilon\ge1-\delta`$, this gives $`1-m\le q/(4L)`$. Only this is used.

**Theorem N.** Assume (N.0) and $`M>0`$. Take any start (time 0) with

```math
\begin{aligned}
&0<p_{sv},\,p_{vd}\le y_0\min(M,6/q),\qquad p_{vx},\,p_{xv}\ge(1-2\eta)M,\\
&|F_v-(\rho+\sigma)M|,\ |F_x-(\rho-\sigma)M|,\ |B_v-(1-\rho+\sigma)M|,\ |B_x-(1-\rho-\sigma)M|\ \le\ \tfrac12\eta M,\\
&p_{sw_1}\ge(\rho+K(1-\rho))(1-\eta),\qquad p_{w_{L-1}d}\ge(1-\rho+K\rho)(1-\eta),\\
&F_{w_i}\ge\rho\,m^i(1-\eta),\qquad B_{w_i}\ge(1-\rho)\,m^{L-i}(1-\eta)\qquad(1\le i\le L-1),
\end{aligned}\qquad\text{(N.1)}
```

and any positive pheromone on the other edges of the long path. Then the shares of $`P^*`$ at $`s`$, $`d`$ and $`v`$ tend to 0 exponentially fast, and the shares of the longer path at $`s`$ and $`d`$ tend to 1. In original units even the pheromone itself on $`P^*`$ tends to 0, although the inflow grows:

```math
\max(p_{sv},p_{vd})(t)\ \le\ 1.6\,\Bigl(1-\frac q2\Bigr)^{\lfloor t/2\rfloor}\max(p_{sv},p_{vd})(0).\qquad\text{(N.2)}
```

The starts (N.1) contain a non-empty open set of states with positive pheromone on all edges.

So for every $`\delta\in(0,1)`$, every $`f,b>0`$ and every $`L\ge3`$ there are growth factors above 1 for which an open set of starts misses the shortest path.

**The simplest example.** Take $`f=b`$, $`L=3`$, $`\sigma=\frac12`$, $`M=1`$ and $`A=1+(1-\delta)^2/48`$. At time 0, with $`f+b=1`$, one forward and one backward unit of ants are at $`v`$ and none are at $`x`$. The rescaled pheromone is $`y_0`$ on both edges of $`P^*`$, 1 on the cycle and on $`w_1\to w_2`$, and $`(1+K)/2`$ on the first and last edge of the long path. There $`F_{w_i}=m^i/2`$ and $`B_{w_i}=m^{3-i}/2`$. For $`\delta=0.1,\,0.5,\,0.8`$ the factor $`A`$ is about 1.0169, 1.0052 and 1.0008.

## The idea

It is the trap of [Theorem L](proof-lossy-cycle.md). The groups in the cycle keep their size, but the colony grows by the factor $`A`$ per step. Relative to the colony the groups shrink by $`A^2`$ in two steps, just as if ants were lost. Unequal groups multiply the pheromone on $`P^*`$ in turn by about $`1+\varepsilon\sigma`$ and $`1-\varepsilon\sigma`$, so it shrinks by $`1-\varepsilon^2\sigma^2`$ in two steps. If $`A`$ is close enough to 1, then $`P^*`$ fades faster than the cycle does. New ants reach the cycle only over $`P^*`$, so they cannot even out the groups.

## Proof

Write $`y=p_{sv}`$, $`z=p_{vd}`$, $`a=p_{vx}`$, $`c=p_{xv}`$, $`j=p_{sw_1}`$, $`r=p_{w_{L-1}d}`$, and a prime for the value one step later. The model is

```math
\begin{aligned}
&\phi_s=\frac\rho{y+j},\qquad \beta_d=\frac{1-\rho}{z+r},\qquad \phi_v=\frac{F_v}{a+z},\qquad \beta_v=\frac{B_v}{c+y},\\
&F_v'=m(y\phi_s+F_x),\qquad F_x'=m\,a\phi_v,\qquad B_v'=m(z\beta_d+B_x),\qquad B_x'=m\,c\beta_v,\\
&F_{w_1}'=m\,j\phi_s,\quad F_{w_{i+1}}'=m\,F_{w_i},\quad B_{w_{L-1}}'=m\,r\beta_d,\quad B_{w_{i-1}}'=m\,B_{w_i},\\
&a'=(1-\varepsilon)a+\varepsilon(a\phi_v+B_x),\qquad c'=(1-\varepsilon)c+\varepsilon(F_x+c\beta_v),\\
&j'=(1-\varepsilon)j+\varepsilon(j\phi_s+B_{w_1}),\qquad r'=(1-\varepsilon)r+\varepsilon(r\beta_d+F_{w_{L-1}}),\\
&y'=y\,(1-\varepsilon+\varepsilon(\phi_s+\beta_v)),\qquad z'=z\,(1-\varepsilon+\varepsilon(\phi_v+\beta_d)).
\end{aligned}
```

A tilde means: divided by $`Mm^t`$ at time $`t`$. Since $`m^tA^t=1`$, tilde quantities are original quantities divided by constants. Let $`\sigma_t=\sigma`$ for even $`t`$ and $`\sigma_t=-\sigma`$ for odd $`t`$. Let $`Y_t=\max(\tilde y,\tilde z)`$ at time $`t`$.

**Claim.** For every $`t\ge0`$:

* **(i)** $`\tilde F_v,\ \tilde F_x,\ \tilde B_v,\ \tilde B_x`$ differ from $`\rho+\sigma_t,\ \rho-\sigma_t,\ 1-\rho+\sigma_t,\ 1-\rho-\sigma_t`$ by at most $`\eta`$;
* **(ii)** $`\tilde a,\tilde c\ge1-2\eta`$;
* **(iii)** the last two lines of (N.1) hold;
* **(iv)** $`Y_t\le Y_0(1-q/2)^{t/2}`$ for even $`t`$, and $`Y_t\le1.6\,Y_0(1-q/2)^{(t-1)/2}`$ for odd $`t`$.

At $`t=0`$ this is (N.1), with $`Y_0\le y_0`$. Assume the claim up to time $`t`$. We use: $`q<\frac14`$, $`\eta\le\frac1{400}`$, $`1-m\le\frac q{12}\le\frac1{48}`$, and $`1-K\le(L-1)(1-m)\le\frac q4\le\frac1{16}`$.

**(iii) at $`t+1`$.** By (iv), $`y\le1.6\cdot6\,y_0/q=9.6\,\varepsilon\sigma^2/1100<0.0088\,\varepsilon\sigma^2`$. Also $`j\ge K(1-\eta)>0.93`$. So $`y/j\le\eta`$ and $`j\phi_s=\rho j/(y+j)\ge\rho(1-\eta)`$. Hence $`F_{w_1}'\ge\rho m(1-\eta)`$ and $`F_{w_{i+1}}'\ge\rho m^{i+1}(1-\eta)`$. With $`B_{w_1}\ge(1-\rho)K(1-\eta)`$,

```math
j'\ge(1-\varepsilon)\,j+\varepsilon(1-\eta)\bigl(\rho+(1-\rho)K\bigr)\ge(\rho+K(1-\rho))(1-\eta).
```

The mirror image gives $`r`$ and the $`B_{w_i}`$. Put $`h_f=\frac\rho{\rho+K(1-\rho)}`$ and $`h_b=\frac{1-\rho}{1-\rho+K\rho}`$. Then $`\phi_s\le h_f/(1-\eta)`$ and $`\beta_d\le h_b/(1-\eta)`$, and

```math
0\le h_f-\rho=\frac{\rho(1-\rho)(1-K)}{\rho+K(1-\rho)}\le\frac{1-K}{4K}\le\frac q{15},\qquad 0\le h_b-(1-\rho)\le\frac q{15}.\qquad\text{(N.3)}
```

**(i) at $`t+1`$.** Follow one group. A forward group at $`v`$ is at $`x`$ one step later, and $`\tilde F_x'=\tilde F_v\,a/(a+z)`$, because the factor $`m`$ cancels. It loses at most $`\tilde F_v\tilde z/\tilde a\le1.01\,Y_t`$, since $`(1+\eta)/(1-2\eta)\le1.01`$. A forward group at $`x`$ becomes $`\tilde F_v'=\tilde F_x+\tilde y\phi_s`$. It gains at most $`1.01\,Y_t`$, since $`\phi_s\le1/(1-\eta)`$. The same holds for the backward groups. So from time 0 to time $`t+1`$ each group has changed by at most

```math
1.01\sum_{\tau\le t}Y_\tau\le1.01\cdot2.6\,Y_0\cdot\frac2q\le\frac{5.3\,y_0}q=\frac{5.3}{1100}\,\varepsilon\sigma^2\le\frac\eta2 .
```

The start error is at most $`\eta/2`$. Together this gives (i) at $`t+1`$.

**(ii) at $`t+1`$.** The forward ants on $`v\to x`$ at time $`t`$ are those that arrive at $`x`$ at time $`t+1`$, before the factor $`m`$. So $`a\phi_v/(Mm^t)=\tilde F_x(t+1)\ge\rho-\sigma_{t+1}-\eta=\rho+\sigma_t-\eta`$, by (i) at $`t+1`$. With $`\tilde B_x(t)\ge1-\rho-\sigma_t-\eta`$ the sum is at least $`1-2\eta`$. So

```math
\tilde a'\ge\frac{(1-\varepsilon)(1-2\eta)+\varepsilon(1-2\eta)}m\ge1-2\eta .
```

The same holds for $`c`$, because $`(\rho-\sigma_t)+(1-\rho+\sigma_t)=1`$.

**(iv) at $`t+1`$.** By (i) and (ii), $`\phi_v\le(\rho+\sigma_t+\eta)/(1-2\eta)\le\rho+\sigma_t+3.02\,\eta`$, and $`\beta_v\le1-\rho+\sigma_t+3.02\,\eta`$. Also $`\phi_s\le h_f+1.01\,\eta`$ and $`\beta_d\le h_b+1.01\,\eta`$. By (N.3), in the step from $`t`$ to $`t+1`$ both $`y`$ and $`z`$ are multiplied by at most $`C+\varepsilon\sigma_t`$, where, with $`\varepsilon\eta=q/100`$,

```math
C=1+\varepsilon\,\frac q{15}+4.03\,\varepsilon\eta\ \le\ 1+0.107\,q .
```

Two consecutive steps give at most

```math
(C+\varepsilon\sigma)(C-\varepsilon\sigma)=C^2-q\le1+0.217\,q-q\le1-0.78\,q .\qquad\text{(N.4)}
```

On the other side $`m^2(1-\frac q2)\ge(1-\frac q6)(1-\frac q2)\ge1-0.667\,q`$. So two steps multiply $`Y`$ by at most $`1-\frac q2`$, the division by $`m^2`$ included. One step multiplies $`Y`$ by at most $`(1+0.107q+\frac12)/m\le1.527\cdot\frac{48}{47}<1.6`$. That is (iv) at $`t+1`$. The claim is proved for all $`t`$.

**End of the proof.** $`Y_t\to0`$ while $`\tilde a,\tilde c\ge1-2\eta`$ and $`j,r>0.93`$, and $`y\le M Y_t`$, $`z\le M Y_t`$. So the shares $`y/(y+j)`$, $`z/(z+r)`$, $`z/(z+a)`$ and $`y/(y+c)`$ tend to 0 exponentially fast. (N.2) is (iv), because $`\tilde y`$ and $`\tilde z`$ are the original pheromone divided by one constant. For the open set, replace the inequalities in (N.1) by strict ones and require positive flows. The set is open and not empty: if $`\rho-\sigma=0`$, for example, take $`0<F_x<\eta M/2`$. ∎

In original units the two groups in the cycle keep their size, up to at most $`\eta M`$. Their part of the colony tends to 0. All other ants use the longer path.

## How this fits with the other results

* **With Theorem E4** ([proof.md](proof.md), section E). E4 gives convergence for every $`A>1`$ if $`P^*`$ meets the rest only at $`s`$ and $`d`$. Here $`P^*`$ meets the cycle at $`v`$.
* **With Theorem B.** After rescaling, the steady state on $`P^*`$ is stable and the one on the longer path is unstable. As with Theorem L, "unstable" only means that some nearby starts leave it.
* **With Theorem L.** L does not contain this case. It needs two paths with the same number of edges and more loss on one of them. Here the loss after rescaling is the same at every vertex, and the longer path is worse because it has more vertices.

## What this does not say

* Nothing for larger growth factors on this graph. (N.0) is sufficient. We do not know the exact border. For graphs with a long cycle see [Q1](proof-long-cycle-and-empty-starts.md#q-a-long-cycle-visited-by-two-bunches).
* Nothing for a start without ants inside. For that see [N′](proof-long-cycle-and-empty-starts.md#n-the-trap-of-theorem-n-from-a-start-without-ants).
* Nothing on graphs without directed cycles.
* Nothing against the theorems or the simulations in the paper. The paper proves its Theorem 2 for two parallel paths.

## Check by program

`checks/check_mult.py` checks the numerical inequalities of the proof in exact fractions, for 11,856 choices of $`\varepsilon,\rho,\sigma,L`$. It then steps the **original** model, with growing inflow, no loss and no rescaling, with 60 digits. It asserts (i) to (iv) at every step, written in original units.

| Start | Result |
|---|---|
| The simplest example, $`\delta=0.1`$ | the largest share of $`P^*`$ falls from $`4.2\cdot10^{-5}`$ to $`2.9\cdot10^{-126}`$ in 3,000 steps |
| The simplest example, $`\delta=0.5`$ | from $`7.2\cdot10^{-6}`$ to $`5.7\cdot10^{-79}`$ in 6,000 steps |
| The simplest example, $`\delta=0.8`$ | from $`4.6\cdot10^{-7}`$ to $`6.6\cdot10^{-66}`$ in 30,000 steps |
| 40 random starts allowed by the theorem, $`L`$ from 3 to 7, unequal inflows | (i) to (iv) hold at each of 400 steps |
| Control: the same three examples, but half of the ants at $`v`$ and half at $`x`$ | $`P^*`$ recovers: all shares are above 0.99 after 4,000, 24,200 and 424,500 steps |
| Control: a start of the same kind with unequal groups, but $`\delta=0.9`$ and $`A=1.1`$ | $`P^*`$ recovers: all shares are above 0.99 after 4,400 steps |

"Largest share" is the largest of the shares at $`s`$, $`d`$ and $`v`$. These runs illustrate the theorem. The proof is the text above.
