# Proof: a cycle that loses ants can still trap the flow

> **Status: AI-generated, read by one AI referee, no human review.** An AI agent (Claude) wrote this proof. A second AI agent (also Claude), which wrote this page, read it step by step and found no error. A separate AI referee (also Claude) checked every line and constant of the author's text, there called Theorem 5, with its own programs, and found no error ([report](audit/AUDIT-2.md)). The text here has the same constants and steps.

This file is about a mathematical model, not about real ants. The model, the scaling and the words *survival*, *share*, *best path* and *lossy cycles* are those of [proof.md](proof.md), section 0. As there, $`\varepsilon=1-\delta`$, and scaled pheromone is used: equation (0.1).

## The statement

**Graph.** Six edges: $`s\to v\to d`$, $`s\to w\to d`$, and $`v\to x\to v`$. The inflows are constant, $`f=b=1`$. Ants survive with $`m`$ at $`v`$ and at $`x`$, and with $`K`$ at $`w`$, where $`0<K<m<1`$. So every interior vertex loses ants. The only $`s`$-$`d`$ paths are $`P^*=s\to v\to d`$ with survival $`m`$, and $`s\to w\to d`$ with survival $`K<m`$. So $`P^*`$ is the unique best path. The only directed cycle has survival $`m^2<1`$.

**Constants.** Fix $`\varepsilon\in(0,1)`$ and $`\omega`$ with $`0<|\omega|\le1`$. The number $`\omega`$ measures how unequal the two groups in the cycle are. Put

```math
q=\varepsilon^2\omega^2,\qquad h=\frac1{1+K},\qquad E=\frac{1+\omega}2,\qquad O=\frac{1-\omega}2,\qquad \eta=\frac{\varepsilon\,\omega^2}{400},\qquad y_0=\frac{\varepsilon^3\omega^4}{220000},
```

and assume

```math
1-\frac q{12}\le m<1,\qquad 1-\frac q{10}\le K<m,\qquad 0<M\le\frac{300}q.\qquad\text{(L.0)}
```

**Theorem L.** Assume (L.0). Take any start (time 0) with

```math
\begin{aligned}
&0<p_{sv},\,p_{vd}\le y_0M,\qquad p_{vx},\,p_{xv}\ge(1-2\eta)M,\\
&|F_v-EM|,\ |B_v-EM|,\ |F_x-OM|,\ |B_x-OM|\ \le\ \tfrac12\eta M,\\
&p_{sw},\,p_{wd}\ge(1+K)(1-\eta),\qquad F_w,\,B_w\ge K(1-\eta).
\end{aligned}\qquad\text{(L.1)}
```

Then the shares of $`P^*`$ at $`s`$, at $`d`$ and at $`v`$ tend to 0 exponentially fast. The state converges to the steady state on the worse path $`s\to w\to d`$. The starts (L.1) contain a non-empty open set of states with positive pheromone on all six edges.

**The simplest example.** Take $`\omega=1`$ and $`M=1`$. For every $`\delta\in(0,1)`$, with $`\varepsilon=1-\delta`$: $`m=1-\varepsilon^2/12`$, $`K=1-\varepsilon^2/10`$. At time 0, one unit of forward ants and one unit of backward ants are at $`v`$, none are at $`x`$, and $`K`$ of each kind are at $`w`$. The scaled pheromone is $`\varepsilon^3/220000`$ on both edges of $`P^*`$, 1 on both edges of the cycle, and $`1+K`$ on both edges of the other path. For $`\delta=0.5`$ this means about 2.1 percent loss at $`v`$ and $`x`$ and 2.5 percent at $`w`$.

## The idea

Ants that go round $`v,x`$ form one group that is at $`v`$ at even times and one that is at $`v`$ at odd times. If the groups are unequal, the pheromone on the edges of $`P^*`$ is multiplied in turn by about $`1+a`$ and $`1-a`$, so it shrinks by the factor $`1-a^2`$ every two steps. The groups shrink too, but only by $`m^2`$ every two steps. If $`m`$ is close enough to 1, then $`P^*`$ fades faster than the cycle, for ever, although both fade. New ants enter the cycle only over $`P^*`$. Their number fades with $`P^*`$, so they cannot even out the groups.

## Proof

Write $`y=p_{sv}`$, $`z=p_{vd}`$, $`a=p_{vx}`$, $`c=p_{xv}`$, $`j=p_{sw}`$, $`r=p_{wd}`$, and a prime for the value one step later. The vertex $`x`$ has one out-edge and one in-edge, so all of $`F_x`$ goes along $`x\to v`$ and all of $`B_x`$ goes back along $`v\to x`$. The model is

```math
\begin{aligned}
&\phi_s=\frac1{y+j},\qquad \beta_d=\frac1{z+r},\qquad \phi_v=\frac{F_v}{a+z},\qquad \beta_v=\frac{B_v}{c+y},\\
&F_v'=m(y\phi_s+F_x),\quad F_x'=m\,a\phi_v,\quad B_v'=m(z\beta_d+B_x),\quad B_x'=m\,c\beta_v,\quad F_w'=K\,j\phi_s,\quad B_w'=K\,r\beta_d,\\
&a'=(1-\varepsilon)a+\varepsilon(a\phi_v+B_x),\qquad c'=(1-\varepsilon)c+\varepsilon(F_x+c\beta_v),\\
&j'=(1-\varepsilon)j+\varepsilon(j\phi_s+B_w),\qquad r'=(1-\varepsilon)r+\varepsilon(r\beta_d+F_w),\\
&y'=y\,(1-\varepsilon+\varepsilon(\phi_s+\beta_v)),\qquad z'=z\,(1-\varepsilon+\varepsilon(\phi_v+\beta_d)).
\end{aligned}
```

A tilde means: divided by $`Mm^t`$ at time $`t`$. Let $`E_t=E`$ for even $`t`$ and $`E_t=O`$ for odd $`t`$. Let $`Y_t=\max(\tilde y,\tilde z)`$ at time $`t`$.

**Claim.** For every $`t\ge0`$:

* **(i)** $`\tilde F_v`$ and $`\tilde B_v`$ differ from $`E_t`$ by at most $`\eta`$, and $`\tilde F_x`$ and $`\tilde B_x`$ differ from $`E_{t+1}`$ by at most $`\eta`$;
* **(ii)** $`\tilde a,\tilde c\ge1-2\eta`$;
* **(iii)** $`j,r\ge(1+K)(1-\eta)`$ and $`F_w,B_w\ge K(1-\eta)`$;
* **(iv)** $`Y_t\le y_0(1-q/100)^{t/2}`$ for even $`t`$, and $`Y_t\le1.677\,y_0(1-q/100)^{(t-1)/2}`$ for odd $`t`$.

At $`t=0`$ this is (L.1). Assume the claim up to time $`t`$. We use: $`\eta\le1/400`$, $`m\ge11/12`$, $`K\ge9/10`$, $`h\le0.5264`$, $`0\le E,O\le1`$ and $`E+O=1`$.

**(iii) at $`t+1`$.** By (iv), $`y\le MY_t\le1.677\cdot300\,\varepsilon\omega^2/220000<\eta`$. Also $`j\ge(1+K)(1-\eta)>1`$. So $`y/j\le\eta`$ and $`j\phi_s=j/(y+j)\ge1-\eta`$. Hence $`F_w'\ge K(1-\eta)`$ and

```math
j'\ge(1-\varepsilon)(1+K)(1-\eta)+\varepsilon\bigl((1-\eta)+K(1-\eta)\bigr)=(1+K)(1-\eta).
```

The same holds for $`r`$ and $`B_w`$. Moreover $`\phi_s,\beta_d\le1/((1+K)(1-\eta))=h/(1-\eta)\le0.54`$.

**(i) at $`t+1`$.** Follow one group. A forward group at $`v`$ at time $`t`$ has size $`\tilde F_v`$. At time $`t+1`$ it is at $`x`$ with size $`\tilde F_x'=\tilde F_v\,a/(a+z)`$, because the factor $`m`$ cancels. So it loses at most $`\tilde F_v\tilde z/\tilde a\le1.01\,Y_t`$, since $`(1+\eta)/(1-2\eta)\le1.01`$. A forward group at $`x`$ becomes $`\tilde F_v'=\tilde F_x+\tilde y\phi_s`$. It gains at most $`0.54\,Y_t`$. The same holds for the backward groups. So from time 0 to time $`t+1`$ each group has changed by at most

```math
1.01\sum_{\tau\le t}Y_\tau\le1.01\cdot2.677\,y_0\cdot\frac{100}q\le\frac{271\,y_0}q=\frac{271}{220000}\,\varepsilon\omega^2\le\frac{\varepsilon\omega^2}{800}=\frac\eta2 .
```

The start error is at most $`\eta/2`$. Together this gives (i) at $`t+1`$.

**(ii) at $`t+1`$.** The forward ants on $`v\to x`$ at time $`t`$ are those that arrive at $`x`$ at time $`t+1`$, before the loss there. So $`a\phi_v/(Mm^t)=\tilde F_x(t+1)\ge E_{t+2}-\eta=E_t-\eta`$, by (i) at $`t+1`$. With $`\tilde B_x(t)\ge E_{t+1}-\eta`$ the sum is at least $`1-2\eta`$. So

```math
\tilde a'\ge\frac{(1-\varepsilon)(1-2\eta)+\varepsilon(1-2\eta)}m\ge1-2\eta .
```

The same holds for $`c`$.

**(iv) at $`t+1`$.** By (i) and (ii), $`\phi_v`$ and $`\beta_v`$ are at most $`(E_t+\eta)/(1-2\eta)`$. So in the step from $`t`$ to $`t+1`$ both $`y`$ and $`z`$ are multiplied by at most $`\Pi(E_t)`$, where

```math
\Pi(e)=1-\varepsilon+\varepsilon\,\frac h{1-\eta}+\varepsilon\,\frac{e+\eta}{1-2\eta}.
```

Put $`u=1-\varepsilon(1-h)`$. Then $`\Pi(e)\le u+\varepsilon e+3.56\,\varepsilon\eta`$ for $`0\le e\le1`$, because

```math
h\Bigl(\frac1{1-\eta}-1\Bigr)\le0.53\,\eta,\qquad \frac{e+\eta}{1-2\eta}-e=\frac{\eta(1+2e)}{1-2\eta}\le3.02\,\eta .
```

Now $`EO=(1-\omega^2)/4`$, so

```math
(u+\varepsilon E)(u+\varepsilon O)=u^2+u\varepsilon+\varepsilon^2EO=\Bigl(u+\frac\varepsilon2\Bigr)^2-\frac{\varepsilon^2\omega^2}4=\Bigl(1+\varepsilon\bigl(h-\tfrac12\bigr)\Bigr)^2-\frac q4.\qquad\text{(L.2)}
```

Since $`h-\frac12=\frac{1-K}{2(1+K)}`$ and $`1-K\le q/10`$, we have $`\varepsilon(h-\frac12)\le0.0264\,q`$, and the square is at most $`1+0.0535\,q`$. Also $`(u+\varepsilon E)+(u+\varepsilon O)=2u+\varepsilon\le2.053`$. As $`\varepsilon\eta=q/400`$, the error terms add at most $`3.56\cdot2.053\,\varepsilon\eta+(3.56\,\varepsilon\eta)^2\le7.4\,\varepsilon\eta=0.0185\,q`$. Hence

```math
\Pi(E)\,\Pi(O)\le1+0.0535q-0.25q+0.0185q=1-0.178\,q .
```

On the other side $`m^2\ge1-q/6\ge1-0.1667\,q`$. So $`\Pi(E)\Pi(O)\le m^2-0.0113\,q\le m^2(1-q/100)`$. For one step, $`\Pi(e)/m\le(1+0.5264+0.009)\cdot\frac{12}{11}<1.677`$.

Dividing by $`Mm^t`$ turns these into statements on $`Y`$. An even step followed by an odd step multiplies $`Y`$ by at most $`\Pi(E)\Pi(O)/m^2\le1-q/100`$, and a single step multiplies it by at most $`1.677`$. That is (iv) at $`t+1`$. The claim is proved for all $`t`$.

**End of the proof.** The numbers $`y=Mm^t\tilde y`$ and $`z=Mm^t\tilde z`$ tend to 0 while $`j,r\ge1`$, so the shares at $`s`$ and $`d`$ tend to 0. Since $`\tilde a,\tilde c\ge1-2\eta`$ while $`\tilde y,\tilde z\to0`$, the shares $`z/(z+a)`$ and $`y/(y+c)`$ at $`v`$ tend to 0. All of this is exponentially fast. By (i) the flows at $`v`$ and $`x`$ are at most $`2Mm^t`$, so all flow and all pheromone on the cycle tend to 0. On the other path $`j\phi_s\to1`$ and $`r\beta_d\to1`$, so $`F_w,B_w\to K`$ and $`j,r\to1+K`$. This is the steady state on the worse path.

**An open set.** Replace the inequalities in (L.1) by strict ones, and require $`F_x,B_x>0`$ and $`F_v,B_v>0`$. The set is open and not empty (for $`\omega=1`$ take $`0<F_x,B_x<\eta M/2`$). ∎

## How this fits with the other results

* **With Theorem D** ([proof.md](proof.md), section D). For fixed losses, $`\delta`$ close enough to 1 works: D gives convergence to the best path from every start. For fixed $`\delta`$, small enough losses can fail: that is Theorem L. The two do not collide. In the example the loss $`1-m`$ is at most $`\varepsilon^2/12`$, so for fixed $`m`$ it needs $`\varepsilon\ge\sqrt{12(1-m)}`$.
* **With Theorem B.** The steady state on $`P^*`$ is locally stable, and the steady state on the worse path is unstable: some starts arbitrarily close to it leave it. Theorem L does not contradict this. Its starts approach the unstable state in a special way, with the unused cycle always much stronger than the unused $`P^*`$. So "only one steady state is stable" does not mean that almost every start goes there.
* **With Theorem E1.** Here $`P^*`$ meets the cycle at $`v`$, so E1 does not apply.
* **With Theorem J.** J needs a cycle with exactly no loss. Theorem L does not.

## What this does not say

* Nothing on graphs without directed cycles. The paper does not exclude directed cycles, and some of its random graphs have edges in both directions. But it also says (arXiv version 3) that ants are "unlikely to turn around on the trail, so that when an ant leaves a terminal, such as a nest or a food source, its distance from that terminal increases over time". So a pair of opposite edges belongs to the generality of the model rather than to the trails it was built for.
* Nothing against the theorems or the simulations in the paper. The paper proves its Theorem 1 for two parallel paths. The starts of Theorem L are special: ants are inside at time 0, in unequal groups, and the best path starts with very little pheromone.
* It does not treat a start without ants inside. [Theorem L′](proof-long-cycle-and-empty-starts.md#l-the-trap-of-theorem-l-from-a-start-without-ants) does, on the same graph, with very much pheromone on the pair of edges.
* The bounds in (L.0) are sufficient. We do not claim that they are necessary. On a graph with a long cycle, losses per vertex of order $`\varepsilon`$ instead of $`\varepsilon^2`$ can be enough ([Q2](proof-long-cycle-and-empty-starts.md#q-a-long-cycle-visited-by-two-bunches)). By (L.2) this way of proof needs $`(1+\varepsilon(h-\frac12))^2-\varepsilon^2\omega^2/4<m^2`$.

## Check by program

`checks/check_lossy.py` checks the numerical inequalities of the proof in exact fractions, for 4,950 pairs $`(\varepsilon,\omega)`$. It then steps the full model with 60 digits and asserts (i) to (iv) at every step.

| Start | Result |
|---|---|
| The simplest example, $`\delta=0.8`$ | the largest share of $`P^*`$ falls from $`3.6\cdot10^{-8}`$ to $`2.9\cdot10^{-60}`$ in 40,000 steps |
| The simplest example, $`\delta=0.5`$ | from $`5.7\cdot10^{-7}`$ to $`2.3\cdot10^{-77}`$ in 10,000 steps |
| The simplest example, $`\delta=0.1`$ | from $`3.3\cdot10^{-6}`$ to $`5.1\cdot10^{-100}`$ in 5,000 steps |
| 60 random starts allowed by the theorem | (i) to (iv) hold at each of 1,500 steps |
| Control: the same three examples, but half of the ants at $`v`$ and half at $`x`$ | $`P^*`$ recovers: all shares are above 0.99 after 599,500, 33,500 and 5,500 steps |
| Control: losses and start of the example for $`\delta=0.5`$, but run with $`\delta=0.95`$ | $`P^*`$ recovers: all shares are above 0.99 after 324,000 steps |

"Largest share" is the largest of the shares at $`s`$, $`d`$ and $`v`$. These runs illustrate the theorem. The proof is the text above.
