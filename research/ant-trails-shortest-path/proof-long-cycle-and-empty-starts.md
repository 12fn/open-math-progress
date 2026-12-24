# Proofs: long cycles, and starts without ants

> **Status: AI-generated, read by AI referees, no human review, no Lean.** An AI agent (Claude) wrote these proofs. Two separate AI referees (also Claude) read the author's text and found no mathematical error: one read L′ and N′ ([report](audit/AUDIT-2.md)), the other read Q ([report](audit/AUDIT-3.md)). The text here was rewritten for this page with the same constants and steps, and no referee has read it in this form.

This file is about a mathematical model, not about real ants. The model, the conventions, the scaling and the words *survival*, *share* and *best path* are those of [proof.md](proof.md), section 0. As there, $`\varepsilon=1-\delta`$ and scaled pheromone is used (equation (0.1)). Scaled pheromone is the original pheromone times $`(1-\delta)/\delta`$.

**Contents.** [Q. A long cycle visited by two bunches](#q-a-long-cycle-visited-by-two-bunches) · [L′. The trap of Theorem L from a start without ants](#l-the-trap-of-theorem-l-from-a-start-without-ants) · [N′. The trap of Theorem N from a start without ants](#n-the-trap-of-theorem-n-from-a-start-without-ants) · [Weakest steps](#weakest-steps) · [Checks by program](#checks-by-program)

**The limits first.**

* All three results need a directed cycle, and particular starts. They say nothing on networks without directed cycles. There see [proof-no-cycles.md](proof-no-cycles.md).
* In Q ants are inside at time 0, in one bunch of each kind, and the best path starts with very little pheromone. The cycle must be long. **We do not estimate how long.**
* In L′ and N′ no ants are inside at time 0. Instead the pheromone on the pair of opposite edges is enormous: from $`10^{30}`$ to $`10^{200}`$ in the certified cases.
* None of this contradicts a theorem or a simulation in the paper.

---

## Q. A long cycle visited by two bunches

Theorems L and N need losses, or a growth $`A-1`$, of order $`\varepsilon^2`$. With a longer cycle, order $`\varepsilon`$ is enough.

**Graph $`C_n`$.** $`s\to v\to d`$; a directed cycle $`v\to x_1\to\dots\to x_{n-1}\to v`$ with $`n\ge3`$; and a second path $`s\to w_1\to\dots\to w_r\to d`$, $`r\ge1`$, that shares only $`s`$ and $`d`$ with the rest. Take the scaled model with inflow 1 at both ends. The survival is $`m`$ at $`v`$ and at every $`x_i`$, $`0<m\le1`$. The product of the survivals of $`w_1,\dots,w_r`$ is $`K`$. Put

```math
h=\frac1{1+K},\qquad u=1-\varepsilon+\varepsilon h=1-\frac{\varepsilon K}{1+K},\qquad\text{and assume}\qquad u<m.\qquad\text{(Q.1)}
```

**Theorem Q.** Let (Q.1) hold, and let $`n`$ be so large that $`(1+\frac um)(\frac um)^{n-1}<1`$. Then there is a non-empty open set of starts on $`C_n`$, with positive pheromone on all edges, from which the shares of $`P^*=(s,v,d)`$ at $`s`$, $`d`$ and $`v`$ tend to 0.

**Corollary Q1 (growth by a factor, no leakage).** Let $`0<\delta<1`$, $`A>1`$ and

```math
A^2(A-1)<1-\delta.\qquad\text{(Q.2)}
```

Then, with inflow $`A^t`$ at both ends, there is a network on which an open set of starts, with positive pheromone on all edges, misses the unique shortest path. The network is $`C_n`$ with $`r=2`$ and $`n`$ large: $`P^*`$ has 2 edges and the other path has 3. In original units even the pheromone itself on $`P^*`$ tends to 0.

*Proof.* The rescaling of [Theorem N](proof-multiplicative.md) gives $`m=1/A`$, $`K=m^2`$ and $`\varepsilon=1-\delta/A`$. Then (Q.1) reads $`1-\frac1A<(1-\frac\delta A)/(A^2+1)`$. Multiply by $`A(A^2+1)`$: $`(A-1)(A^2+1)<A-\delta`$. This is $`A^3-A^2<1-\delta`$. ∎

(Q.2) allows $`A`$ up to 1.4656 for $`\delta\to0`$, up to 1.297 for $`\delta=0.5`$, and up to 1.0847 for $`\delta=0.9`$.

**Corollary Q2 (constant inflow, leakage).** Let $`0<K<m<1`$ and

```math
1-m<\frac{\varepsilon K}{1+K}.\qquad\text{(Q.3)}
```

Let every $`w_i`$ have survival below 1. (This is possible since $`K<1`$.) Then $`P^*`$ is the unique best path of $`C_n`$, every interior vertex loses ants, the only cycle has survival $`m^n<1`$, and for large $`n`$ the conclusion of Theorem Q holds.

So the loss per vertex may be of order $`\varepsilon`$, against $`\varepsilon^2`$ in Theorem L. For $`K\to m`$ the condition becomes $`1-m^2<\varepsilon m`$. For $`\varepsilon=0.5`$ any $`m>0.781`$ will do, with $`K`$ close to $`m`$.

**How near is this to the simulations in the paper?** They use $`\delta=0.9`$ and $`A=1.1`$. There $`A^2(A-1)=0.121`$, and $`1-\delta=0.1`$. So they are outside (Q.2), but only just. The losses used in the simulations may lie inside the range of Q2. What separates Theorem Q from the simulations is not mainly the parameters. It is the start and the long cycle.

### Proof of Theorem Q

Write $`y=p_{sv}`$, $`z=p_{vd}`$, $`a`$ for the pheromone on $`v\to x_1`$, $`c`$ on $`x_{n-1}\to v`$, and $`j,l`$ on the first and last edge of the second path. By (Q.1), $`1-\varepsilon\le u<m`$, so $`\kappa:=(1-\varepsilon)/m<1`$.

**Constants, chosen in this order.** Take $`\theta`$ with $`(1+\frac um)(\frac um)^{n-1}<\theta<1`$. For $`\eta\in(0,\frac14)`$ put

```math
\begin{aligned}
c_0&=\frac\varepsilon m(1-2\eta),& c_1&=c_0\,\kappa^{\,n-1},\\
\Pi_0&=\frac1m\Bigl[1-\varepsilon+\frac{\varepsilon h}{1-\eta}+\frac{\varepsilon(1+\eta)}{c_0}\Bigr],& \Pi_1&=\frac1m\Bigl[1-\varepsilon+\frac{\varepsilon h}{1-\eta}+\frac{\varepsilon\eta}{c_1}\Bigr].
\end{aligned}
```

For $`\eta\to0`$, $`\Pi_0\to(u+m)/m`$ and $`\Pi_1\to u/m`$. So we can fix $`\eta`$ with $`\Pi_0\Pi_1^{n-1}\le\theta`$ and $`h/(1-\eta)\le1`$. Let $`M>0`$ be any number, $`C=\max(1,\Pi_0,\Pi_1)`$, and choose $`Y_0>0`$ with

```math
\Bigl(1+\frac2{c_1}\Bigr)\frac{n\,C^nY_0}{1-\theta}\le\frac\eta2,\qquad M\,C^nY_0\le\frac\eta2.\qquad\text{(Q.4)}
```

**The starts.** A tilde means: divided by $`Mm^t`$ at time $`t`$. Let $`Y_t=\max(\tilde y,\tilde z)`$. At time 0 let

* $`0<\tilde y,\tilde z\le Y_0`$ and $`\tilde a,\tilde c\ge c_0`$;
* one forward and one backward *bunch* be at $`v`$: $`\tilde F_v`$ and $`\tilde B_v`$ are within $`\eta/2`$ of 1;
* all other forward ants on the cycle together be at most $`\eta/2`$ (in tilde units), and all other backward ants together too;
* the other cycle edges have positive pheromone;
* $`j,l\ge(1+K)(1-\eta)`$, $`F_{w_i}\ge(1-\eta)\cdot`$(product of the survivals of $`w_1,\dots,w_i`$), and $`B_{w_i}`$ be bounded below in the mirrored way; the other edges of the second path have positive pheromone.

This contains a non-empty open set.

**Claim.** For every $`t=kn+i`$ with $`0\le i<n`$:

* **(i)** the forward bunch, that is all forward ants at the vertex named here at time $`t`$, is at $`v`$ if $`i=0`$ and at $`x_i`$ otherwise. It has size 1 up to $`\eta`$. The other forward ants on the cycle are together at most $`\eta`$. The same holds for the backward bunch, which is at $`v`$ if $`i=0`$ and at $`x_{n-i}`$ otherwise;
* **(ii)** $`\tilde a,\tilde c\ge c_0`$ if $`i=0`$, and $`\tilde a,\tilde c\ge c_0\kappa^i\ge c_1`$ always;
* **(iii)** the bounds on $`j,l,F_{w_i},B_{w_i}`$ in the start hold;
* **(iv)** $`Y_{kn}\le\theta^kY_0`$ and $`Y_{kn+i}\le C^iY_{kn}`$.

At $`t=0`$ this is the start. Assume the claim up to time $`t`$.

**(iii) at $`t+1`$.** By (Q.4), $`y=Mm^t\tilde y\le MC^nY_0\le\eta/2`$, and $`j\ge(1+K)(1-\eta)>\frac34`$. So $`y/j\le\eta`$ and $`j\phi_s=j/(y+j)\ge1-\eta`$. Each $`w_i`$ has one in-edge and one out-edge, so ants only pass through. As in Theorem N, step (iii), all bounds carry over to $`t+1`$. Also $`\phi_s,\beta_d\le h/(1-\eta)\le1`$.

**(i) at $`t+1`$.** All vertices of the cycle have the same survival. So in tilde units the ants on the cycle keep their number, with two exceptions. Forward ants at $`v`$ lose the part $`z/(a+z)\le Y_t/c_1`$, which is at most $`2Y_t/c_1`$ in number, as $`\tilde F_v\le2`$. And $`\tilde y\phi_s\le Y_t`$ new ones arrive. The same holds for backward ants. So all changes up to and including the step from $`t`$ to $`t+1`$ add up to at most

```math
\Bigl(1+\frac2{c_1}\Bigr)\sum_{\tau\le t}Y_\tau\le\Bigl(1+\frac2{c_1}\Bigr)\frac{n\,C^nY_0}{1-\theta}\le\frac\eta2 .
```

With the start error $`\eta/2`$ this gives (i). The bound includes the ants lost to $`z`$ in the present step.

**(ii) at $`t+1`$.** One step without counting deposits gives the factor $`(1-\varepsilon)/m=\kappa`$. This gives $`c_0\kappa^i`$ inside a period. The last step of a period starts at time $`kn+n-1`$. Then the forward bunch is at $`x_{n-1}`$ and uses $`x_{n-1}\to v`$, and the backward bunch is at $`x_1`$ and uses $`v\to x_1`$ backwards. The vertex $`x_{n-1}`$ has only one out-edge and $`x_1`$ only one in-edge, so the whole bunches use these edges. So at time $`(k+1)n`$ both $`\tilde c`$ and $`\tilde a`$ are at least $`\frac\varepsilon m(1-\eta)\ge c_0`$.

**(iv) at $`t+1`$.** In one step $`z`$ is multiplied by $`1-\varepsilon+\varepsilon(\phi_v+\beta_d)`$ and $`y`$ by $`1-\varepsilon+\varepsilon(\phi_s+\beta_v)`$. The division by $`m^t`$ adds the factor $`1/m`$. We have $`\phi_v\le\tilde F_v/\tilde a`$ and $`\beta_v\le\tilde B_v/\tilde c`$. For $`i=0`$ these are at most $`(1+\eta)/c_0`$, so $`Y`$ is multiplied by at most $`\Pi_0`$. For $`i>0`$ only the other ants can be at $`v`$. So $`\phi_v,\beta_v\le\eta/c_1`$, and $`Y`$ is multiplied by at most $`\Pi_1`$. So $`Y_{(k+1)n}\le\Pi_0\Pi_1^{n-1}Y_{kn}\le\theta Y_{kn}`$. The claim is proved.

**End.** $`Y_t\to0`$ exponentially while $`\tilde a,\tilde c\ge c_1`$, so the shares at $`v`$ tend to 0. Also $`y,z\le Mm^tY_t\to0`$ and $`j,l\ge\frac34`$, so the shares at $`s`$ and $`d`$ tend to 0. In Q1 the original pheromone on $`P^*`$ is a constant times $`A^tm^tM\tilde y=M\tilde y`$, or the same with $`\tilde z`$. So it tends to 0 too. ∎

### Remarks on Q

*Why a long cycle helps.* At each visit of the bunches both edges of $`P^*`$ gain at most the factor $`1+u/m`$, whatever $`n`$ is. Between visits they lose the factor $`u/m`$ per step against the cycle. For $`n\to\infty`$ only the condition $`u<m`$ remains.

*A second mechanism.* In L and N two unequal groups make the pheromone go up and down with period 2. Here one bunch in each direction comes back every $`n`$ steps. The case $`n=2`$ of this pattern is Theorem N with $`\sigma=\frac12`$.

*Limits.* The number $`n`$ depends on $`\delta`$ and on $`A`$ or the losses. The pheromone on $`P^*`$ must be small against $`(1-\varepsilon)^n`$.

---

## L′. The trap of Theorem L from a start without ants

The graph is that of [Theorem L](proof-lossy-cycle.md): $`s\to v\to d`$, $`s\to w\to d`$, $`v\to x\to v`$, survival $`m`$ at $`v`$ and $`x`$, and $`K<m`$ at $`w`$.

**Theorem L′.** For every $`\varepsilon\in(0,1)`$ there are $`0<K<m<1`$ and $`Z>0`$ such that the flow with $`f=b=1`$, started with **no ants at interior vertices** and with the scaled pheromone

```math
p_{sv}=p_{vd}=\tfrac12,\qquad p_{sw}=p_{wd}=2,\qquad p_{vx}=p_{xv}=Z,
```

does not go to $`P^*`$: the conclusions of Theorem L hold. The numbers $`K,m,Z`$ can be varied in an open set.

*Proof.* The start is symmetric under reversal ($`s\leftrightarrow d`$, forward and backward, $`v\to x`$ and $`x\to v`$). So the solution is symmetric too. With the notation of Theorem L: $`y=z`$, $`j=r`$, $`a=c`$, $`F_v=B_v`$, $`F_x=B_x`$, $`F_w=B_w`$.

**The limit system** has $`m=K=1`$ and $`1/Z=0`$. For a fixed time $`T`$ the state at time $`T`$ and $`1/a(T)`$ depend continuously on $`(m,K,1/Z)`$ near $`(1,1,0)`$: they come from finitely many rational steps with positive denominators. (Use $`a/Z`$, which stays at least $`(1-\varepsilon)^T`$.) In the limit $`\phi_v=\beta_v=0`$, and all ants that enter the cycle stay in it. Put $`\Omega=y+j`$ and $`e_t=y/\Omega`$, the ants that enter $`P^*`$ at time $`t`$. Then

```math
y(t+1)=y(t)\Bigl(1-\varepsilon+\frac\varepsilon{\Omega(t)}\Bigr),\qquad \Omega(t+1)=(1-\varepsilon)\Omega(t)+\varepsilon(1+B_w(t)),
```

with $`B_w(0)=0`$ and $`B_w(t)=1-e_{t-1}`$ for $`t\ge1`$.

*P\* fades.* Always $`\Omega\ge1`$. So $`y\le\frac12`$, $`e_t\le\frac12`$, and $`B_w(t)\ge\frac12`$ for $`t\ge1`$. Hence $`\Omega(t+1)-1\ge(1-\varepsilon)(\Omega(t)-1)+\frac\varepsilon2`$ for $`t\ge1`$, and $`\Omega(t)\ge1+\frac\varepsilon2`$ for $`t\ge2`$. So for $`t\ge2`$ the number $`y`$ is multiplied by at most

```math
1-\varepsilon+\frac\varepsilon{1+\varepsilon/2}=1-\frac{\varepsilon^2/2}{1+\varepsilon/2}\le1-\frac{\varepsilon^2}3 .
```

So $`y\to0`$ exponentially, and $`M:=\sum e_t\le\sum y(t)\le1+\frac3{2\varepsilon^2}<\frac3{\varepsilon^2}`$.

*The two groups are unequal.* We have

```math
\frac{e_{t+1}}{e_t}=\frac{(1-\varepsilon)\Omega+\varepsilon}{(1-\varepsilon)\Omega+\varepsilon+\varepsilon B_w(t)} .
```

This is 1 for $`t=0`$ and below 1 for $`t\ge1`$. So the alternating sum $`(e_0-e_1)+(e_2-e_3)+\dots`$ is positive. Ants that enter at time $`t`$ are at $`v`$ at time $`t+1`$ and then at every second time. So at large even times $`F_v/M\to E`$ and $`F_x/M\to O`$ with $`E+O=1`$ and $`O-E=\frac1M\cdot`$(alternating sum)$`>0`$. Put $`\omega=E-O`$. Then $`\omega\in(-1,0)`$.

*Theorem L takes over.* With this $`\omega`$ and $`M`$ all of (L.1) holds in the limit system at every large even time $`T`$, with strict inequality: $`y\to0`$, the groups are exact, $`a/M=\infty`$, $`j\to2=1+K`$, $`F_w\to1=K`$. Also $`M<3/\varepsilon^2<300/(\varepsilon^2\omega^2)`$. Fix such a $`T`$. By continuity (L.1), with $`M`$ and $`\omega`$ fixed, holds at time $`T`$ for all $`(m,K,1/Z)`$ close enough to $`(1,1,0)`$. Choose them so close that (L.0) holds too, with $`K<m<1`$. Apply Theorem L from time $`T`$. ∎

**Certified examples.** The proof does not say how large $`Z`$ must be. For the values in this table `checks/cert_lossy_empty.py` proves by interval arithmetic with outward rounding (400 bits) that all hypotheses of Theorem L hold at time $`T`$. Only the printed values are certified.

| $`\varepsilon=1-\delta`$ | $`1-m`$ | $`1-K`$ | $`Z`$ (scaled) | $`T`$ | $`\omega`$ |
|---|---|---|---|---|---|
| 0.2 | $`10^{-6}`$ | $`1.1\cdot10^{-6}`$ | $`10^{40}`$ | 271 | 0.0396 |
| 0.5 | $`10^{-4}`$ | $`1.1\cdot10^{-4}`$ | $`10^{30}`$ | 83 | 0.0825 |
| 0.9 | $`10^{-4}`$ | $`1.1\cdot10^{-4}`$ | $`10^{60}`$ | 37 | 0.107 |
| 0.99 | $`10^{-4}`$ | $`1.1\cdot10^{-4}`$ | $`10^{200}`$ | 32 | −0.110 |

$`T`$ is the first time that works. It may be odd. The sign of $`\omega`$ only says whether $`T`$ is even or odd. Two more certificates, $`\varepsilon=0.9`$ with $`1-K=9\cdot10^{-4}`$ and $`\varepsilon=0.5`$ with $`1-K=1.6\cdot10^{-4}`$, belong to the long runs in `checks/check_empty_long.py`.

---

## N′. The trap of Theorem N from a start without ants

The graph is that of [Theorem N](proof-multiplicative.md): $`s\to v\to d`$, the pair $`v\to x\to v`$, and a path $`s\to w_1\to\dots\to w_{L-1}\to d`$ with $`L\ge3`$ edges. No ants are lost. The inflows are $`fA^t`$ and $`bA^t`$. "Rescaled" is as there: $`m=1/A`$, $`\varepsilon=1-\delta/A`$, and pheromone times $`A^{-t}\varepsilon/(1-\varepsilon)`$.

**Theorem N′.** For every $`\delta\in(0,1)`$ and $`L\ge3`$ there are $`A_0>1`$ and $`Z_0`$ such that for $`f=b=1`$, all $`A\in(1,A_0]`$ and all $`Z\ge Z_0`$ the following start misses the shortest path: **no ants at interior vertices**, rescaled pheromone $`\frac12`$ on $`s\to v`$ and $`v\to d`$, 2 on the first and on the last edge of the long path, any fixed positive numbers on its other edges, and $`Z`$ on $`v\to x`$ and $`x\to v`$. The conclusions of Theorem N hold from some time $`T`$ on.

*Proof.* Here $`f+b=2`$, so Theorem N is used after division of all ants and all pheromone by 2. The start and the equations that matter are symmetric under reversal. So $`y=z`$, $`j=r`$, $`a=c`$, $`F_v=B_v`$, $`F_x=B_x`$ and $`F_{w_i}=B_{w_{L-i}}`$. (The pheromone on the middle long edges influences nothing.) For fixed $`T`$ the state at time $`T`$, with $`a/Z`$ in place of $`a`$, is a continuous function of $`(A,1/Z)`$ near $`(1,0)`$, and $`a/Z\ge(1-\varepsilon)^T`$.

**The limit system** has $`A=1`$, so $`m=1`$ and $`\varepsilon=1-\delta`$, and $`1/Z=0`$. Then $`\phi_v=\beta_v=0`$, and ants that enter the cycle stay in it. With $`\Omega=y+j`$ and $`e_t=y/\Omega`$

```math
y(t+1)=y(t)\Bigl(1-\varepsilon+\frac\varepsilon{\Omega(t)}\Bigr),\qquad \Omega(t+1)=(1-\varepsilon)\Omega(t)+\varepsilon(1+w(t)),
```

where $`w(t)`$ is the backward flow at $`w_1`$: $`w(t)=0`$ for $`t<L-1`$ and $`w(t)=1-e_{t-L+1}`$ for $`t\ge L-1`$. Since $`\Omega(0)=\frac52`$, always $`\Omega\ge1`$. So $`y\le\frac12`$, $`e_t\le\frac12`$, and $`w(t)\ge\frac12`$ for $`t\ge L-1`$. Hence $`\Omega(t)\ge1+\frac\varepsilon2`$ for $`t\ge L`$, and from then on $`y`$ shrinks in each step by a factor at most $`1-\varepsilon^2/3`$. So $`y\to0`$, and $`S=\sum e_t`$ is finite. Also

```math
\frac{e_{t+1}}{e_t}=\frac{(1-\varepsilon)\Omega+\varepsilon}{(1-\varepsilon)\Omega+\varepsilon+\varepsilon w(t)} .
```

This is 1 for $`t<L-1`$ and below 1 for $`t\ge L-1`$. In $`(e_0-e_1)+(e_2-e_3)+\dots`$ all terms are at least 0, and those with $`t\ge L-1`$ are positive. So the alternating sum $`D`$ satisfies $`0<D\le S`$.

An ant that enters at time $`t`$ is at $`v`$ at times $`t+1,t+3,\dots`$ So for even $`T\to\infty`$, $`F_v\to(S-D)/2`$ and $`F_x\to(S+D)/2`$, and the same for the backward ants. After division by 2 (now $`f+b=1`$ and $`\rho=\frac12`$) this is $`F_v=(\frac12+\sigma)M`$ and $`F_x=(\frac12-\sigma)M`$ with

```math
M=\frac S2,\qquad \sigma=-\frac D{2S},\qquad 0<|\sigma|\le\frac12 .
```

**Theorem N takes over.** For large even $`T`$ all of (N.1) holds in the limit system with strict inequality at $`K=m=1`$: $`y\to0`$, $`a/M`$ is infinite, $`j/2\to1=\rho+(1-\rho)`$, and $`F_{w_i}/2\to\frac12`$. Fix $`M`$, $`\sigma`$ and one such $`T`$. By continuity (N.1) holds at time $`T`$ for all $`A`$ close to 1 and all large $`Z`$. And (N.0) holds for $`A`$ close to 1, as $`\sigma`$ is fixed. Apply Theorem N from time $`T`$. (The inflows at time $`T+t`$ are $`A^T`$ times $`A^t`$. After rescaling they are unchanged.) ∎

N′ is a sharper form of N, not a separate discovery. The number $`\sigma`$ is, as in Theorem N, the measure of how unequal the two groups in the cycle are, with $`0<|\sigma|\le\min(\rho,1-\rho)\le\frac12`$. The bound on the growth factor is $`A\le1+(1-\delta)^2\sigma^2/(4L)`$.

**Certified examples.** `checks/cert_mult_empty.py` steps the original model for $`L=3`$ by interval arithmetic with outward rounding (400 bits). Here the pheromone at time 0 is given **in original units**: $`\frac12`$ on both edges of $`P^*`$, 2 on the three edges of the long path, $`Z`$ on the pair. All hypotheses of Theorem N hold at time $`T`$. Only the printed values are certified.

| $`\delta`$ | $`A-1`$ | $`Z`$ (original units) | $`T`$ | $`\sigma`$ |
|---|---|---|---|---|
| 0.01 | $`10^{-4}`$ | $`10^{200}`$ | 27 | 0.0756 |
| 0.1 | $`10^{-4}`$ | $`10^{60}`$ | 32 | −0.0713 |
| 0.5 | $`10^{-5}`$ | $`10^{40}`$ | 73 | 0.0468 |
| 0.8 | $`10^{-6}`$ | $`10^{60}`$ | 235 | 0.0264 |

$`T`$ is the first time that works. It may be odd, which flips the sign of $`\sigma`$.

---

## Weakest steps

1. **Q, claim (i).** The bunches stay bunches only because all stray ants over all time add up to less than $`\eta`$. This uses a geometric sum with constants that depend on $`n`$. The order in which the constants are chosen matters.
2. **Q says "for large $`n`$" and "small enough pheromone on $`P^*`$".** It gives no usable sizes. The nine cases run by the program suggest that moderate $`n`$ can do for some values. They are runs, not proofs.
3. **L′ and N′ use continuity on a fixed time interval.** So they give no bound for $`Z`$, $`m`$ or $`A_0`$. The certified rows are the only sizes we know.
4. **The two certificate programs trust their own list of hypotheses.** The referee found that they do not notice if a hypothesis is loosened in the program. The lists were compared with (L.0), (L.1), (N.0) and (N.1) by reading.

## Checks by program

* `checks/check_long_cycle.py` steps the original model on $`C_n`$ with 120 digits for 40 rounds of the cycle. Growth: $`(\delta,A,n)=(0.05,1.44,114)`$, $`(0.1,1.4,36)`$, $`(0.5,1.1,8)`$, $`(0.5,1.25,33)`$, $`(0.8,1.1,39)`$, $`(0.9,1.07,150)`$. Loss: $`(\delta,m,K,n)=(0.1,0.72,0.715,11)`$, $`(0.5,0.82,0.81,26)`$, $`(0.9,0.96,0.95,153)`$. In all nine the share of $`P^*`$ and the ratio of $`P^*`$ to the cycle fall as proved, and the bunches keep their size. Two controls lie beyond (Q.2): $`(0.5,1.35,40)`$ and $`(0.9,1.1,80)`$. There the same start does not keep its trap, and $`P^*`$ overtakes the cycle.
* `checks/cert_lossy_empty.py` and `checks/cert_mult_empty.py` prove the two tables above, and the two extra certificates.
* `checks/check_empty_long.py` is separately written. With 60 digits, without certified rounding, it follows two empty starts for 60,000 and 100,000 steps. As a control it runs the same networks with $`Z=1`$: there $`P^*`$ wins. It proves nothing; it illustrates.
