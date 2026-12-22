# The global criterion for bold play with inflation below even money

## 1. Statement and model

Let

```math
 0<\alpha<r<1,\quad \tfrac12<w\le p=\frac1{1+r},\quad
 q=1-w,\quad Q=1-p=rp,\quad b=\frac{1+\alpha}{1+r},\quad
 t=\frac{1-b}{rb},\quad d=\frac{1-r}{r^2}.
```

In particular $`p<b<1`$, $`0<t<1`$, and $`1-t=\alpha/(rb)`$.
The gambler at fortune $`0\le f<1`$ stakes $`s\in[0,f]`$. The next fortunes, in units of the new target, are

```math
 x=(f+rs)/(1+\alpha),\qquad y=(f-s)/(1+\alpha)
```

with respective conditional probabilities $`w,q`$. Success means reaching at least one in finite time. Success and zero are absorbing. Bold play stakes $`\min(f,(1+\alpha-f)/r)`$. Write $`B=B_w`$ for its eventual success probability, and $`P=B_p`$ at fair odds with the same inflation. Here fair odds always means $`w = 1/(1+r)`$, fair without inflation. Chen et al. (2005), p. 137, instead call an inflated casino fair when $`w = b`$.

**Theorem 1.** Bold play maximizes success probability at every initial fortune, among all strategies including measurable randomized history-dependent strategies, if and only if

```math
 \boxed{\displaystyle b\ge r\quad\text{or}\quad q^2 B_w(d)\ge w(2w-1).}\qquad\text{(T)}
```

If both alternatives fail, changing just the first stake can improve on bold play.

The [earlier proof](../bold-play-under-inflation/proof.md) gives necessity, the one-step reduction and part of the contraction argument. Sections 4–6 complete sufficiency using bounds on the loss from inflation and a transfer from fair odds. The only external gambling theorem used is the classical zero-inflation theorem of Dubins and Savage for subfair or fair primitive casinos, *How to Gamble If You Must* (1965), as recalled in [Chen, Shepp, Yao and Zhang (2005)](https://doi.org/10.1239/jap/1110381375), §1. We spell out precisely its use below.

## 2. Recursion and one-step reduction

Conditioning gives $`B(0)=0`$, $`B(x)=1`$ for $`x\ge1`$, and

```math
 B(bz)=wB(z)\quad(0\le z\le1),\qquad
 B(b+rbz)=w+qB(z)\quad(0\le z<t).\qquad\text{(1)}
```

The formulas coincide at $`b`$. The bold children below one are $`\min(f/b,1)`$ and $`\max((f-b)/(rb),0)`$, both nondecreasing. Iterating from the goal indicator gives monotonicity of every finite-horizon bold probability, hence of its limit. A single continuing branch of mass at most $`w`$ remains at each application of (1). Thus the truncation error after $`n`$ steps is at most $`w^n`$, and the bounded solution with the stated boundary values is unique. These facts apply also at zero inflation with $`t=1`$.

Every strategy has success probability at most $`f/(1+\alpha)`$ below the goal. Indeed the conditional expected next fortune is
$`(f+((1+r)w-1)s)/(1+\alpha)\le f/(1+\alpha)`$.
Freeze the fortune at absorption. Expectations after the first step can only decrease, and dominate the probability of hitting by the given step. Take increasing limits. In particular

```math
 (1+\alpha)B(x)\le x\quad(0\le x<1).\qquad\text{(2)}
```

For ordered children $`0\le y\le x`$ the parent and stake are

```math
 f=b(x+ry),\qquad s=b(x-y).
```

They are feasible whenever $`f<1`$. Global optimality is equivalent to

```math
 wB(x)+qB(y)\le B(f).\qquad\text{(3)}
```

A reverse strict inequality gives the promised improvement. Conversely (3) bounds the conditional expected next bold value by the current one. Iteration and passage from finite hit probabilities to eventual success prove optimality. If $`x\ge1`$, a bold win also hits and the bold loss leaves at least as much as $`y`$. It suffices to consider $`x<1`$.

Let $`E`$ be the supremum of zero and all excesses in (3) for $`x<1`$. For $`x,y<b`$, write $`x=bX,y=bY`$. If $`x+ry\ge1`$, the parent has value at least $`w`$ and both children have value at most $`w`$. Otherwise the excess is at most $`wE`$ by (1) applied at the parent and both children, using the pair $`X,Y`$ with parent $`x+ry`$. For $`b\le y\le x`$, write $`x=b+rb u,y=b+rb v`$. Then

```math
 f=b+rb(\alpha/r+b(u+rv))<1.
```

Consequently $`b(u+rv)<1`$, and monotonicity and (1) bound the excess by $`qE`$.

In the mixed case write $`x=b+rb u,y=bv`$, where $`0\le u<t,0\le v<1`$, and set $`S=u+v`$. The excess equals

```math
 wq\begin{cases}
 B(u)+B(v)-B(S), & S<t,\\
 B(u)+B(v)-1-B(S-t), & S\ge t.
 \end{cases}\qquad\text{(4)}
```

Indeed $`f=b(b+rb S)=b+rb\,b(S-t)`$, and in the second case $`0\le S-t<1`$, $`b(S-t)<t`$ by feasibility. If all mixed excesses are nonpositive, then $`E\le wE`$, giving (3).

Let $`A,C,D`$ denote the suprema of zero and the respective bounded expressions

```math
\begin{array}{ll}
 A:& B(x)+B(y)-B(x+y),\qquad x,y\ge0,\ x+y<1,\\
 C:& wB(rz)-qB(z),\qquad 0\le z<1,\\
 D:& B(x)+B(y)-1-B(x+y-1),\qquad 0\le x,y<1,\ x+y\ge1.
\end{array}\qquad\text{(5)}
```

Thus $`A=D=0`$ suffices for (3), using $`S-t\ge S-1`$ for $`S\ge1`$ and $`B(S)\le1`$ for $`t\le S<1`$.

## 3. Necessity

Optimality requires $`A=0`$. Any strict violation at summands below a total of one can be scaled by a common $`b^n`$ to put the sum below $`t`$. Its defect scales by $`w^n>0`$ by (1), and (4) now gives a feasible strict improvement. Taking summands $`b,rbz`$ for $`z<t`$ gives $`w B(rz)\le qB(z)`$. Scaling $`z`$ by a power of $`b`$ proves this for every $`z<1`$, $`z\ge0`$. If $`b<r`$, put $`z=b/r=b+rb d<1`$, so $`0<d<t`$. We obtain

```math
 w^2\le q(w+qB(d)),
```

which is (T). The two scalings just described, in reverse order starting from $`z=b/r`$, construct the improving bet when (T) fails.

## 4. Linear bounds and the crossing case

**Lemma 2 (fair odds).** With $`L=\max(1,b/r)`$, for $`0\le x<1`$,

```math
 x-\alpha L\le(1+\alpha)P(x)\le x.\qquad\text{(6)}
```

In particular the loss term is at most $`\alpha`$ when $`b\le r`$, and at most $`\alpha/r`$ everywhere.

**Proof.** The upper bound is (2). Put $`T(x)=(1+\alpha)(x-P(x))/\alpha`$ on $`[0,1]`$. It is bounded with $`T(1)=0`$. Since $`b=(1+\alpha)p`$ and $`rb=(1+\alpha)Q`$, (1) gives

```math
 T(x)=\begin{cases}
 x+pT(x/b),&0\le x<b,\\
 x+QT((x-b)/(rb)),&b\le x<1.
 \end{cases}
```

If $`M=\sup T`$, then $`M\le\max(b+pM,1+QM)`$, hence $`M\le\max(b/Q,1/p)`$. Therefore $`T(x)\le x+pM\le x+L`$, proving (6). $`\square`$

**Lemma 3 (crossing at arbitrary odds).** Whenever $`b\le z<1`$ and $`rz<b`$, we have $`wB(rz)\le q B(z)`$.

**Proof.** Set $`c=q/w\ge r`$, $`\delta=1-w/b\ge0`$, and $`N=\sup_{[0,1]}(x-B(x))`$. For $`x=bv<b`$, the loss equals $`\delta x+w(v-B(v))`$. For $`x=b+rbv<1`$ it equals

```math
 \delta x+(wr-q)v+q(v-B(v))\le\delta x+wN.
```

The loss at one is zero, so $`N\le\delta+wN`$, giving

```math
 B(u)\ge(1-\delta)u-\delta/c\quad(0\le u<1).
```

Write $`z=b+rb u`$. The crossing hypothesis gives $`r+r^2u=rz/b<1`$. Thus

```math
 c+c^2B(u)\ge c(1-\delta)(1+cu)
 =\frac q b(1+cu)
 \ge\frac{r+r^2u}{1+\alpha}\ge B(r+r^2u),
```

where $`q\ge Q`$ and (2) were used. Multiply by $`w^2`$ and apply (1). $`\square`$

## 5. Transferring inequalities to smaller win probabilities

Take the **zero-inflation** bold probability $`H`$ for payout $`r`$ and win probability $`w`$. Its split is at $`p`$. The zero-inflation theorem of Dubins and Savage applies since $`w\le p`$, the stake can range up to the entire fortune and there is no deadline. By its one-step consequence,

```math
 H(pX+QY)\ge w H(X)+q H(Y)\qquad(0\le Y\le X\le1).\qquad\text{(7)}
```

Indeed these are precisely the children of the stake $`p(X-Y)`$ in that game, with the trivial endpoint $`X=Y=1`$ included. Also $`H`$ is nondecreasing by §2.
Two consequences are useful.

**Composition.** The identities $`H(pv)=wH(v)`$ and $`H(p+Qv)=w+qH(v)`$ hold on the entire closed unit interval, including $`v=1`$. Substituting these identities into (1) for $`P`$ shows that $`H\circ P`$ satisfies (1) for $`B`$, including the boundary values. Uniqueness gives

```math
 B=H\circ P.\qquad\text{(8)}
```

Hence any one-step inequality for $`P`$ transfers to $`B`$ by applying $`H`$, then (7) at $`X=P(x),Y=P(y)`$.

**Overflow.** For $`u,v\in[0,1]`$ with $`u+v\ge1`$,

```math
 H(u)+H(v)\le 1+H(u+v-1).\qquad\text{(9)}
```

To see this use (7) with $`X=p+Qu,Y=pv`$. Its parent is $`p+Qp(u+v-1)`$. Expand the three occurrences of $`H`$ and cancel $`wq`$. If $`D=0`$ holds for $`P`$, it therefore holds for $`B`$. Indeed for $`x+y\ge1`$, if $`P(x)+P(y)\le1`$, use $`H(P(x))+H(P(y))\le P(x)+P(y)`$ by (2) at zero inflation and the goal value. Otherwise apply (9) and use $`P(x)+P(y)-1\le P(x+y-1)`$ and monotonicity.

In particular, **when $`b\le r`$, $`D=0`$ at every allowed $`w`$**, whether or not (T) holds. At fair odds this follows immediately from (6). For $`h=x+y-1\ge0`$, $`x,y<1`$,

```math
 (1+\alpha)(P(x)+P(y)-1)\le h-\alpha\le(1+\alpha)P(h).
```

The second transfer above finishes the claim.

## 6. Sufficiency

We record the three cases for $`A`$ explicitly. For $`x\ge y\ge0`$ and $`x+y<1`$,

1. If $`x+y<b`$, dividing the arguments by $`b`$ bounds the defect by $`wA`$.
2. If $`x\ge b`$, write $`x=b+rb u,y=rb z`$. Then $`u+z<t`$, and the defect is

```math
 q[B(u)+B(z)-B(u+z)]+wB(rz)-qB(z)\le qA+C.
```

3. Otherwise $`x,y<b\le x+y`$. Put $`X=x/b,Y=y/b,z=(X+Y-1)/r\in[0,t)`$. The defect is

```math
 w[B(X)+B(Y)-1]-qB(z).\qquad\text{(10)}
```

**Case I, $`b\ge r`$.** We first prove optimality at $`w=p`$. For $`z<b`$ the dilation defect in (5) is bounded by $`pC`$ by scaling, and for $`z\ge b`$ it is nonpositive by Lemma 3 since $`rz<b`$. Thus $`C=0`$. In (10), (6) with $`rL\le1`$ gives

```math
 (1+\alpha)[P(X)+P(Y)-1]\le rz-\alpha
 \le r(z-\alpha L)\le (1+\alpha)rP(z).
```

So (10) is nonpositive. Now $`A\le\max(pA,QA)`$ forces $`A=0`$.
For the second line of (4), use

```math
 (1+\alpha)[P(u)+P(v)-1]\le S-1-\alpha
 \le S-t-\alpha L\le (1+\alpha)P(S-t).
```

Here $`1-t=\alpha/(rb)\ge\alpha L`$, and $`0\le S-t<1`$. Thus (3) holds at fair odds and transfers by (7)–(8) to every $`w\le p`$ in the question. This case includes $`b=r`$.

**Case II, $`b<r`$.** Assume (T). We already know $`D=0`$, so (10) is at most $`wB(rz)-qB(z)\le C`$. Consequently

```math
 A\le\max(wA,qA+C).
```

For $`z<b`$ the dilation defect is at most $`wC`$, and Lemma 3 handles $`z\ge b>rz`$. In the remaining case write $`z=b+rb u,rz=b+rb v`$, with $`u,v<t`$. Then $`u=d+v/r`$ and

```math
\begin{aligned}
 wB(rz)-qB(z)
 &=w(w-q)+q[wB(v)-qB(u)]\\
 &\le w(w-q)-q^2 B(d)+qC+q^2 A\\
 &\le qC+q^2 A.
\end{aligned}
```

The middle step used (5) at $`d,v/r`$ and at $`v/r`$. Thus $`C\le\max(wC,qC+q^2 A)`$, implying $`C\le(q^2/w)A`$ whether or not $`C=0`$. We get $`A\le\max(w,q/w)A`$. Both factors are strictly below one since $`w>1/2`$. Hence $`A=0`$, and §2 proves optimality. This completes Theorem 1. $`\square`$

## 7. Shape of the failure set

**Theorem 4.** For fixed $`r,\alpha`$, either $`b\ge r`$ and there is no failure, or $`b<r`$ and there is exactly one switch. In the latter case bold is optimal up to and including $`w_c`$, and fails for $`w_c<w\le p`$, where $`w_c\in(1/2,p)`$ uniquely solves

```math
 K(w_c)=B_{w_c}(d),\qquad K(w)=w(2w-1)/(1-w)^2.
```

**Proof.** In the second case $`r>(\sqrt5-1)/2`$, so $`p<2/3`$. For two weights in $`[1/2,p]`$, let $`J`$ be the uniform distance of their bold functions. Subtraction in (1) gives $`J\le |w_2-w_1|+pJ`$, since the coefficient multiplying the weight change is in absolute value at most one. Thus the Lipschitz constant is at most $`1/(1-p)<3`$. But $`K'(w)=(3w-1)/(1-w)^3\ge4`$. Hence $`K(w)-B_w(d)`$ is continuous and strictly increasing. It starts negative since $`B_{1/2}(d)\ge 2^{-n}>0`$ whenever $`b^n\le d`$, and ends positive by (2) and $`K(p)=d`$. Apply Theorem 1. $`\square`$

**Theorem 5.** Fix $`r,w`$ and put $`a_*=r+r^2-1`$. If $`a_*\le0`$ the failure set in inflation is empty. Otherwise it is either empty or exactly an open interval

```math
 (a_0,a_*)\qquad (0\le a_0<a_*<r).
```

At fair odds it is the whole $`(0,a_*)`$. At strictly subfair odds, any nonempty interval has $`a_0>0`$. In particular failure need not be monotone in inflation over the full domain. Within $`b<r`$, failure persists as inflation increases.

**Proof.** The restriction $`b<r`$ is exactly $`\alpha<a_*`$. At fixed fortune the two bold children below one are nonincreasing in $`\alpha`$ and nondecreasing in fortune. A coupling on the same outcomes, freezing at the goal, proves that $`B_w(d)`$ is nonincreasing in $`\alpha`$. For $`a_*>0`$ we have $`d<1`$. For any fixed number of steps the event of success on each binary outcome string is closed as a function of $`\alpha\in[0,r)`$. Indeed, extend the two child maps to continuous maps on all nonnegative fortunes by using the same formulas even after success, and test whether any prefix hits. The finite-horizon probability is therefore upper semicontinuous. The error bound $`w^n`$ gives the same property for the limit. Hence the strict failure condition inside $`(0,a_*)`$ is open there, yielding the stated interval. Fair failure follows from (2). For $`w<p`$, the Lipschitz comparison of Theorem 4 at zero inflation gives $`B_w(d)>K(w)`$ there since $`B_p(d)=d`$ at zero inflation by (1) and uniqueness. For continuity from the right at zero inflation, the zero-inflation $`B_w=H`$ is continuous in fortune. Indeed iterating the two zero-inflation branches from the identity preserves continuity with endpoints 0 and 1 and converges uniformly. On $`[0,1)`$ the two bold children tend uniformly in $`x`$ to their zero-inflation counterparts, as follows directly from their formulas. Thus replacing the children in the zero-inflation recursion for $`H`$ by the positive-inflation children incurs a uniform error $`e(\alpha)\to0`$ by uniform continuity of $`H`$. In the new recursion at most one child is in $`(0,1)`$. Hence $`\|B_w-H\|_\infty\le e(\alpha)+w\|B_w-H\|_\infty`$, proving convergence and the assertion near zero. $`\square`$

For example at $`r=3/4,w=4/7`$ failure occurs precisely for $`0<\alpha<5/16`$. Even with strict subfairness, $`r=3/4,w=57/100`$ gives failure at $`\alpha=1/6`$ since $`d/(1+\alpha)=8/21<K(w)=798/1849`$. It gives optimality both near zero and for $`\alpha\ge5/16`$.

## 8. Gain in the failure region

Write $`V(f)`$ for the supremal eventual hit probability, $`G(f)=V(f)-B(f)`$, and $`G_* = \sup_{0\le f\le1} G(f)`$. In this section take $`b<r`$, and put

```math
 \Delta=[w(2w-1)-q^2B(d)]_+,\qquad
 m=\min\{j\ge0:b^j<t\}.
```

**Theorem 6.** We have

```math
 w^{2m+1}q\,\Delta\le G_*\le
 \frac{(1+\alpha)wq}{\alpha b^2(2w-1)}\,\Delta.
\qquad\text{(11)}
```

The upper bound times $`f`$ bounds $`G(f)`$ below the goal. In particular for fixed $`r,\alpha`$ the supremal gain has order $`w-w_c`$ as $`w\downarrow w_c`$ from above. The lower bound in (11) can be realized or exceeded by changing only the first bet.

**Proof.** For the lower bound suppose $`\Delta>0`$. At $`z=b/r`$ the dilation defect is exactly $`\Delta`$. At $`z'=b^m z<t`$ it is $`w^m\Delta`$. The sum $`b+rbz'`$ is below one, and the addition defect of those summands is this same quantity by (1). Use $`u=b^m b, v=b^m rbz'`$ in (4). Their sum is below $`t`$, giving one-step excess $`w^{2m+1}q\Delta`$.

For the upper bound the Case II proof still gives $`A\le\max(wA,qA+C)`$, and now $`C\le\max(wC,\Delta+qC+q^2A)`$. Thus $`wA\le C`$, $`wC\le\Delta+q^2 A`$, and $`(2w-1)A\le\Delta`$. Since $`D=0`$, (4) and the reductions in §2 give $`E\le wqA`$. For parents $`f<b^2`$ both children are below $`b`$, since $`x\le f/b`$. Scaling up the two children and parent as in §2 multiplies the original excess by $`1/w`$. Iterate for positive $`f`$ until the scaled parent first reaches $`b^2`$ or above, remaining below one. Since $`w\le b`$, the original excess is at most $`f E/b^2`$. This also holds trivially at zero and above $`b^2`$.

Let $`F_n`$ be the fortune at step $`n`$ and count its mass only while still below one. The expected live fortune is at most $`f(1+\alpha)^{-n}`$ by the conditional expectation inequality in §2 with the mass at hits discarded. Telescoping the expected increases of the absorbed bold value over all steps therefore bounds the gain by

```math
 (E/b^2)\sum_{n\ge0} f(1+\alpha)^{-n}.
```

Indeed at each finite horizon expected bold value dominates hit probability by then. This proves (11). Finally $`\Delta=q^2[K(w)-B_w(d)]_+`$, and the two-sided Lipschitz comparison in §7 bounds the positive difference above and below by positive constants times $`w-w_c`$ near the switch. $`\square`$

## 9. Exact value, best gain and an optimal rule

Here is a limit formula for all parameters, with a uniform error bound on the probabilities and gain. It uses finite sets of pairs and gives a stationary optimal rule, including in the failure region. The rule can involve real limits. There is no assertion of a finite stopping test for the exact optimal stake. Finite-horizon value approximation with geometric convergence is already in [Chen et al. (2005), §4](https://doi.org/10.1239/jap/1110381375). Subtracting the bold probability and taking suprema already gives geometric bounds on the gain. The selection by limsup has a close precedent in [Long (December 2026), §6](https://hexagonmath.org/pdf/2612.02341v2) for minimum expected time. We give the details for this objective. See [prior work](PRIOR_WORK.md).

Start with $`\mathcal F_0=\{(0,0),(1,1)\}`$. A pair gives a minimum fortune and a hit probability. To form $`\mathcal F_{n+1}`$, include $`(0,0),(1,1)`$ and, for each $`(x,X),(y,Y)\in\mathcal F_n`$ with $`x\ge y`$, include

```math
 (b(x+ry),\ wX+qY)\quad\text{if } b(x+ry)<1.
```

At each cost retain only the greatest probability and discard any pair whose probability is equalled or exceeded at smaller cost. Store one generating pair of children for each interior entry, breaking ties by lexicographic order of their costs. Set

```math
 V_n(f)=\max_{(c,h)\in\mathcal F_n,\ c\le f}h.
```

For $`0\le f<1`$ let $`s_{n+1}(f)=b(x-y)`$ for the children generating the last affordable entry of $`\mathcal F_{n+1}`$, taking zero for the zero entry. At and above one use zero.

**Theorem 7.** Let $`B_n`$ be the bold hit probability through time $`n`$, obtained by iterating (1) from the goal indicator with the boundary values fixed. Then

```math
 \begin{aligned}
 V(f)&=\lim_n V_n(f),&
 G(f)&=\lim_n [V_n(f)-B_n(f)],\\
 G_*&=\lim_n\max_{(c,h)\in\mathcal F_n}(h-B_n(c)),&
 s_*(f)&=\limsup_n s_n(f).
 \end{aligned}
```

The stationary strategy using $`s_*`$ attains $`V`$ from every initial fortune. Each of the three probability or gain formulas has absolute error at most $`(1+\alpha)^{-n}`$ at index $`n`$. Thus the supremal gain is specified even without assuming its attainment as a function of the initial fortune.

**Proof.** By induction $`V_n`$ is the best probability of hitting by time $`n`$. For any bet at a live fortune, round each child down to its last affordable cost at level $`n`$, capping at one. This preserves order and the two continuation values. Their new parent cost is no greater than the fortune, so the expected value is bounded by $`V_{n+1}`$. Conversely, using the stored stake with a surplus over the cost adds the same nonnegative amount to both child fortunes compared with the generating children. By monotonicity this attains at least the stored probability, hence equality by the upper bound. This proves the induction, including the first-stake assertion. Taking mixtures cannot improve the bound.

By the live-fortune estimate of §8 and the success bound of §2 the chance of a later hit on paths still live at step $`n`$ is at most $`f(1+\alpha)^{-n}`$ below the goal, uniformly over strategies. Thus both $`V-V_n`$ and $`B-B_n`$ are in $`[0,(1+\alpha)^{-n}]`$ everywhere. Their difference satisfies the stated absolute bound. Since $`B_n`$ is nondecreasing and $`V_n`$ is constant between successive costs with the left endpoint included, the finite maximum in the formula for $`G_*`$ equals $`\sup_f(V_n(f)-B_n(f))`$. The errors are uniform.

Each $`V_n`$ is upper semicontinuous since each step includes its left endpoint and jumps are upward. Its uniform limit $`V`$ is upper semicontinuous. At each $`f<1`$ choose a subsequence of the finite optimal stakes tending to the indicated limsup in $`[0,f]`$. The equality for the finite-horizon first stake, uniform convergence and upper semicontinuity give

```math
 V(f)\le wV((f+rs_*(f))/(1+\alpha))+qV((f-s_*(f))/(1+\alpha)).
```

The reverse inequality holds for every feasible stake by taking limits in the finite-horizon inequalities. The rule is Borel measurable as a limsup of finite step functions. Iterating the equality gives expected absorbed $`V`$ equal to $`V(f)`$ at each time. The live contribution tends to zero by $`V(x)\le x`$ and the live-fortune estimate, leaving precisely the hit probability. $`\square`$

## 10. Why the two cases use different overflow estimates

The stronger property $`D=0`$ need not hold for $`b>r`$, even under global optimality. For $`r=1/2,\alpha=1/5,w=p=2/3`$ we have $`b=4/5`$. At $`x=y=b`$ the overflow argument is $`3/5`$. By (1),

```math
 P(3/5)=p^2 P(15/16)=p^2(p+Q P(11/32))
 \le p^2(p+Qp^4)<1/3,
```

since $`11/32<b^4`$. But $`2P(b)-1=1/3`$. Thus an attempt to extend the unshifted overflow proof uniformly would fail. The shifted bound used in Case I avoids this obstruction.

## 11. Where the switch moves as inflation varies

**Theorem 8.** Suppose $`r>(\sqrt5-1)/2`$. On $`0<\alpha<a_*`$ the switch $`w_c(\alpha)`$ of Theorem 4 is strictly decreasing and left continuous. It has a countable dense set of downward jumps to its right. These occur exactly when the continuing orbit from $`d`$ reaches the split $`b`$ in finitely many steps. Its range has Lebesgue measure zero.

There is a precise test for nonemptiness in Theorem 5. Compute the root $`w_*`$ of $`K(w)=B_w(d)`$ **at** $`\alpha=a_*`$ (so $`b=r`$). Then a fixed $`w`$ has some failures if and only if $`w>w_*`$. At $`\alpha=a_*`$ itself all these weights have optimal bold play.

**Proof.** The proof of root existence and uniqueness in Theorem 4 works also at $`a_*`$ since $`0<d<1`$. For each $`\alpha\in(0,a_*]`$ write

```math
 F_\alpha(w)=K(w)-B_w(d).
```

Uniformly on $`[1/2,p]`$ its increase over a weight interval is at least the interval length by Theorem 4, and at most a fixed constant times that length by the same Lipschitz bound and boundedness of $`K'`$. Theorem 5 gives monotonicity and left continuity of $`B_w(d)`$ as a function of inflation, the latter by upper semicontinuity and monotonic decrease. Thus the roots are nonincreasing and left continuous, since the distance from any weight to the root is bounded by the absolute value of $`F_\alpha`$ there. The root limit at $`a_*`$ and Theorem 1 give the nonemptiness test. The corresponding limit at zero is $`p`$, by the convergence to the zero-inflation function in §7.

Track the single continuing orbit, starting at $`z_0=d`$. If $`z_i<b`$ take $`z_{i+1}=z_i/b`$ (letter L), and if $`z_i>b`$ take $`z_{i+1}=(z_i/b-1)/r`$ (letter R). Stop at equality. All live states belong to $`(0,1)`$. For any fixed finite strict prefix, the compatible inflations form an interval. This follows inductively since $`z_i`$ is continuous and nonincreasing there and $`b`$ strictly increases. In fact each new state is strictly decreasing. Each finite prefix thus allows at most one next equality, giving countability.

If there is no equality, every finite prefix is locally constant in the parameter. Each such prefix of length $`n`$ determines the value of $`B_w(d)`$ within an interval of width at most $`p^n`$ by (1). Thus the value and the root are continuous there. At equality after a prefix of length $`k`$, the same prefix persists just to the right, followed by a low step. The value at the split is $`w`$, whereas the value at the corresponding state just to the right is bounded by $`w/(1+\alpha)`$ by (2) and the low recursion, using the original inflation in this bound. The prefix multiplies the difference by its strictly positive product of branch weights. Evaluating at the old root and using the uniform upper Lipschitz bound proves a strictly positive drop of the root to the right.

If an open inflation interval were free of equalities, all its parameters would share every strict prefix by continuity and induction. Choose two different parameters in it. The first states after $`d`$ are strictly separated. At each further step the gap grows by at least the reciprocal of the larger $`b`$, which is greater than one. Indeed both forward branches expand at least this much at that larger $`b`$, and decreasing $`b`$ further increases the image of the larger state. This contradicts boundedness. Density of the jumps now gives strict decrease.

Finally restrict to $`\alpha\ge a>0`$. Every R step decreases its state by at least $`1-t=\alpha/(rb)\ge a`$, since the difference between input and output is minimized at input one. No strict prefix can contain $`J`$ consecutive R letters if $`Ja>1`$. For each realized length-$`n`$ prefix with $`j`$ letters L, the spread in roots among parameters sharing it is at most

```math
 \max_{1/2\le w\le p} w^j(1-w)^{n-j}.
```

Indeed evaluate both functions at the first root, use the shared affine recursion, then the lower slope bound. For each fixed $`j`$, take the same maximizing weight for all such words. Summing their bounds gives at most the probability of avoiding a run of $`J`$ letters R in independent trials with that weight. Considering disjoint blocks of length $`J`$ bounds this by $`(1-Q^J)^{\lfloor n/J\rfloor}`$. Thus the range except for the countable equality parameters is covered by intervals of total length at most $`(n+1)(1-Q^J)^{\lfloor n/J\rfloor}`$, tending to zero. Taking a countable sequence $`a\downarrow0`$ proves the result. $`\square`$

## 12. A bounded-size approximation for the gain formula

For a desired error $`0<\varepsilon<1`$, choose $`n`$ with $`(1+\alpha)^{-n}\le\varepsilon/2`$ and an integer $`M\ge 2n/\varepsilon`$. In §9, round each newly computed probability down to a multiple of $`1/M`$ before discarding dominated pairs. After pruning there are at most $`M+1`$ entries at any step. Denote the resulting step functions by $`U_j`$. Then

```math
 0\le V_j-U_j\le j/M\quad(0\le j\le n).
```

Indeed the argument of Theorem 7 identifies the update before rounding with maximizing expected continuation value for the previous step function, using the same affordable costs. That operation preserves order and changes by at most the uniform change in its input, since probabilities sum to one. Taking the floor costs at most $`1/M`$ and commutes with a finite maximum. This proves the estimate by induction.

Consequently the formulas for $`G(f)`$ and $`G_*`$ with the rounded list at time $`n`$ and exact $`B_n`$ give absolute error at most $`\varepsilon`$. Following the stored stakes with the horizon decreasing after each play achieves at least $`U_n(f)`$, by the same surplus argument as in §9 and downward rounding. This gives an $`\varepsilon`$-optimal finite strategy, with any continuation allowed subsequently. For rational input the construction uses only rational operations and comparisons. It requires at most $`n(M+1)^2`$ generated child pairs, without counting the arithmetic cost of handling their denominators.
