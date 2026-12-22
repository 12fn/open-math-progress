# Exactly where the constant pulse loses

> **Status:** written by the AI referee of this project (Anthropic Claude) and checked line by line by a second AI agent (also Claude, in a separate session). The checker found one statement without a proof, the value of the minimum inside the region, and added the proof. No human review. Nothing on this page is in Lean. Two programs with no shared code test the result numerically, see the end of the page.

The notation is that of [proof.md](proof.md): the field bound is 1, $`d=\Delta>0`$, and

```math
w=\sqrt{1+d^2},\qquad L=\frac{2\pi}{w},\qquad \tau(r)=\frac{\sqrt{4\pi^2-r^2}}{d}\quad(|r|\le L).
```

Here $`L`$ is the time of one detuned turn at full field, and $`\tau(r)`$ is the time of one detuned turn at constant field with signed area $`r`$. On $`[0,L]`$ the function $`\tau`$ is strictly decreasing and strictly concave, and $`\tau(L)=L`$. Put

```math
\varepsilon=2\pi-L=(w-1)L=2\pi\Big(1-\frac1w\Big),\qquad
P=2\pi\sin\!\Big(\frac{\pi}{6}-\arctan d\Big)=\frac{\pi(1-\sqrt3\,d)}{\sqrt{1+d^2}} .
```

Throughout, $`0<\varphi<L`$. This is the paper's selective range $`\Delta<\Delta_0`$.

## Theorem 3

**(a) Signed area exactly $`\varphi`$.** The constant pulse of time $`\tau(\varphi)`$ is optimal if and only if $`\varphi\ge P`$. For $`\varphi<P`$ the minimum is $`L+\tau(L-\varphi)`$, and the constant pulse is strictly slower.

**(b) Rotations as in Eq. (2) of the paper, any signed area.** Some constant pulse is optimal if and only if

```math
\varphi\ \ge\ \min\{\varepsilon,P\}.
```

So the constant pulse loses exactly for $`0<\varphi<\min\{\varepsilon,P\}`$. There the fastest constant takes $`\tau(\varphi)`$ and the minimum is $`L+\tau(L-\varphi)`$. In general let $`\psi=\varphi`$ if $`\varphi<\varepsilon`$, and $`\psi=\max(\varphi,2\pi-\varphi)`$ if $`\varphi\ge\varepsilon`$. Then the minimum time is

```math
N=\min\{\tau(\psi),\ L+\tau(L-\psi)\}.
```

**What this means for Conjecture 1.**

* The conjecture fails for every angle in the region of (b), which is nonempty exactly when $`d<1/\sqrt3\approx0.577`$.
* On the edge $`\varphi=P<\varepsilon`$ the constant and the two-piece pulse take the same time. A constant is still optimal there, but not every optimal pulse is constant.
* Everywhere else in the selective range a constant pulse is optimal. This includes $`\varphi=\pi/2`$ and $`\varphi=\pi`$ for every selective offset.

**The largest angle.** As $`d`$ grows, $`\varepsilon`$ increases and $`P`$ decreases. They are equal when $`2(w-1)=1-\sqrt3\,d`$, that is $`d^2+6\sqrt3\,d-5=0`$, so

```math
d=4\sqrt2-3\sqrt3\approx0.4607,\qquad w=6-2\sqrt6,\qquad
\varphi=\pi\Big(1-\sqrt{\tfrac23}\Big)\approx0.1835\,\pi\approx33.03^\circ .
```

The region contains angles as close to this value as one likes, but not the value itself. The minimum time drops suddenly at $`\varphi=\varepsilon`$. There a single full-strength turn in the opposite direction, of time $`L`$, does the job.

| $`\Delta`$ | constant loses for $`\varphi`$ below |
|---|---|
| 0.05 | 0.45° |
| 0.1 | 1.79° |
| 0.2 | 6.99° |
| 0.3 | 15.18° |
| 0.4 | 25.75° |
| 0.4607 | 33.03° |
| 0.5 | 21.57° |
| 0.55 | 7.47° |
| 0.5774 or more | never |

**When the area is prescribed, the range is larger.** In (a) the condition is only $`\varphi<P`$. For each $`\varphi<\pi`$ this holds once $`d`$ is small enough. For $`\varphi=\pi/2`$ it holds exactly when $`d<(4\sqrt3-\sqrt{15})/11\approx0.2777`$: there $`P=\pi/2`$ gives $`11d^2-8\sqrt3\,d+3=0`$, and this is the root with $`1-\sqrt3\,d>0`$. The two answers differ because for $`\varepsilon\le\varphi<\pi`$ the same rotation is reached faster by turning the other way, with area $`\varphi-2\pi`$ and time $`\tau(2\pi-\varphi)<\tau(\varphi)`$. In that range the time $`\tau(\varphi)`$ of the paper's Eq. (12) is therefore not the shortest constant.

## Proof of (a)

By Theorem 2 the minimum is $`\min\{\tau(\varphi),L+\tau(L-\varphi)\}`$. The function $`g(\varphi)=\tau(\varphi)-\tau(L-\varphi)`$ is strictly decreasing on $`[0,L]`$, and $`g(0)=2\pi/d-L`$.

If $`d\ge1/\sqrt3`$ then $`w\le2d`$, so $`2\pi/d\le2L`$ and $`g(0)\le L`$. Hence $`g(\varphi)<L`$ for $`\varphi>0`$ and the constant wins strictly. Also $`P\le0`$.

Let $`d<1/\sqrt3`$. Then $`g(0)>L`$ and $`g(L)=-g(0)<L`$, so $`g=L`$ at exactly one point. We show that this point is $`P`$. Put $`\alpha=\pi/3+\arctan d`$, which lies in $`(\pi/3,\pi/2)`$. Take the two points with polar angles $`\alpha`$ and $`\alpha+\pi/3`$ on the circle of radius $`2\pi`$. Both lie on the upper half. Their chord subtends $`\pi/3`$, so its length is $`2\pi`$, and the vector from the second point to the first has direction $`\alpha-\pi/3=\arctan d`$. This vector is $`2\pi(1/w,d/w)=(L,dL)`$. The first point has horizontal coordinate $`2\pi\cos\alpha=P`$, so the second has $`P-L`$. Points of the upper half circle have the form $`(r,d\,\tau(r))`$. Comparing heights gives $`d\,\tau(P)-d\,\tau(P-L)=dL`$, which is $`g(P)=L`$. Finally $`0<P<L`$ because $`0<\cos\alpha<\cos\arctan d=1/w`$. $`\square`$

## Proof of (b)

**Reversal.** Conjugation by a half turn about $`z`$ replaces $`u`$ by $`-u`$ and leaves the offset unchanged. So the angles $`\varphi`$ and $`-\varphi`$ have the same minimum time. The endpoint for $`-\varphi`$ is the endpoint for $`2\pi-\varphi`$. If $`\varphi\ge\varepsilon`$ then $`2\pi-\varphi\le L`$. Hence $`\psi\in[\pi,L]`$ in this case, and we may replace $`\varphi`$ by $`\psi`$. In all cases $`0<\psi\le L`$, and

```math
\text{either}\quad \psi<\varepsilon\qquad\text{or}\qquad \psi\ge\pi. \qquad\qquad(1)
```

**The time $`N`$ is attained,** by a constant of area $`\psi`$, or by the field $`+1`$ for time $`L`$ followed by a constant of area $`\psi-L`$ for time $`\tau(L-\psi)`$.

**Lemma.** Let $`0\le x\le y\le L`$ and $`y-x\le n\varepsilon`$ for an integer $`n\ge0`$. Then $`\tau(x)\le nL+\tau(y)`$.

*Proof.* The case $`n=0`$ is trivial. Splitting $`[x,y]`$ into $`n`$ pieces reduces the claim to $`n=1`$. As $`\tau`$ is decreasing and concave, $`\tau(x)-\tau(y)`$ is largest, for $`y-x\le\varepsilon`$, when $`y=L`$ and $`x=\max(L-\varepsilon,0)`$. Since $`\tau(L)=L`$, we need $`\tau(x)\le2L`$ for this $`x`$.

* If $`\varepsilon\le L`$, then $`x=2L-2\pi`$. Using $`d^2L^2=4\pi^2-L^2`$, the claim $`4\pi^2-(2L-2\pi)^2\le4d^2L^2`$ becomes $`8\pi L\le16\pi^2`$, which is $`L\le2\pi`$.
* If $`\varepsilon>L`$, then $`x=0`$ and $`w>2`$, so $`d>\sqrt3`$. The claim $`2\pi/d\le2L`$ is $`w\le2d`$, which holds. $`\square`$

If $`y\le x`$ then $`\tau(x)\le\tau(y)`$ trivially. So the conclusion of the Lemma holds for all $`x,y\in[0,L]`$ with $`y\le x+n\varepsilon`$. We use it in this form.

**The competitors.** By Theorem 2, the minimum is attained by $`s\ge0`$ saturated detuned turns of one sign $`\sigma=\pm1`$ and one more turn with constant field and area $`R`$, $`|R|\le L`$. The cost is $`sL+\tau(R)`$, and since $`L=2\pi-\varepsilon`$,

```math
R=\psi+\sigma s\varepsilon+2\pi m\qquad\text{for some integer } m .
```

We show that the cost is at least $`N`$ in every case.

*No saturated turn, $`s=0`$.* For $`m=0`$ the cost is $`\tau(\psi)`$. For $`m=-1`$, $`|R|=2\pi-\psi`$. By (1) this is either at most $`\psi`$, and then $`\tau(R)\ge\tau(\psi)`$, or larger than $`L`$, which is excluded. All other $`m`$ give $`|R|>L`$.

*Case $`s\ge1`$, $`\sigma=+1`$.*

* $`m\ge1`$: $`R>2\pi>L`$, excluded.
* $`m=0`$, or $`m=-1`$ with $`R\ge0`$: $`0\le R\le\psi+s\varepsilon`$. The Lemma gives $`\tau(\psi)\le sL+\tau(R)`$.
* $`m=-1`$, $`R<0`$: $`|R|=L-\psi-(s-1)\varepsilon\le L-\psi`$, so the cost is at least $`L+\tau(L-\psi)`$.
* $`m\le-2`$: $`R\ge-L`$ gives $`s\varepsilon\ge4\pi-L-\psi`$. See (2) below.

*Case $`s\ge1`$, $`\sigma=-1`$.*

* $`m=0`$: $`|R|=|\psi-s\varepsilon|\le\psi+s\varepsilon`$. Use the Lemma.
* $`m=1`$, $`R<0`$: $`|R|=s\varepsilon-\psi-2\pi<\psi+s\varepsilon`$. Use the Lemma.
* $`m=1`$, $`R\ge0`$: $`R=L+\psi-(s-1)\varepsilon\le L`$ gives $`\psi\le(s-1)\varepsilon`$, so $`s\ge2`$. Then $`R-(L-\psi)=2\psi-(s-1)\varepsilon\le(s-1)\varepsilon`$. The Lemma with $`n=s-1`$ gives $`\tau(L-\psi)\le(s-1)L+\tau(R)`$. So the cost is at least $`L+\tau(L-\psi)`$.
* $`m=-1`$: $`|R|=2\pi-\psi+s\varepsilon`$. If $`\psi\ge\pi`$ this is at most $`\psi+s\varepsilon`$, and the Lemma applies. If $`\psi<\varepsilon`$ it exceeds $`2\pi-\varepsilon=L`$, which is excluded.
* $`m\ge2`$: $`R\le L`$ gives $`s\varepsilon\ge4\pi-L+\psi\ge4\pi-L-\psi`$. See (2).
* $`m\le-2`$: $`R\le\psi-4\pi<-L`$, excluded.

*Many turns.* In the two remaining cases put $`y=2\pi-\psi>0`$. Then

```math
s\varepsilon\ \ge\ 4\pi-L-\psi\ =\ y+\varepsilon . \qquad\qquad(2)
```

As $`\tau\ge L`$ and $`L=\varepsilon/(w-1)`$, the cost is at least $`(s+1)L\ge(y+2\varepsilon)/(w-1)`$. By $`(y+2\varepsilon)^2\ge8y\varepsilon`$ and $`d^2=(w-1)(w+1)`$, its square times $`d^2`$ is at least

```math
\frac{8y\varepsilon(w+1)}{w-1}=8yL(w+1)=\frac{16\pi y(w+1)}{w}>y(4\pi-y)=4\pi^2-\psi^2=d^2\tau(\psi)^2 .
```

So the cost exceeds $`\tau(\psi)`$. This proves that the minimum is $`N`$.

**When is $`N`$ the time of a constant?**

* Let $`\varphi\ge\varepsilon`$. Then $`\psi\ge\pi>L/2`$, so $`\tau(\psi)\le\tau(L-\psi)`$ and $`N=\tau(\psi)`$. A constant is optimal.
* Let $`P\le\varphi<\varepsilon`$. By (a), $`N=\tau(\varphi)`$. A constant is optimal.
* Let $`\varphi<\min\{\varepsilon,P\}`$. By (a), $`N=L+\tau(L-\varphi)<\tau(\varphi)`$. It remains to see that no constant is faster than $`\tau(\varphi)`$. The argument in §1 of [proof.md](proof.md) uses only $`p=\varphi/2\pi<1-1/w`$ and $`wp<1`$. These are $`\varphi<\varepsilon`$ and $`\varphi<L`$. So $`\tau(\varphi)`$ is the fastest constant, and no constant is optimal. $`\square`$

The last step does not need Theorem 2: that the two-piece pulse beats every constant in this region follows from §1 of proof.md and the computation in (a).

## An independent check at large angles

For $`\varphi\ge\varepsilon`$ the value $`\tau(\psi)`$ also follows from a known distance formula on the rotation group, without Theorem 2. See [PRIOR_WORK.md](PRIOR_WORK.md).

## A remark on signs

A rotation has two unit quaternions $`\pm q`$. The paper prescribes rotations, so the sign is free. The constant pulse of area $`\varphi`$ takes the detuned spin through one full turn, with quaternion $`-1`$. The two-piece pulse takes it through two, with quaternion $`+1`$. If one also prescribed the sign $`+1`$ there, the two-piece pulse would remain optimal in the region and this constant would not be allowed. If one prescribed $`-1`$, it would be the other way round for these two pulses. We do not study that problem.

## Numerical tests

* `python3 checks/region_check.py` lists all constant pulses and all candidates of Theorem 2 with 60-digit decimals. It compares them with Theorem 3 at random points, very close to the edges and near the corner. It also confirms that slightly wrong edges are noticed.
* `audit-opus/region.py` is the referee's own test at 60,000 random points. It needs numpy.
* `checks/optimise_region.py` does not assume Theorem 2. It looks for faster pulses with 2, 3 and 5 free pieces from random starts, at 17 points inside and outside the region. The best time found agreed with Theorem 3 to six decimals each time, and nothing faster turned up. It needs numpy and scipy and takes a few minutes. Its output is in `checks/optimise_region.out`.

These are tests, not proofs.
