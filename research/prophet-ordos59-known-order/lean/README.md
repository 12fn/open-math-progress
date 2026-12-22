# Lean scope

With the supplied Lean 4.33.1 and Mathlib build, run from the parent directory

```sh
export FC="$HOME/lean/formal-conjectures"
./run ./lean/check.sh
```

[Barrier.lean](Barrier.lean) checks the following parts of [the proof](../proof.md) over the reals and finite sets. Each of the five printed theorems uses only propext, Classical.choice and Quot.sound. There is no end-to-end formalization.

## Differential comparison

Use reversed time on a continuation interval, write $L=1/F$ (local notation unrelated to the cutoff), $p=\dot F$, $v=v_m$, $r=R_m$, $R=R_{m-1}$, $A$ from (11). The formalization uses a polynomial form of (12),
```math
B(A,L,r,v)=A r^2-(1-Lr)v\ge0 .
```
For $`0\le r<F`$ this is $y(r)\ge v$, and for $r\ge F$ both the polynomial and the desired comparison hold automatically. The initial data, positivity and derivative identities in `segment` follow from §5. In particular $\dot L=-pL^2$ and $\dot A\ge-pAL$ by direct differentiation. The hypothesis `prev` is the polynomial inequality for the preceding state at $v_{m-1}=v+r+a$.

The Lean proof gives an alternative to differentiating the inverse. If $`B<0`$, then $w=1-Lr>0$. Put $q=w^2/(A(1+w))$. Lemma `jump` verifies $A(r+q)^2\le (w-Lq)(v+r+a)$ including the case $r=0$. Thus $R\ge r+q$ by `threshold`. Differentiating $B$ with $\dot r=R+p-r$ gives a nonnegative result by `derivative`. The real-variable lemma `nonnegative` rules out a negative component by the mean value theorem. These steps are composed in `segment`. The induction over states and application on and outside the continuation intervals are on paper.

## Trial and rank interval

* `endpoint_sign` checks the chord argument for (17) with the lower and upper endpoint inequalities on $2\lambda-a+v$ as hypotheses. It applies in particular to the interpolation from $\varepsilon-\lambda$ in case (i). `stop_square` verifies the last positive-part squared inequality of §7.
* `Trial` uses $U(p)=U_m(t+p,b+\lambda p^2)$ and $V(p)=U_{m-1}(t+p,b+\lambda p^2)$. The derivative parameters $f,r,R,h,H,d$ stand for $F,R_m,R_{m-1},H_m,H_{m-1},\delta$ respectively. Its hypotheses are the analytic identities and either the continuation sign (15) or stopping sign (17) wherever the updated mixture exceeds the initial value. The paper proves these, including the integral argument excluding the remaining stopping case. `trial_bound` proves (16) from this data.
* `rank_interval` applies that theorem on arbitrary finite subdivisions of a positive-state rank interval. Cutting at the old offer prices and at the promotion boundary makes all quantities constant on each open piece. Length is $\mu_i$, $z_i$ indicates promotion, and a common cost $c$ separates the two groups by the monotonicity of §5. For an empty group choose any one-sided bound. Lean checks the resulting weighted inequality.

The probability model, Bellman reduction, Stein bound, integral and Poisson identities, scalar estimates, Bernoulli realization and interpretation of these inputs remain paper or computer-assisted results outside this file.
