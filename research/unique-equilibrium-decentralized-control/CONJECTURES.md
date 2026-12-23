# Open questions

None of this is used in the [proof](proof.md).

## 1. Does learning reach the equilibrium?

*For small steps, yes.* Let all players take projected gradient steps of a common size $`\eta`$ on the full box. Let $`J_{\max}`$ be the largest cost on the box and $`\Lambda`$ a Lipschitz constant of the gradient of $`\Phi`$ there. If $`\eta<2/(J_{\max}\Lambda)`$, the gains converge to the equilibrium. Proof: let $`\Delta`$ be one step. Projection gives $`\Delta_i\,\partial_iJ_i\le-\Delta_i^2/\eta`$, and $`\partial_iJ_i=J_i\,\partial_i\Phi`$. So $`\Phi`$ changes by at most $`-|\Delta|^2\bigl(\frac1{\eta J_{\max}}-\frac\Lambda2\bigr)`$, and $`\Delta\to0`$. At a limit point every player satisfies its first-order condition. Each $`J_i`$ is convex in $`k_i`$, so the limit point is an equilibrium, and there is only one. We did not compare this bound with the step size used in the paper.

The paper says (p. 8) that if the equilibrium is unique, the gradient update converges to it, and cites Rosen (1965). Rosen's condition can fail here ([proof.md, section 3](proof.md#3-rosens-condition)). The argument above does not need it, but it asks for small steps.

## 2. Symmetric systems that are not negative definite

The paper allows this case in its Remark 2. The gains must then be large enough to make $`K-A`$ positive definite.

**Uniqueness can fail.** Take

```math
A=\begin{pmatrix}-1&\sqrt2\\\sqrt2&-1\end{pmatrix},\qquad\rho_1=\rho_2=10,
```

and let the players use all gains $`k_i\ge0`$ for which $`K-A`$ is positive definite, that is $`(1+k_1)(1+k_2)>2`$. There are at least three equilibria. Two are near $`(0.1812,\,1.4552)`$ and $`(1.4552,\,0.1812)`$. They were found by the referee. The third is near $`(0.624,\,0.624)`$ and was found when this page was put together. The program [exact.py](checks/exact.py) proves in exact arithmetic that all three exist.

The set of allowed gains is not a box here: what one player may choose depends on the other.

**It can also fail on a box of stabilising gains.** Keep this matrix and these penalties, and let both players choose from $`[\frac12,\frac34]`$. Since $`(1+\frac12)^2>2`$, every choice is stabilising. At $`(\frac12,\frac34)`$ the derivative of $`J_1`$ in $`k_1`$ has the sign of $`10k_1^2+20s_1k_1-1`$ with $`s_1=1-2/(1+k_2)=-\frac17`$. This is $`\frac1{14}`$ at $`k_1=\frac12`$ and increases with $`k_1`$, so player 1 stays at $`\frac12`$. For player 2, $`s_2=-\frac13`$, and the expression is $`-\frac38`$ at $`k_2=\frac34`$ and smaller below, so player 2 stays at $`\frac34`$. So $`(\frac12,\frac34)`$ is an equilibrium, and so are $`(\frac34,\frac12)`$ and the symmetric point near $`(0.624,\,0.624)`$. A second AI referee found this example. An earlier search of 4,000 random games had missed such cases.

## 3. Other questions

* Nonsymmetric $`A`$. The cost formula (1) needs symmetry.
* How much worse is the equilibrium than the best joint choice of gains?

## Tempting statements that are false

* *Rosen's condition (15) always holds under strict diagonal dominance.* It fails for two players with penalties $`(1000,0)`$ at the gains $`(5,0)`$.
* *$`\Phi`$ is convex on the whole gain box.* It fails at the same point. It is convex where $`\rho_ik_i^2\le1`$ for all $`i`$, and that is enough.
