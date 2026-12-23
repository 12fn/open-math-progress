# Open questions

None of this is used in the [proof](proof.md).

## 1. Does learning reach the equilibrium?

*Unchecked:* if all players take small enough projected gradient steps of a common size, the gains should converge to the unique equilibrium, because every step lowers $`\Phi`$; this is only a sketch by the referee, and it does not cover the step size used in the paper.

The paper says (p. 8) that if the equilibrium is unique, the gradient update converges to it, and cites Rosen (1965). Rosen's condition can fail here ([proof.md, section 3](proof.md#3-rosens-condition)). We did not examine whether the statement holds without it.

## 2. Symmetric systems that are not negative definite

The paper allows this case in its Remark 2. The gains must then be large enough to make $`K-A`$ positive definite.

**Uniqueness can fail.** Take

```math
A=\begin{pmatrix}-1&\sqrt2\\\sqrt2&-1\end{pmatrix},\qquad\rho_1=\rho_2=10,
```

and let the players use all gains $`k_i\ge0`$ for which $`K-A`$ is positive definite, that is $`(1+k_1)(1+k_2)>2`$. There are at least three equilibria. Two are near $`(0.1812,\,1.4552)`$ and $`(1.4552,\,0.1812)`$. They were found by the referee. The third is near $`(0.624,\,0.624)`$ and was found when this page was put together. The program [exact.py](checks/exact.py) proves in exact arithmetic that all three exist.

The set of allowed gains is not a box here: what one player may choose depends on the other.

**Open:** can there be several equilibria when $`A`$ is not negative definite but every gain vector in some box $`\prod_i[a_i,\overline K_i]`$ is stabilising? The referee found no example in 4,000 random games. That search is not part of `verify.sh`, and nothing is proved.

## 3. Other questions

* Nonsymmetric $`A`$. The cost formula (1) needs symmetry.
* How much worse is the equilibrium than the best joint choice of gains?

## Tempting statements that are false

* *Rosen's condition (15) always holds under strict diagonal dominance.* It fails for two players with penalties $`(1000,0)`$ at the gains $`(5,0)`$.
* *$`\Phi`$ is convex on the whole gain box.* It fails at the same point. It is convex where $`\rho_ik_i^2\le1`$ for all $`i`$, and that is enough.
