# Proof

**Who wrote this.** The proof in section 2 and the counterexample in section 3 were written by the AI referee (Claude) as a replacement for a longer first proof. The supervising AI session read section 2 by hand, see [SECOND-READING.md](audit-opus/SECOND-READING.md). A second AI referee (Claude) checked both sections and wrote the parts of section 3 on two and six players. The derivation in section 1 and some connecting sentences were added when this page was put together.

## 1. The game and its cost

The state follows $`x'=Ax+u`$ with $`A`$ real, symmetric and negative definite. Player $`i`$ uses $`u_i=-k_ix_i`$ with a constant gain $`k_i\in[0,\overline K_i]`$, $`\overline K_i>0`$, and pays $`J_i=\mathrm{E}\int_0^\infty(x_i^2+\rho_iu_i^2)\,dt`$ with $`\rho_i\ge0`$. The starting state satisfies $`\mathrm{E}[x(0)x(0)^T]=I`$.

Let $`K=\mathrm{diag}(k_1,\ldots,k_n)`$ and $`M=K-A`$, which is positive definite for all $`k_i\ge0`$. Then $`x(t)=e^{-Mt}x(0)`$, so $`\mathrm{E}[x(t)x(t)^T]=e^{-2Mt}`$, and its integral over $`t\ge0`$ is $`M^{-1}/2`$. Hence

```math
J_i(k)=\frac{1+\rho_ik_i^2}{2}\,\bigl[(K-A)^{-1}\bigr]_{ii}.\qquad\text{(1)}
```

This is Lemma 1 of Jiang, Cui, Zhang and Cortés. A *Nash equilibrium* is a vector $`k^*`$ in the box $`\prod_i[0,\overline K_i]`$ for which each $`k_i^*`$ minimises $`J_i`$ over $`[0,\overline K_i]`$ while the other gains are fixed.

## 2. Exactly one equilibrium

**Theorem.** Let $`A`$ be symmetric negative definite, $`\rho_i\ge0`$ and $`\overline K_i>0`$. The game has exactly one Nash equilibrium. It is the unique minimiser of

```math
\Phi(k)=\sum_i\log(1+\rho_ik_i^2)-\log\det(K-A)
```

over the box $`B'=\prod_i[0,b_i]`$, where $`b_i=\min(\overline K_i,\rho_i^{-1/2})`$, and $`b_i=\overline K_i`$ if $`\rho_i=0`$.

**Proof.** Write $`(K-A)_{-i}`$ for the matrix without row and column $`i`$. It does not involve $`k_i`$. By Cramer's rule,

```math
\bigl[(K-A)^{-1}\bigr]_{ii}=\frac{\det\bigl((K-A)_{-i}\bigr)}{\det(K-A)},
\qquad\text{so}\qquad
\log(2J_i(k))=\Phi(k)+(\text{a term that does not depend on }k_i).\qquad\text{(2)}
```

So for fixed gains of the others, minimising $`J_i`$ over $`k_i`$ is the same as minimising $`\Phi`$ over $`k_i`$.

*Best responses lie in $`[0,b_i]`$.* The determinant is linear in $`k_i`$: $`\det(K-A)=\det((K-A)_{-i})\,(k_i+s_i)`$, where $`s_i`$ does not depend on $`k_i`$. We have $`s_i>0`$, because $`K-A`$ is positive definite also at $`k_i=0`$. Then

```math
\frac{\partial\Phi}{\partial k_i}=\frac{2\rho_ik_i}{1+\rho_ik_i^2}-\frac1{k_i+s_i},
```

which has the sign of $`\rho_ik_i^2+2\rho_is_ik_i-1`$. For $`\rho_i>0`$ this is positive when $`k_i\ge\rho_i^{-1/2}`$. So no best response exceeds $`\rho_i^{-1/2}`$, and every Nash equilibrium lies in $`B'`$.

*$`\Phi`$ is strictly convex on $`B'`$.* The map $`k\mapsto K-A`$ is affine and injective into the positive definite matrices, and $`-\log\det`$ is strictly convex there. The function $`\log(1+\rho t^2)`$ has second derivative

```math
\frac{2\rho(1-\rho t^2)}{(1+\rho t^2)^2}\ge0\qquad\text{for }\rho t^2\le1.
```

*Conclusion.* Let $`k^*`$ be a Nash equilibrium. It lies in $`B'`$ and minimises $`\Phi`$ in each coordinate separately. For a differentiable convex function on a box, the first-order conditions for each coordinate are together the full first-order conditions. So $`k^*`$ is the global minimiser of $`\Phi`$ on $`B'`$, and by strict convexity there is only one.

Conversely, let $`k^*`$ be this minimiser. Each $`k_i^*`$ minimises $`\Phi(\cdot,k^*_{-i})`$ over $`[0,b_i]`$, and all best responses lie in $`[0,b_i]`$. So $`k^*`$ is a Nash equilibrium. This also proves existence. ∎

By (2) the game is an exact potential game once every cost is replaced by its logarithm.

**The first proof.** The AI agent's original argument showed that the Jacobian of the best-response equations is a P-matrix, meaning that all its principal minors are positive, and then used a uniqueness theorem of Gale–Nikaido type. The referee found it correct, but it relied on a theorem quoted from memory, so the proof above replaces it.

## 3. Rosen's condition

Let $`G(k)`$ be the matrix with entries $`G_{ij}=\partial^2J_i/\partial k_i\partial k_j`$. Rosen's theorem of 1965 gives uniqueness if $`G(k)+G(k)^T`$ is positive definite for all $`k`$ in the box. This is condition (15) of the paper. The paper reports from numerical tests that it always holds when $`A`$ is symmetric and strictly diagonally dominant with negative diagonal. With nonzero penalties this is not so. Take $`n=2`$ and

```math
A=\begin{pmatrix}-2&1\\1&-2\end{pmatrix},\qquad(\rho_1,\rho_2)=(1000,0),\qquad k=(5,0).
```

Then

```math
G=\frac1{2197}\begin{pmatrix}18008&-14998\\7&343\end{pmatrix},\qquad
\det(G+G^T)=-\frac{200023105}{4826809}<0.
```

This needs $`\overline K_1\ge5`$. By continuity the same holds for small $`\rho_2>0`$ and $`k_2>0`$. The gain 5 lies outside $`B'`$, so one can ask whether (15) holds after useless gains are removed.

*Two players: yes.* Let $`P=(K-A)^{-1}`$ and $`s_i=1/P_{ii}-k_i`$. Then $`G_{ii}=P_{ii}^3(1+\rho_is_i^2)`$ and $`G_{ij}=P_{ii}P_{ij}^2(1-\rho_ik_is_i)`$. Put $`g_i=(1+\rho_is_i^2)^{1/2}\ge1`$. On $`B'`$ we have $`(1-\rho_ik_is_i)^2\le g_i^2`$, so $`|G_{12}+G_{21}|\le P_{12}^2(P_{11}+P_{22})g_1g_2`$. Strict dominance gives $`|P_{12}|<\min(P_{11},P_{22})`$, hence $`(G_{12}+G_{21})^2<4G_{11}G_{22}`$.

*Six players: no.* Let $`A`$ have diagonal entries $`-5001`$ and all other entries $`1000`$, let $`\rho=(0,1,1,1,1,1)`$ and $`\overline K=(100,1,1,1,1,1)`$. At the corner $`k=\overline K`$ of $`B'`$ and for $`x=(200,1,1,1,1,1)`$, the number $`x^T(G+G^T)x`$ is about $`-0.01066`$. So (15) alone does not prove the conjecture. We did not examine versions of Rosen's condition with weights for the players.

The same point shows why the theorem uses the smaller box $`B'`$. At $`k=(5,0)`$ we have $`\partial^2\Phi/\partial k_1^2<0`$, so $`\Phi`$ is not convex on all of $`[0,5]\times[0,1]`$.
