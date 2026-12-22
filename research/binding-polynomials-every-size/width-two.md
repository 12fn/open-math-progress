# The published count for two sites of one kind: two small repairs

Ren, Martini and Torres prove in [Theorem 4.4](https://arxiv.org/pdf/1711.06865#page=11) that a generic binding polynomial for $`n`$ and 2 sites comes from $`4(n!)^3`$ decoupled molecules, counted with labels, or $`2(n!)^2`$ up to renaming sites. **The theorem is correct.** Two steps of the printed proof need a small change. Both changes use the same two-by-two linear system.

> **Status (22 December 2026).** The two steps were noticed by the AI referee of the [three-site proof](audit/AUDIT-n-by-three.md). The repair below was written by a different AI model (Anthropic Claude), which also checked the two steps against the arXiv version. No second reader has checked the repair, and no human has reviewed it. Nothing else on these pages depends on it.

## 1. A sign in Proposition 4.3

The proof sets $`\mu_i=e_i(w)`$, the elementary symmetric functions of the $`w_i`$, and multiplies the equation for $`a_i-\mu_i`$ by $`\mu_n`$. That gives $`(a_i-\mu_i)\mu_n=\mu_{n-i}`$, so

```math
a_i=\mu_i+\frac{\mu_{n-i}}{\mu_n}\quad(1\le i\le n-1),\qquad a_n=\mu_n+\frac1{\mu_n}.
```

The paper prints a minus sign. With the plus sign the Jacobian is no longer invertible at $`(1,\dots,1)`$, because the derivative of $`\mu_n+1/\mu_n`$ vanishes there. It is invertible wherever $`\mu_n\ne\pm1`$. The last coordinate has derivative $`1-\mu_n^{-2}\ne0`$. For fixed $`\mu_n`$ and $`i\ne n-i`$, the pair $`(\mu_i,\mu_{n-i})`$ is transformed by a matrix of determinant

```math
\det\begin{pmatrix}1&1/\mu_n\\1/\mu_n&1\end{pmatrix}=1-\mu_n^{-2}\ne0,
```

and for $`i=n/2`$ the factor is $`1+1/\mu_n\ne0`$. So the map is dominant and two-to-one, as the paper says, and the rest of the proof goes through.

## 2. Convergence in Theorem 4.4

The proof follows a path of solutions $`z(t)`$ whose images $`h(z(t))`$ converge to a generic normalized polynomial $`a^*`$. It concludes that $`z(t)`$ converges because $`h`$ is polynomial. That is not enough in general: under $`(x,y)\mapsto(x,xy)`$ the points $`(t,1/t)`$ run off to infinity while their images $`(t,1)`$ converge. For the binding equations the conclusion does hold.

**Lemma.** Let $`a^*`$ be a generic normalized binding polynomial, and let $`z_t`$ be a sequence of solutions, with nonzero entries, whose polynomials tend to $`a^*`$. Then a subsequence of $`z_t`$ converges to a solution for $`a^*`$ with nonzero entries.

**Proof.** The coefficients along the edges of the polynomial give the lists $`g_i`$, $`h_A,h_B`$ and $`c_i=g_iw_{i,A}w_{i,B}`$ by factoring one-variable polynomials whose limits have nonzero constant and leading terms. So all these numbers tend to 1, their values for a normalized polynomial. Put $`u_i=g_iw_{i,A}`$. Then $`g_iw_{i,B}=g_ic_i/u_i`$, and the middle coefficients are

```math
a_{k,1}=h_A\,e_k(u)+h_B\,e_k\!\left(\frac{g_1c_1}{u_1},\dots,\frac{g_nc_n}{u_n}\right).
```

Let $`P=\prod u_i`$. For $`k=n`$ the equation is a quadratic for $`P`$ with convergent coefficients and nonzero constant term. After passing to a subsequence, $`P`$ tends to a root $`P^*`$ of $`P^2-a^*_{n,1}P+1=0`$. For generic $`a^*`$ we have $`P^*\ne0,\pm1`$.

Let $`M_k`$ be the largest $`\lvert\prod_{i\in K}u_i\rvert`$ over sets $`K`$ of size $`k`$. Suppose the $`u_i`$ do not stay bounded. Pass to a subsequence on which the $`\lvert u_i\rvert`$ keep a fixed order, largest first, and every ratio $`\lvert u_{i+1}/u_i\rvert`$ has a limit in $`[0,1]`$. Since $`P`$ stays bounded and bounded away from zero, some $`u_i`$ tend to infinity and some to zero. Let $`k`$ be the number of $`u_i`$ whose absolute value tends to infinity along a further subsequence on which each $`\lvert u_i\rvert`$ has a limit in $`[0,\infty]`$. Then $`1\le k\le n-1`$, and $`M_k`$ is the product of these $`k`$ values. Every other product of $`u_i`$ over a set of any size is $`O(M_k)`$, and a product over a different set of size $`k`$ is $`o(M_k)`$, because it replaces a value tending to infinity by one that stays bounded. Hence

```math
\lvert e_k(u)\rvert=(1+o(1))M_k\to\infty,\qquad e_{n-k}(u)=O(M_k).
```

Since $`g_ic_i\to1`$, replacing complements gives $`e_k(gc/u)=e_{n-k}(u)/P+o(M_k)`$ and $`e_{n-k}(gc/u)=e_k(u)/P+o(M_k)`$. The equations for $`k`$ and $`n-k`$ become

```math
e_k(u)+\frac{e_{n-k}(u)}{P}=o(M_k),\qquad \frac{e_k(u)}{P}+e_{n-k}(u)=o(M_k).
```

The determinant tends to $`1-(P^*)^{-2}\ne0`$. So $`e_k(u)=o(M_k)`$, a contradiction. If $`k=n/2`$, both equations read $`(1+1/P)\,e_k(u)=o(M_k)`$ with $`1+1/P^*\ne0`$, again a contradiction.

So the $`u_i`$ stay bounded, and since $`P`$ stays away from zero they also stay away from zero. A subsequence converges in the nonzero numbers, and so do $`w_{i,A}=u_i/g_i`$ and $`w_{i,B}=c_i/u_i`$. ∎

**How it is used.** The solutions for $`a^*`$ are finitely many and isolated, with total multiplicity $`4(n!)^3`$. By the lemma every solution for a polynomial close enough to $`a^*`$ lies close to one of them. That is the statement the path argument was meant to give. The remainder of the published proof applies unchanged.
