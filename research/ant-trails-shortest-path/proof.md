# Proofs: ant trails with the linear rule on general graphs

> **Status.** AI-generated: written by one AI agent and read line by line by one AI referee. No human has read it, and there is no Lean proof. The referee's corrections are included. Later theorems are in separate files: L on cycles that lose ants, [proof-lossy-cycle.md](proof-lossy-cycle.md); N on multiplicative growth, [proof-multiplicative.md](proof-multiplicative.md); P, S1 to S3, R and T on networks without directed cycles, [proof-no-cycles.md](proof-no-cycles.md); and Q, L′ and N′, further failures, [proof-long-cycle-and-empty-starts.md](proof-long-cycle-and-empty-starts.md). Two more AI referees have read them ([second report](audit/AUDIT-2.md), [third report](audit/AUDIT-3.md)). Section C is about a model of our own, not the one in the source.

The source is S. Garg, K. Shiragur, D. M. Gordon and M. Charikar, "Distributed algorithms from arboreal ants for the shortest path problem", PNAS 2023, [doi:10.1073/pnas.2207959120](https://doi.org/10.1073/pnas.2207959120), [arXiv:2011.14722](https://arxiv.org/abs/2011.14722) (version 3 was read). It is called "the paper" below.

**Contents.** [0. Model](#0-model-conventions-notation) · [E. Best path on its own, every δ](#e-every-δ-the-best-path-meets-the-rest-of-g-only-at-s-and-d) · [A. All steady states](#a-all-steady-states) · [B. Stability](#b-which-steady-states-are-stable) · [V. The vertex lemma](#v-the-vertex-lemma-used-in-c-and-d) · [C. Continuous time, not the authors' model](#c-continuous-time-all-graphs-not-the-authors-model) · [D. Slow evaporation](#d-the-authors-discrete-rule-on-all-graphs-with-lossy-cycles-for-slow-evaporation) · [F. Additive growth, a positive result](#f-additive-growth-every-δ-the-shortest-path-meets-the-rest-only-at-s-and-d) · [I. Additive growth, the failure](#i-the-extension-of-theorem-2-additive-growth-to-general-graphs-fails-on-a-graph-with-a-directed-cycle-for-every-δ) · [J. A cycle without loss](#j-constant-inflow-a-cycle-with-exactly-zero-loss) · [G. Against the wording of the paper](#g-against-the-exact-wording-of-the-paper) · [H. Trivial failures](#h-trivial-failures-of-a-too-literal-reading) · [L. A cycle that loses ants (separate file)](proof-lossy-cycle.md) · [N. Multiplicative growth (separate file)](proof-multiplicative.md) · [P, S, R, T. No directed cycles (separate file)](proof-no-cycles.md) · [Q, L′, N′. Long cycles, and starts without ants (separate file)](proof-long-cycle-and-empty-starts.md) · [N. Multiplicative growth, the failure (separate file)](proof-multiplicative.md)

## 0. Model, conventions, notation

**Model** (equations (1) to (5) of the paper). A directed graph has two terminals $`s`$ and $`d`$, and $`0<\delta<1`$. Vertex $`v`$ keeps the fraction $`m_v=1-l_v`$ of the ants that reach it. At time $`t`$ the forward flow $`F_u(t)`$ at $`u`$ splits over the out-edges of $`u`$ in proportion to the pheromone $`p(t)`$. The backward flow $`B_v(t)`$ at $`v`$ splits over the in-edges of $`v`$ in proportion to $`p(t)`$. Then

```math
\begin{aligned}
F_v(t+1) &= m_v\,(\text{forward flow entering } v \text{ at time } t),\qquad B_u(t+1) = m_u\,(\text{backward flow entering } u \text{ at time } t),\\
p_e(t+1) &= \delta\,\bigl(p_e(t)+\text{forward flow on } e \text{ at } t+\text{backward flow on } e \text{ at } t\bigr).
\end{aligned}
```

So $`\delta`$ is the fraction of the pheromone that **remains** after one step, and $`1-\delta`$ is the fraction that evaporates. A value of $`\delta`$ near 1 means slow evaporation.

$`F_s(t)=f(t)>0`$ and $`B_d(t)=b(t)>0`$ are given. Ants that reach the other terminal leave. The initial flows $`F_v(0),B_v(0)`$ at interior vertices are arbitrary finite numbers $`\ge 0`$.

**Conventions.**

1. *Only edges with positive starting pheromone matter.* If $`p_e(0)=0`$ then $`e`$ gets no flow and $`p_e(t)=0`$ for ever. (Where all out-edges of a vertex have zero pheromone the rule reads 0/0. We let such ants vanish.) If $`p_e(0)>0`$ then $`p_e(t)\ge\delta^t p_e(0)>0`$. So $`G`$ below always means the graph of edges with $`p_e(0)>0`$, and "best path" means best in that graph. If the best path of the original graph has positive pheromone on all its edges, it is the best path of $`G`$.
2. *Edges into s or out of d.* Forward ants that step into $`s`$ leave, and backward ants that arrive at $`s`$ leave, so an edge $`(v,s)`$ only absorbs forward ants. Redirect all such edges to a new vertex without out-edges. The rest of the dynamics is unchanged. Do the same at $`d`$. So $`s`$ has no in-edges and $`d`$ has no out-edges.
3. *Dead ends.* Forward ants at a vertex without out-edges vanish. So do backward ants at a vertex without in-edges. A vertex with $`m_v=0`$ is a dead end for both directions (split it in two), so from now on $`0<m_v\le 1`$.
4. $`G`$ has no parallel edges and no loops.

**Survival** of a walk is the product of $`m`$ over its interior vertices, with repetition. It is written $`\mu(P)`$ for an $`s`$-$`d`$ path $`P`$. The **best path** is $`P^*=v_0v_1\dots v_k`$ with $`v_0=s`$, $`v_k=d`$ and $`\mu^*=\mu(P^*)>0`$. *Unique best path*: every other $`s`$-$`d`$ path has smaller survival. *Lossy cycles*: every directed cycle has survival $`<1`$.

**Scaling.** Let $`\varepsilon=1-\delta`$. Replace $`p`$ by $`p\,(1-\delta)/\delta`$. The shares defined below do not change, and the pheromone equation becomes

```math
p_e(t+1)=(1-\varepsilon)\,p_e(t)+\varepsilon\,(\text{forward flow on } e+\text{backward flow on } e).\qquad\text{(0.1)}
```

Write $`\mathrm{out}_v`$ and $`\mathrm{in}_v`$ for the total pheromone on the out-edges and in-edges of $`v`$, and $`\phi_u=F_u/\mathrm{out}_u`$, $`\beta_v=B_v/\mathrm{in}_v`$. On $`e=(u,v)`$ the forward flow is $`\phi_u p_e`$ and the backward flow is $`\beta_v p_e`$, so

```math
p_e(t+1)=p_e(t)\,\bigl(1+\varepsilon(\phi_u+\beta_v-1)\bigr).\qquad\text{(0.2)}
```

**What "converges" means.** In the paper's proof (end of its sections A.1 and A.2) it means: for every edge $`(u,v)`$ of the best path, $`p_{uv}/\mathrm{out}_u\to1`$ and $`p_{uv}/\mathrm{in}_v\to1`$. That is the meaning used here. We call these ratios the *shares*.

---

## E. Every δ: the best path meets the rest of G only at s and d

**Theorem E1.** Let $`f(t)=f>0`$ and $`b(t)=b>0`$ be constant, $`0<\delta<1`$, and let all edges of $`P^*`$ have positive starting pheromone. Suppose no interior vertex of $`P^*`$ lies on an edge of $`G`$ outside $`P^*`$. The rest of $`G`$ is arbitrary (cycles, lossless cycles and dead ends are allowed). If $`P^*`$ is the unique best path, then all shares on $`P^*`$ tend to 1, and the pheromone on $`P^*`$ tends to that of the steady state on $`P^*`$ alone.

*Walks.* The proof uses that every $`s`$-$`d`$ *walk* other than $`P^*`$ has survival at most some $`\mu_2<\mu^*`$. This is automatic. A walk from $`s`$ to $`d`$ other than $`P^*`$ cannot use an interior vertex of $`P^*`$: these vertices have one in-edge and one out-edge, so the walk would then be $`P^*`$ itself. So it contains an $`s`$-$`d`$ path other than $`P^*`$, and its survival is at most that of the path. There are finitely many paths.

**Corollary E2 (parallel paths).** For any number of parallel paths of any lengths between $`s`$ and $`d`$, any $`\delta`$, any leakages and any start with positive pheromone on the unique best path, the flow converges to the best path. For two paths this is the paper's Theorem 1.

### Proof of E1

Let $`e_j=(v_{j-1},v_j)`$, $`p_j`$ its pheromone, $`a(t)=p_1/\mathrm{out}_s`$ and $`c(t)=p_k/\mathrm{in}_d`$. The interior vertices of $`P^*`$ have a single in-edge and a single out-edge, so an ant that enters $`P^*`$ stays on it. For $`t\ge k`$ (ants present at time 0 have left $`P^*`$):

```math
\begin{aligned}
p_1(t+1)&=(1-\varepsilon)p_1(t)+\varepsilon\,\bigl(f\,a(t)+b\mu^*\,c(t-k+1)\bigr),\\
p_k(t+1)&=(1-\varepsilon)p_k(t)+\varepsilon\,\bigl(b\,c(t)+f\mu^*\,a(t-k+1)\bigr).
\end{aligned}\qquad\text{(E.1)}
```

(A backward ant that takes $`e_k`$ at time $`\tau`$ is on $`e_1`$ at time $`\tau+k-1`$.) Put $`o^*=f+b\mu^*`$, $`i^*=b+f\mu^*`$ and $`w=b\mu^*/o^*`$. Since $`p_1=a\,\mathrm{out}_s`$,

```math
\frac{p_1(t+1)}{p_1(t)}=(1-\varepsilon)\cdot1+\varepsilon(1-w)\,\frac{o^*}{\mathrm{out}_s}+\varepsilon w\,\frac{o^*}{\mathrm{out}_s}\cdot\frac{c(t-k+1)}{a(t)}.
```

The three weights are positive and add to 1. By concavity of the logarithm, and $`\log x\ge1-1/x`$,

```math
\log p_1(t+1)-\log p_1(t)\ \ge\ \varepsilon\Bigl[\,1-\frac{\mathrm{out}_s}{o^*}+w\,\bigl(\log c(t-k+1)-\log a(t)\bigr)\Bigr].\qquad\text{(E.2)}
```

Let $`\mathrm{arr}_s(t)`$ be the total backward flow on the out-edges of $`s`$ at time $`t`$ (all of it leaves). By (0.1) summed over these edges, $`\mathrm{out}_s(t+1)=(1-\varepsilon)\mathrm{out}_s(t)+\varepsilon(f+\mathrm{arr}_s(t))`$, that is

```math
\varepsilon\,(o^*-\mathrm{out}_s(t))=\mathrm{out}_s(t+1)-\mathrm{out}_s(t)+\varepsilon\,(b\mu^*-\mathrm{arr}_s(t)).\qquad\text{(E.3)}
```

Multiply (E.2) by $`o^*/(b\mu^*)=1/w`$ and insert (E.3). Do the same at $`d`$, with $`(o^*,b\mu^*)`$ replaced by $`(i^*,f\mu^*)`$. With

```math
U(t)=\frac{o^*}{b\mu^*}\log p_1+\frac{i^*}{f\mu^*}\log p_k-\frac{\mathrm{out}_s}{b\mu^*}-\frac{\mathrm{in}_d}{f\mu^*}+\varepsilon\sum_{i=1}^{k-1}\bigl[\log a(t-i)+\log c(t-i)\bigr]
```

the logarithms telescope: the last sum changes by $`\varepsilon[\log a(t)-\log a(t-k+1)+\log c(t)-\log c(t-k+1)]`$. The result is

```math
U(t+1)-U(t)\ \ge\ \varepsilon\Bigl[\frac{b\mu^*-\mathrm{arr}_s(t)}{b\mu^*}+\frac{f\mu^*-\mathrm{arr}_d(t)}{f\mu^*}\Bigr]\qquad(t\ge k).\qquad\text{(E.4)}
```

*Upper bound.* $`p_1\le\mathrm{out}_s`$, $`p_k\le\mathrm{in}_d`$, $`a,c\le1`$, and $`x\mapsto A\log x-Bx`$ is bounded above on $`(0,\infty)`$ for $`A,B>0`$. So $`U\le U_{\max}<\infty`$. $`U`$ is finite at every time because $`p_1,p_k>0`$.

*Arrivals.* An ant that leaves $`d`$ at time $`\tau`$ takes $`P^*`$ with probability $`c(\tau)`$ and then reaches $`s`$ with probability $`\mu^*`$. Otherwise it reaches $`s`$ with probability at most $`\mu_2`$. Ants present at time 0 add a finite total $`A_0`$. So for $`T\ge k`$

```math
\begin{aligned}
\sum_{t=k}^{T}\mathrm{arr}_s(t)&\le A_0+\sum_{\tau=0}^{T}b\,\bigl[\mu^*-(\mu^*-\mu_2)(1-c(\tau))\bigr],\\
\sum_{t=k}^{T}(b\mu^*-\mathrm{arr}_s(t))&\ge b(\mu^*-\mu_2)\sum_{\tau=k}^{T}(1-c(\tau))-A_0-k\,b\mu^*.
\end{aligned}
```

(Ants still in transit at $`T`$ only help.) The same holds at $`d`$ with $`a`$. Summing (E.4) over $`k\le t\le T`$:

```math
\varepsilon\,\Bigl(1-\frac{\mu_2}{\mu^*}\Bigr)\sum_{t=k}^{T}\bigl[(1-a(t))+(1-c(t))\bigr]\ \le\ U_{\max}-U(k)+\text{const}.
```

The right side does not depend on $`T`$. So $`\sum(1-a)`$ and $`\sum(1-c)`$ are finite, and $`a,c\to1`$. All other shares on $`P^*`$ equal 1 at all times. By (E.1), $`p_1`$ and $`p_k`$ converge, and so does each $`p_j`$, which obeys the same linear recursion with a convergent input. ∎

*Remarks.* (i) $`k=1`$ (a direct edge from $`s`$ to $`d`$, $`\mu^*=1`$) is included; the last sum in $`U`$ is then empty. (ii) The total time with $`a<1-\eta`$ is at most $`\text{const}/\eta`$. (iii) Used: constant $`f,b>0`$; positive pheromone on all edges of $`P^*`$; uniqueness; the condition "meets the rest only at $`s`$ and $`d`$". Not used: any bound on $`\delta`$, lossy vertices, acyclicity, the starting flows.

**Theorem E3 (ties).** As in E1, but let $`P^1,\dots,P^r`$ ($`r\ge2`$) be all the paths of survival $`\mu^*`$, each meeting the rest of $`G`$ only at $`s`$ and $`d`$. If all of their edges have positive starting pheromone, then the shares $`a_i,c_i`$ of $`P^i`$ at $`s`$ and at $`d`$ converge to a common limit $`x_i>0`$, and $`x_1+\dots+x_r=1`$. So a tie is never broken completely. The limit depends on the start.

*Proof.* Let $`k_i`$ be the length of $`P^i`$. (E.4) holds for each $`U_i`$ (same $`o^*,i^*,\mu^*`$, own $`k_i`$). Put $`a=\sum a_i`$, $`c=\sum c_i`$. Count arrivals exactly for the tied paths, where an ant that leaves $`d`$ at $`\tau`$ on $`P^i`$ arrives at $`\tau+k_i-1`$:

```math
\begin{aligned}
\sum_{t=k}^{T}(b\mu^*-\mathrm{arr}_s(t))&=\text{const}+Q_s(T)+b\mu^*\sum_i\ \sum_{T-k_i+2\le\tau\le T}c_i(\tau),\\
Q_s(T)&=\sum_{\tau\le T}b\mu^*(1-c(\tau))-(\text{arrivals by time } T \text{ that did not come by a tied path}).
\end{aligned}
```

Exactly as in E1, $`U_i\le\text{const}`$ and $`Q_s(T)\ge b(\mu^*-\mu_2)\sum(1-c)-\text{const}`$, so $`\sum(1-c)<\infty`$ and $`\sum(1-a)<\infty`$. The total arrivals not on tied paths are then finite too, so $`Q_s`$ and $`Q_d`$ converge. Hence

```math
S_i(T)=U_i(T)-\varepsilon\sum_j\sum_{l=1}^{k_j-1}\bigl[a_j(T-l)+c_j(T-l)\bigr]
```

is nondecreasing up to a convergent term, and bounded above, so it converges to a finite limit. (The index shift between $`T`$ and $`T+1`$ follows from (E.4), which bounds $`U_i(T+1)`$.) So the loss in every inequality used in (E.2) tends to 0. The loss in $`\log x\ge1-1/x`$ tends to 0 only if $`\mathrm{out}_s\to o^*`$. The loss in the concavity inequality tends to 0 only if the two arguments other than 1 tend to 1, as the weights are fixed and positive. So $`c_i(t-k_i+1)/a_i(t)\to1`$, likewise $`a_i(t-k_i+1)/c_i(t)\to1`$, and $`p_1^i(t+1)/p_1^i(t)\to1`$; with $`\mathrm{out}_s\to o^*`$ also $`a_i(t+1)/a_i(t)\to1`$. Hence $`a_i(t-l)/a_i(t)\to1`$ and $`c_i(t)/a_i(t)\to1`$ for each fixed $`l`$. Therefore, with $`G_i=\frac{o^*}{b\mu^*}+\frac{i^*}{f\mu^*}+2\varepsilon(k_i-1)>0`$,

```math
G_i\log a_i(T)-z(T)\to L_i\ (\text{finite}),\qquad z(T)=2\varepsilon\sum_j(k_j-1)\,a_j(T).
```

So $`a_i(T)=\exp((L_i+z(T))/G_i)+o(1)`$, and $`\sum_i a_i\to1`$. The function $`z\mapsto\sum_i\exp((L_i+z)/G_i)`$ is strictly increasing and continuous, so $`z(T)`$ converges, and each $`a_i(T)`$ converges to a positive number. ∎

**Theorem E4 (multiplicative growth; a corollary of E1 by rescaling; the authors of the paper use the same rescaling in their simulations, appendix C.1.2).** Let $`l_v=0`$ for all $`v`$, $`f(t)=A^tf`$, $`b(t)=A^tb`$ with $`f,b>0`$ and $`A>1`$. Let $`P^*`$ be the unique $`s`$-$`d`$ path with fewest edges, with positive starting pheromone, meeting the rest of $`G`$ only at $`s`$ and $`d`$. Then all shares on $`P^*`$ tend to 1.

*Proof.* Put $`\hat p(t)=A^{-t}p(t)`$, and the same for $`F,B`$ (original units, equation (5) of the paper). Then $`\hat p(t+1)=(\delta/A)(\hat p+\text{forward}+\text{backward})`$ with the rescaled flows, $`\hat F_v(t+1)=(1/A)\cdot(\text{rescaled inflow})`$, and the inflows at $`s`$ and $`d`$ are constant. This is the model with $`\delta'=\delta/A\in(0,1)`$ and leakage $`1-1/A`$ at every interior vertex. A path with $`k`$ edges has survival $`A^{-(k-1)}`$, so $`P^*`$ is the unique best path. Shares are not changed by the scaling. Apply E1 (or E3 for ties between shortest paths). ∎

---

## A. All steady states

Standing assumption of A and B: constant $`f,b>0`$ and lossy cycles. A steady state is a triple $`(p,F,B)`$, $`p\ge0`$, that the model maps to itself. Its *support* is the graph of edges with $`p_e>0`$; "used" means in the support.

**Theorem A1.** (i) Let the support contain an $`s`$-$`d`$ path. Then every used edge lies on a used $`s`$-$`d`$ path, the used graph has no directed cycle, and all used $`s`$-$`d`$ paths have the same survival $`\mu`$. For a used vertex $`u`$ let $`\mu_u`$ be the survival from $`s`$ to $`u`$ with $`m_u`$ included ($`\mu_s=1`$); it does not depend on the used path. Then there is a unit $`s`$-$`d`$ flow $`x`$ ($`x_e>0`$ exactly on used edges, conserved at interior vertices, total 1) with

```math
p_e=x_e\,\bigl(f\mu_u+b\mu/\mu_u\bigr)\quad\text{for } e=(u,v)\qquad\text{(scaled pheromone)}.\qquad\text{(A.1)}
```

Conversely, every unit $`s`$-$`d`$ flow $`x`$ whose support is acyclic with all $`s`$-$`d`$ paths of equal survival $`\mu`$ gives a steady state by (A.1). So the steady states of this kind are the single-path states and, for each set of paths of equal survival whose union contains no directed cycle and no $`s`$-$`d`$ path of another survival, the mixtures of their states. For tied best paths the union always has this property, because directed cycles are lossy. For other ties it need not. Example: edges s-a, s-b, a-w, b-w, w-c, w-e, c-d, e-d with $`m_a=m_e=1/2`$, $`m_b=m_c=4/5`$, $`m_w=1`$. The paths s-a-w-c-d and s-b-w-e-d both have survival $`2/5`$, but s-b-w-c-d has $`16/25`$. (An earlier version said "for each tie"; a referee corrected it. Nothing else used that sentence.)

(ii) Let the support contain no $`s`$-$`d`$ path. Then it splits into a part $`S`$ reached from $`s`$ and a part $`T`$ from which $`d`$ is reached, disjoint. On $`S`$ the ants of $`s`$ run into dead ends: $`\beta=0`$, $`p_e`$ is the forward flow on $`e`$, $`\mathrm{out}_s=f`$, and $`\mathrm{out}_v=m_v\mathrm{in}_v`$ at each $`v`$ with a used out-edge. $`T`$ is the mirror image. Any such $`p`$ is steady. (If $`s`$ has no used out-edge its ants vanish at once; same at $`d`$.)

*Proof.* By (0.2),

```math
\phi_u+\beta_v=1\quad\text{on each used edge }(u,v).\qquad\text{(A.2)}
```

Let $`v`$ be an interior vertex with used in- and out-edges. By (A.2), $`F_v=m_v\sum_{\mathrm{in}}\phi_up_e=m_v(1-\beta_v)\mathrm{in}_v`$ and $`B_v=m_v(1-\phi_v)\mathrm{out}_v`$. With $`F_v=\phi_v\mathrm{out}_v`$ and $`B_v=\beta_v\mathrm{in}_v`$:

```math
\phi_v\,\mathrm{out}_v=m_v(1-\beta_v)\,\mathrm{in}_v,\qquad \beta_v\,\mathrm{in}_v=m_v(1-\phi_v)\,\mathrm{out}_v.\qquad\text{(A.3)}
```

*Which vertices carry flow.* Because cycles are lossy, $`F_v`$ is the sum over used walks from $`s`$ to $`v`$ of ($`f`$ times fractions times survival), a convergent series. So $`F_v>0`$ exactly if a used path leads from $`s`$ to $`v`$. Likewise $`B_v>0`$ exactly if a used path leads from $`v`$ to $`d`$.

(i) Some neighbour $`v`$ of $`s`$ on the used $`s`$-$`d`$ path has $`B_v>0`$, so $`\beta_v>0`$ and $`\phi_s<1`$. Also $`\phi_s>0`$. *Claim:* every used vertex reached from $`s`$ reaches $`d`$. If $`\phi_u<1`$ and $`(u,v)`$ is used, then $`\beta_v>0`$, so $`v`$ reaches $`d`$; and if $`v`$ is interior, $`B_v>0`$ forces, by $`B_v=m_v(1-\phi_v)\mathrm{out}_v`$, $`\phi_v<1`$. Start at $`s`$ and go along. Mirror image: every used vertex that reaches $`d`$ is reached from $`s`$. A used edge touched by neither kind of vertex has $`\phi_u=\beta_v=0`$, against (A.2). An edge $`(u,v)`$ with $`u`$ reached from $`s`$ has $`v`$ reached from $`s`$, so it lies on a used $`s`$-$`d`$ walk; an edge with $`v`$ reaching $`d`$ likewise. So all used edges lie on used $`s`$-$`d`$ walks, and $`0<\phi_u<1`$, $`0<\beta_v<1`$ on them.

Put $`X_u=\phi_u/(1-\phi_u)`$ and $`Y_v=(1-\beta_v)/\beta_v`$. (A.2) says $`X_u=Y_v`$ on used edges. Multiplying the two equations of (A.3) gives $`\phi_v\beta_v=m_v^2(1-\phi_v)(1-\beta_v)`$, that is $`X_v=m_v^2Y_v`$. So $`X_v=m_v^2X_u`$ along used edges. Around a used cycle the product of $`m^2`$ would be 1, which is excluded; so the used graph is acyclic. Along a used path $`X_u=X_s\mu_u^2`$, so $`\mu_u`$ is well defined, and $`Y_d=X_s\mu(P)^2`$ ($`d`$ has no leakage and no factor), so $`\mu(P)`$ is the same for all used $`s`$-$`d`$ paths.

Let $`y_e=\phi_up_e`$ be the forward flow on $`e`$. Then $`F_v=m_v\sum_{\mathrm{in}}y_e=\sum_{\mathrm{out}}y_e`$, so $`x_e=y_e/(f\mu_u)`$ is conserved at interior vertices and has total 1. The backward flow is $`y_e/X_u`$. At $`s`$ it sums to $`b\mu`$ (all backward ants on used edges reach $`s`$ with survival $`\mu`$ and none is lost in a dead end), so $`f/X_s=b\mu`$, $`X_s=f/(b\mu)`$, and the backward flow on $`e`$ is $`x_ef\mu_u/(X_s\mu_u^2)=x_eb\mu/\mu_u`$. As $`p_e`$ is the sum of the two flows, (A.1) follows. Converse: with (A.1), $`\sum_{\mathrm{out}}p=(x\text{-throughput of }u)\cdot(f\mu_u+b\mu/\mu_u)`$, so the forward flow splits in the ratio of the $`x_e`$, and by induction along the acyclic support $`F_u=f\mu_u\cdot\text{throughput}`$. Backward likewise, using that the survival from $`v`$ to $`d`$ along used paths is $`\mu/\mu_v`$. The flows add up to $`p_e`$.

(ii) No vertex is both reached from $`s`$ and reaching $`d`$. An edge touched by neither kind contradicts (A.2). On $`S`$, $`B=0`$, so $`\beta=0`$ and $`\phi_u=1`$: $`p_e=\phi_up_e`$ is the forward flow, and $`F_u=\mathrm{out}_u`$. This gives the stated equations; conversely they give a steady state. $`T`$ is the mirror image. ∎

## B. Which steady states are stable

**Theorem B1.** Lossy cycles, constant inflows, unique best path $`P^*`$. The steady state on $`P^*`$ is locally exponentially stable, for every $`\delta\in(0,1)`$ and every such graph, with all delays included and against all nonnegative perturbations of $`p,F,B`$.

**Theorem B2.** Let $`\sigma`$ be a steady state as in A1(i) with survival $`\mu`$, and let $`D=u,x_1,\dots,x_j,w`$ be a path ($`j\ge0`$) whose ends $`u,w`$ are used vertices and whose edges and interior vertices are unused. Let $`M(D)=m_{x_1}\cdots m_{x_j}`$. A small amount of pheromone on $`D`$ changes by a factor $`\lambda_D`$ per step in the linear approximation, where $`\lambda_D`$ is the largest root of

```math
\begin{aligned}
(\lambda-1+\varepsilon(1-\phi_u))\,(\lambda-1+\varepsilon(1-\beta_w))&=\varepsilon^2M(D)^2\phi_u\beta_w\,\lambda^{-2j}&&(j\ge1),\\
\lambda&=1+\varepsilon(\phi_u+\beta_w-1)&&(j=0),
\end{aligned}\qquad\text{(B.1)}
```

and $`\lambda_D>1`$ exactly if $`M(D)>\nu_w/\mu_u`$, where $`\nu_w=\mu_w/m_w`$ is the survival from $`s`$ up to but without $`w`$ ($`\nu_d=\mu`$). So the sign is decided by survival alone; the delays $`2j`$ only change the rate.

**Theorem B3.** If $`\mu<\mu^*`$, $`\sigma`$ is unstable. If $`G`$ has an $`s`$-$`d`$ path, every steady state as in A1(ii) is unstable. So with a unique best path exactly one steady state is stable, the one on $`P^*`$.

*What this does not say.* "Unstable" means that some starts arbitrarily close to the state leave it. It does not mean that few starts end there. In [Theorem L](proof-lossy-cycle.md) an open set of starts converges to the unstable steady state on a worse path.

*Proof of B2.* With only $`D`$ opened, each $`x_i`$ has one in-edge and one out-edge, so the unused variables obey, to first order ($`q_0,\dots,q_j`$ the edges of $`D`$, values $`\phi_u,\beta_w`$ of $`\sigma`$, a prime for the next time):

```math
\begin{aligned}
q_0'&=(1-\varepsilon+\varepsilon\phi_u)q_0+\varepsilon B_{x_1},& F_{x_1}'&=m\,\phi_uq_0,& F_{x_{i+1}}'&=m\,F_{x_i},\\
q_j'&=(1-\varepsilon+\varepsilon\beta_w)q_j+\varepsilon F_{x_j},& B_{x_j}'&=m\,\beta_wq_j,& B_{x_{i-1}}'&=m\,B_{x_i},
\end{aligned}
```

and the inner $`q_i`$ are driven by these. For an eigenvalue $`\lambda`$, $`B_{x_1}=M\beta_w\lambda^{-j}q_j`$ and $`F_{x_j}=M\phi_u\lambda^{-j}q_0`$ with $`M=M(D)`$. Eliminating gives (B.1). The matrix is nonnegative, and its cycle $`q_0\to F\to q_j\to B\to q_0`$ is irreducible, so the largest root is real and simple, with positive eigenvectors. For $`\lambda\ge1`$ the left side of (B.1) increases without bound and the right side does not increase, so there is a root $`>1`$ exactly if at $`\lambda=1`$ the left side is smaller: $`(1-\phi_u)(1-\beta_w)<M^2\phi_u\beta_w`$, i.e. $`Y_w<M^2X_u`$. By A1, $`X_u=X_s\mu_u^2`$ and $`Y_w=X_s\nu_w^2`$. For $`j=0`$ ($`M=1`$): $`\lambda>1`$ exactly if $`\phi_u+\beta_w>1`$, exactly if $`X_u>Y_w`$. ∎

*Proof of B3.* Case (i), $`\mu<\mu^*`$. Cut $`P^*`$ at the used vertices it visits. It is a chain of used edges and unused detours $`D_i`$ from $`u_i`$ to $`w_i`$. If $`M(D_i)\le\nu_{w_i}/\mu_{u_i}`$ for all $`i`$, multiply along $`P^*`$: each used edge $`(u,w)`$ has $`1=\nu_w/\mu_u`$, and each used interior vertex contributes $`m_w=\mu_w/\nu_w`$. The product telescopes to $`\mu^*\le\nu_d=\mu`$, a contradiction. So some detour has $`\lambda_D>1`$. Restrict to the invariant set where only the support and $`D`$ carry pheromone. There the unused variables $`z`$ obey $`z(t+1)=M(\text{state})z(t)`$ with $`M`$ continuous and $`M(\sigma)`$ the nonnegative matrix above. Let $`l`$ be its left eigenvector for $`\lambda_D`$, positive on the cycle $`q_0,F,q_j,B`$. In a small neighbourhood of $`\sigma`$, $`l\cdot z`$ grows by a factor $`\ge(1+\lambda_D)/2`$ per step. So any start with $`z>0`$ leaves the neighbourhood.

Case (ii). Take an $`s`$-$`d`$ path, a vertex $`u`$ on it in $`S`$, and $`w`$ the next vertex after $`u`$ in $`T`$, with $`u`$ chosen last in $`S`$ before $`w`$. The piece $`D`$ between them is unused. If $`\mathrm{out}_u,\mathrm{in}_w>0`$ in the support, then $`\phi_u=\beta_w=1`$ and (B.1) reads $`(\lambda-1)^2=\varepsilon^2M^2\lambda^{-2j}`$, or $`\lambda=1+\varepsilon`$ for $`j=0`$: a root $`>1`$. If $`u`$ has $`F_u>0`$ but no used out-edge, then after any perturbation that puts pheromone $`q>0`$ on some out-edges of $`u`$, these edges receive at least (about) $`\varepsilon F_u`$ in one step, a fixed amount. The same holds at $`w`$. ∎

*Proof of B1.* Write $`\mu_u,\nu_w,X_u,Y_w`$ for the steady state on $`P^*`$ ($`u,w`$ on $`P^*`$), so $`X_u=X_s\mu_u^2`$, $`Y_w=X_s\nu_w^2`$, $`\phi_u=X_u/(1+X_u)`$ and $`\beta_w=1/(1+Y_w)`$.

*Detours lose.* Let $`D`$ be a walk $`u,x_1,\dots,x_j,w`$ ($`j\ge0`$) with $`u,w`$ on $`P^*`$, the $`x_i`$ not on $`P^*`$, and $`D`$ not an edge of $`P^*`$. Then

```math
M(D)<\nu_w/\mu_u.\qquad\text{(B.2)}
```

If $`w`$ comes after $`u`$ on $`P^*`$: replacing the piece from $`u`$ to $`w`$ by $`D`$ gives an $`s`$-$`d`$ walk different from $`P^*`$ with survival $`\mu_uM(D)\mu^*/\nu_w`$. It contains an $`s`$-$`d`$ path (delete cycles, which only raises survival). If that path is not $`P^*`$, uniqueness gives (B.2). It is not $`P^*`$, because the walk leaves $`P^*`$ at $`u`$ and is back only at $`w`$, so the path contains either some $`x_i`$ or the chord $`D`$. If $`w=u`$ or $`w`$ comes before $`u`$: the piece of $`P^*`$ from $`w`$ to $`u`$ followed by $`D`$ is a closed walk with survival $`(\mu_u/\nu_w)M(D)`$, which is $`<1`$ because cycles are lossy.

*Weights.* Look for $`w_e>0`$ (edges $`e`$ not on $`P^*`$) and $`a_x,b_x>0`$ (vertices $`x`$ not on $`P^*`$) so that $`V=\sum w_ep_e+\sum(a_xF_x+b_xB_x)`$ contracts. For $`\zeta>0`$ and $`\theta>1`$ put

```math
\begin{aligned}
\varepsilon w_e&=X_u/\mu_u&&\text{for } e=(u,y),\ u \text{ on } P^*,\ y \text{ not (entry)},\\
\varepsilon w_e&=1/\nu_w&&\text{for } e=(x,w),\ w \text{ on } P^*,\ x \text{ not (exit)},\\
\varepsilon w_e&=\zeta&&\text{for both ends off } P^*,\\
w_e&=1&&\text{for chords (both ends on } P^*,\ e \text{ not on } P^*),\\
a_x&=\theta\max\Bigl(\zeta,\ \max_{e=(x,y)}\bigl[\varepsilon w_e+m_ya_y\bigr]\Bigr)&&\text{(last term only if } y \text{ is off } P^*),\\
b_y&=\theta\max\Bigl(\zeta,\ \max_{e=(x,y)}\bigl[\varepsilon w_e+m_xb_x\bigr]\Bigr)&&\text{(last term only if } x \text{ is off } P^*).
\end{aligned}
```

As cycles are lossy, for $`\theta`$ close to 1 these equations have a finite solution (iterate from 0; the terms along a walk of length $`n`$ shrink geometrically). As $`\theta\to1`$ and $`\zeta\to0`$, $`a_x`$ tends to the maximum over walks from $`x`$, off $`P^*`$, to an exit into some $`w`$, of (survival of the vertices after $`x`$ and before $`w`$)$`/\nu_w`$, or to 0 if there is none; $`b_y`$ tends to the mirror maximum of $`(\dots)X_u/\mu_u`$. With (B.2), in the limit

```math
\begin{aligned}
m_ya_y&=\max_DM(D)/\nu_w<1/\mu_u&&\text{for each entry }(u,y),\\
m_xb_x&=\max_DM(D)X_u/\mu_u<X_s\nu_w=Y_w/\nu_w&&\text{for each exit }(x,w)
\end{aligned}
```

(use $`X_u=X_s\mu_u^2`$). The maxima are over finitely many cycle-free walks. So both hold strictly for some fixed $`\theta>1`$, $`\zeta>0`$.

*Contraction.* Take one step and collect terms in $`V(t+1)`$. Let $`y_e,z_e`$ be the forward and backward flow on $`e`$.

- Forward flow on $`e=(x,y)`$, $`x`$ off $`P^*`$: the coefficient is $`\varepsilon w_e+m_ya_y\le a_x/\theta`$. These flows sum to $`F_x`$ (or less at dead ends). So their total is $`\le\sum a_xF_x/\theta`$. Mirror image for backward flow with $`y`$ off $`P^*`$.
- Entry $`e=(u,y)`$: $`y_e=\phi_up_e`$ with the *current* $`\phi_u`$. The coefficient of $`p_e`$ is $`(1-\varepsilon)w_e+\phi_u(\varepsilon w_e+m_ya_y)`$. At $`\phi_u=\phi^*_u`$ this is $`<w_e`$ exactly if $`\phi^*_um_ya_y<(1-\phi^*_u)\varepsilon w_e=(1-\phi^*_u)X_u/\mu_u=\phi^*_u/\mu_u`$, which is true. (Its backward flow was counted under $`b_y`$.)
- Exit $`e=(x,w)`$: $`(1-\varepsilon)w_e+\beta_w(\varepsilon w_e+m_xb_x)<w_e`$ exactly if $`\beta^*_wm_xb_x<(1-\beta^*_w)/\nu_w=\beta^*_wY_w/\nu_w`$, which is true.
- Both ends off $`P^*`$: $`(1-\varepsilon)w_e`$. Chord $`(u,w)`$: the factor $`1+\varepsilon(\phi_u+\beta_w-1)`$ is $`<1`$ because $`X_u<Y_w`$ by (B.2) with $`M=1`$.

So there are a neighbourhood $`N`$ of the steady state and $`\theta'>1`$ with $`V(t+1)\le V(t)/\theta'`$ while the state is in $`N`$. The nonlinear splitting at vertices off $`P^*`$ does no harm, since only the sums $`F_x,B_x`$ and the maxima over edges were used.

*On the path.* Let $`z`$ be the deviations of $`p_j,F_{v_j},B_{v_j}`$ on $`P^*`$ from their steady values. If $`V=0`$ the dynamics on $`P^*`$ is linear: $`F_{v_{j+1}}'=mF_{v_j}`$, $`B`$ likewise, $`p_j'=(1-\varepsilon)p_j+\varepsilon(F_{v_{j-1}}+B_{v_j})`$. Its matrix $`L`$ is block triangular with eigenvalues 0 and $`1-\varepsilon`$. In $`N`$ the pheromone and flows off $`P^*`$ change this by at most $`CV`$. So $`z(t+1)=Lz(t)+r(t)`$ with $`|r|\le CV(t)`$. With $`V(t)\le\theta'^{-t}V(0)`$, $`|z(t)|\le C'\rho^t(|z(0)|+V(0))`$ for some $`\rho<1`$, as long as the state is in $`N`$. For a small enough start it never leaves $`N`$. ∎

*Remark (ties).* If several paths tie for best, their mixtures form a continuum of steady states, so no single one is asymptotically stable. (20,000 random tie states showed no eigenvalue outside the unit disc; evidence, not proof. For graphs without directed cycles in which all paths tie, [Theorem R](proof-no-cycles.md#r-tied-paths) proves that the states with every edge in use attract nearby starts.)

---

## V. The vertex lemma (used in C and D)

Fix $`P^*=v_0\dots v_k`$ with $`k\ge2`$ and its steady state. Write $`\phi^*_j`$ ($`0\le j\le k-1`$) and $`\beta^*_j`$ ($`1\le j\le k`$) for the steady values at $`v_j`$, and $`m_j`$ for $`m`$ at $`v_j`$. Then $`\phi^*_{j-1}+\beta^*_j=1`$, $`X_j=\phi^*_j/(1-\phi^*_j)=m_j^2X_{j-1}`$ and $`X_0=f/(b\mu^*)`$. In particular $`\phi^*_j\le\phi^*_{j-1}`$ and $`\beta^*_j\le\beta^*_{j+1}`$, strictly exactly if $`m_j<1`$.

For an interior vertex $`v_j`$ and *any* pheromone values around it let $`\rho=\mathrm{in}/\mathrm{out}`$, $`y=\log\rho`$, let $`\Phi`$ be the pheromone-weighted mean of $`\phi`$ over its in-edges and $`\Psi`$ the same for $`\beta`$ over its out-edges, and

```math
\hat\phi=m\rho\,\Phi,\qquad\hat\beta=(m/\rho)\,\Psi.
```

At the steady state $`\Phi=\phi^*_{j-1}`$, $`\Psi=\beta^*_{j+1}`$, and $`\rho=\rho^*_j`$ with $`\phi^*_j=m\rho^*\phi^*_{j-1}`$, $`\beta^*_j=(m/\rho^*)\beta^*_{j+1}`$. Put

```math
\begin{aligned}
z_1&=m\rho^*=\phi^*_j/\phi^*_{j-1},\qquad z_2=m/\rho^*=\beta^*_j/\beta^*_{j+1}\qquad(\text{both in }(0,1],\text{ both }=1\text{ exactly if } m=1),\\
u(\rho)&=-\frac1{\phi^*_j}+\frac{P}{1-m\rho}\quad(m\rho<1),\qquad P=\frac1{\phi^*_j}-\frac1{\phi^*_{j-1}}=\frac{1-z_1}{\phi^*_j},\\
\ell(\rho)&=\frac1{\beta^*_j}-\frac{Q}{1-m/\rho}\quad(\rho>m),\qquad Q=\frac1{\beta^*_j}-\frac1{\beta^*_{j+1}}=\frac{1-z_2}{\beta^*_j}.
\end{aligned}
```

**Lemma V1.** Let $`m_j<1`$, and $`g(\rho)=\ell(\rho)`$ for $`\rho\ge\rho^*`$, $`g(\rho)=u(\rho)`$ for $`\rho\le\rho^*`$. Then $`g`$ is continuous, $`g(\rho^*)=0`$, $`g`$ has the sign of $`\rho-\rho^*`$, $`|g|\le\max(1/\phi^*_j,1/\beta^*_j)`$, and for all $`\Phi,\Psi,\rho>0`$

```math
\mathcal T:=\frac{\hat\phi}{\phi^*_j}+\frac{\hat\beta}{\beta^*_j}-\frac{\Phi}{\phi^*_{j-1}}-\frac{\Psi}{\beta^*_{j+1}}-g(\rho)\,(\Phi+\hat\beta-\hat\phi-\Psi)\ \ge\ 0.\qquad\text{(V.1)}
```

More exactly, with $`x=\log(\rho/\rho^*)`$: if $`x\ge0`$ then $`\mathcal T=\Phi\,\tau`$, where $`\tau\ge z_1x^2/2`$ if $`m\rho<1`$ and $`\tau\ge P`$ if $`m\rho\ge1`$. If $`x\le0`$ then $`\mathcal T=\Psi\,\tau'`$, where $`\tau'\ge z_2x^2/2`$ if $`m/\rho<1`$ and $`\tau'\ge Q`$ if $`m/\rho\ge1`$. As a function of $`y`$, $`g`$ is Lipschitz with constant $`\max\bigl(z_2/(\beta^*_j(1-z_2)),\ z_1/(\phi^*_j(1-z_1))\bigr)`$.

*Proof.* $`\mathcal T=\Phi\tau_1+\Psi\tau_2`$ with $`\tau_1=m\rho/\phi^*_j-1/\phi^*_{j-1}-g(1-m\rho)`$ and $`\tau_2=m/(\rho\beta^*_j)-1/\beta^*_{j+1}+g(1-m/\rho)`$.

Since $`m\rho/\phi^*_j-1/\phi^*_{j-1}=P-(1-m\rho)/\phi^*_j=(1-m\rho)u`$ for $`m\rho<1`$, we get $`\tau_1=(1-m\rho)(u-g)`$ there. Likewise $`\tau_2=(1-m/\rho)(g-\ell)`$ for $`\rho>m`$. At $`\rho^*`$: $`P/(1-z_1)=1/\phi^*_j`$ and $`Q/(1-z_2)=1/\beta^*_j`$, so $`u(\rho^*)=\ell(\rho^*)=0`$. Both $`u`$ and $`\ell`$ increase in $`\rho`$.

Let $`h(y)=P/(1-me^y)+Q/(1-me^{-y})`$ on $`m<\rho<1/m`$; so $`u-\ell=h-h(y^*)`$. $`h`$ is convex, and

```math
h'(y^*)=\frac{Pz_1}{(1-z_1)^2}-\frac{Qz_2}{(1-z_2)^2}=\frac{z_1}{\phi^*_j(1-z_1)}-\frac{z_2}{\beta^*_j(1-z_2)}=\frac1{\phi^*_{j-1}-\phi^*_j}-\frac1{\beta^*_{j+1}-\beta^*_j}=0,
```

because $`\phi^*_{j-1}+\beta^*_j=1=\phi^*_j+\beta^*_{j+1}`$. So $`u\ge\ell`$.

Let $`x\ge0`$. Then $`g=\ell`$ and $`\tau_2=0`$ ($`\rho\ge\rho^*>m`$, as $`z_2<1`$). If $`z:=m\rho=z_1e^x<1`$, then $`\tau_1=(1-z)(h(y)-h(y^*)-h'(y^*)x)`$. Drop the $`Q`$ part (it is $`\ge0`$ by convexity):

```math
\tau_1\ \ge\ P\Bigl[1-\frac{1-z}{1-z_1}-\frac{(1-z)z_1x}{(1-z_1)^2}\Bigr]=\frac{P}{(1-z_1)^2}\bigl[(1-z_1)(z-z_1)-(1-z)z_1x\bigr].
```

As $`z-z_1\ge z_1(x+x^2/2)`$, the bracket is $`\ge z_1[(z-z_1)x+(1-z_1)x^2/2]\ge z_1(1-z_1)x^2/2`$, so $`\tau_1\ge Pz_1x^2/(2(1-z_1))=z_1x^2/(2\phi^*_j)\ge z_1x^2/2`$. If $`z\ge1`$: $`g=\ell\ge0`$, so $`\tau_1\ge z/\phi^*_j-1/\phi^*_{j-1}\ge P`$. The case $`x\le0`$ is the mirror image ($`\rho\to1/\rho`$, $`\phi\leftrightarrow\beta`$).

Bounds on $`g`$: for $`x\ge0`$, $`0\le\ell<1/\beta^*_j`$, and $`d\ell/dy=Qv/(1-v)^2`$ with $`v=m/\rho\le z_2`$, so $`d\ell/dy\le Qz_2/(1-z_2)^2=z_2/(\beta^*_j(1-z_2))`$. Mirror image for $`x\le0`$. ∎

**Lemma V2.** Let $`m_j=1`$, so $`\rho^*=1`$, $`\phi^*_{j-1}=\phi^*_j=:\phi^*`$, $`\beta^*_{j+1}=\beta^*_j=:\beta^*`$ and $`\phi^*+\beta^*=1`$.

(a) With $`g=1/\beta^*`$ for $`\rho>1`$ and $`g=-1/\phi^*`$ for $`\rho<1`$ (any value at 1), $`\mathcal T\ge0`$ for all $`\Phi,\Psi`$.

(b) Let $`g=\Lambda y`$ cut off to the interval $`[-1/\phi^*,1/\beta^*]`$, $`\Lambda>0`$. If $`g`$ is cut off at $`y`$, or $`y=0`$, then $`\mathcal T\ge0`$; for $`y>0`$ then $`\mathcal T\ge y\Phi/(\phi^*\beta^*)`$, for $`y<0`$ then $`\mathcal T\ge|y|\Psi/(\phi^*\beta^*)`$. Otherwise, with $`s=1-e^{-|y|}`$,

```math
\mathcal T\ge s\Bigl(-\Bigl|\frac{\Phi}{\phi^*}-\frac{\Psi}{\beta^*}\Bigr|+\Lambda|y|(\Phi+\Psi)\Bigr)\quad\text{and}\quad\mathcal T\ge-s\max\Bigl(\frac{\Phi}{\phi^*},\frac{\Psi}{\beta^*}\Bigr).\qquad\text{(V.2)}
```

*Proof.* Let $`y>0`$, $`s=1-1/\rho`$. Then

```math
\mathcal T=(\rho-1)\frac{\Phi}{\phi^*}-s\frac{\Psi}{\beta^*}+g\,[(\rho-1)\Phi+s\Psi]=s\Bigl[\rho\frac{\Phi}{\phi^*}-\frac{\Psi}{\beta^*}+g(\rho\Phi+\Psi)\Bigr].
```

For $`g=1/\beta^*`$: $`\mathcal T=s\rho\Phi(1/\phi^*+1/\beta^*)=(e^y-1)\Phi/(\phi^*\beta^*)\ge0`$. For $`0\le g=\Lambda y`$: use $`\rho\ge1`$. Mirror image for $`y<0`$. ∎

## C. Continuous time, all graphs. NOT the authors' model

This section is about a model of our own. It is a limit of the authors' model for slow evaporation. It says nothing about the conjecture. It is kept because the functional (C.1) and the computation (C.2), (C.3) are used in section D.

**Model C (ours).** Pheromone moves in continuous time and ants cross the graph at once:

```math
\frac{dp_e}{dt}=p_e(\phi_u+\beta_v-1),\qquad F_v=m_v\sum_{\mathrm{in}}\phi_up_e,\qquad B_u=m_u\sum_{\mathrm{out}}\beta_vp_e,\qquad F_s=f,\ B_d=b.
```

With lossy cycles these linear equations for $`F,B`$ have exactly one solution, smooth in $`p>0`$.

**Theorem C1 (model C only).** Lossy cycles, constant $`f,b>0`$, unique best path $`P^*`$, positive starting pheromone on $`P^*`$. Then for every start all shares on $`P^*`$ tend to 1. (Cycles, dead ends and zero-loss vertices on $`P^*`$ are allowed.)

*Proof.* For $`k=1`$ use $`U=(o^{*2}/(fb))\log p_1-\mathrm{out}_s/b-\mathrm{in}_d/f`$ with $`o^*=f+b`$ as in E; the computation is the same with derivatives. Let $`k\ge2`$ and $`G_j(y)=\int_{y^*_j}^{y}g_j`$ ($`g_j`$ from V1, or from V2(a) if $`m_j=1`$), so $`G_j\ge0`$. With $`p_j`$ the pheromone of $`v_{j-1}v_j`$ and $`\phi_j`$, $`\beta_j`$, $`\mathrm{in}_j`$, $`\mathrm{out}_j`$ the values at $`v_j`$, let

```math
V=\frac{\log p_1}{\beta^*_1}+\frac{\log p_k}{\phi^*_{k-1}}+\sum_{j=1}^{k-1}\Bigl[\frac{\log(p_j/\mathrm{in}_j)}{\phi^*_{j-1}}+\frac{\log(p_{j+1}/\mathrm{out}_j)}{\beta^*_{j+1}}-G_j(\log\rho_j)\Bigr].\qquad\text{(C.1)}
```

We have $`(\log p_j)'=\phi_{j-1}+\beta_j-1`$, $`(\log\mathrm{in}_j)'=\Phi_j+\beta_j-1`$, $`(\log\mathrm{out}_j)'=\phi_j+\Psi_j-1`$, and here $`\phi_j=\hat\phi_j`$, $`\beta_j=\hat\beta_j`$. $`G_j`$ is locally Lipschitz, so the chain rule holds for almost all $`t`$ (at times with $`\rho_j=1`$, $`m_j=1`$, $`y'=0`$ for almost all of them, and $`\mathcal T=0`$). Hence

```math
\begin{aligned}
V'={}&\frac{\phi_0+\beta_1-1}{\beta^*_1}+\frac{\phi_{k-1}+\beta_k-1}{\phi^*_{k-1}}\\
&+\sum_j\Bigl[\frac{\phi_{j-1}-\Phi_j}{\phi^*_{j-1}}+\frac{\beta_{j+1}-\Psi_j}{\beta^*_{j+1}}-g_j\,(\Phi_j+\beta_j-\phi_j-\Psi_j)\Bigr].
\end{aligned}
```

By the definition of $`\mathcal T_j`$ the terms with $`\Phi_j,\Psi_j,g_j`$ add up to $`-\phi_j/\phi^*_j-\beta_j/\beta^*_j+\mathcal T_j`$. The sums telescope, and with $`1/\phi^*_0+1/\beta^*_1=1/(\phi^*_0\beta^*_1)`$ and $`1/\beta^*_k+1/\phi^*_{k-1}=1/(\beta^*_k\phi^*_{k-1})`$:

```math
V'=\frac{\phi_0/\phi^*_0-1}{\beta^*_1}+\frac{\beta_k/\beta^*_k-1}{\phi^*_{k-1}}+\sum_j\mathcal T_j.\qquad\text{(C.2)}
```

Now $`\phi_0/\phi^*_0=o^*/\mathrm{out}_0\ge2-\mathrm{out}_0/o^*`$ with $`o^*=f+b\mu^*`$, $`1/\beta^*_1=o^*/(b\mu^*)`$, and $`\mathrm{out}_0'=f+\mathrm{arr}_s-\mathrm{out}_0`$. So the first term is $`\ge(o^*-\mathrm{out}_0)/(b\mu^*)=[\mathrm{out}_0'+b\mu^*-\mathrm{arr}_s]/(b\mu^*)`$. The same at $`d`$. With $`\mathcal T_j\ge0`$,

```math
\Bigl(V-\frac{\mathrm{out}_0}{b\mu^*}-\frac{\mathrm{in}_k}{f\mu^*}\Bigr)'\ \ge\ \frac{b\mu^*-\mathrm{arr}_s}{b\mu^*}+\frac{f\mu^*-\mathrm{arr}_d}{f\mu^*}\ \ge\ 0.\qquad\text{(C.3)}
```

The function on the left is bounded above: $`p_1\le\mathrm{out}_0`$, $`p_k\le\mathrm{in}_k`$, the other logarithms are $`\le0`$, and $`-G_j\le0`$. It is finite at time 0. Every $`s`$-$`d`$ walk other than $`P^*`$ has survival at most $`\mu_2:=\max(\text{best other path},\ \mu^*\cdot\text{largest survival of a cycle})<\mu^*`$ (it contains another path, or it is $`P^*`$ with cycles added). So $`b\mu^*-\mathrm{arr}_s\ge b(\mu^*-\mu_2)(1-\pi_b)`$, where $`\pi_b`$ is the product of the backward shares on $`P^*`$. Therefore the integrals of $`1-\pi_b`$ and of $`1-\pi_f`$ are finite. The logarithmic derivatives of $`p_e,\mathrm{in},\mathrm{out}`$ are bounded below by $`-1`$ and above by $`\phi+\beta`$, and $`\phi,\beta`$ stay bounded by (C.4). So the shares are Lipschitz in time and tend to 1.

(C.4) $`(\log\rho_v)'=(1-m\rho)\Phi-(1-m/\rho)\Psi`$, so $`m\rho_v`$ and $`m/\rho_v`$ stay below $`\max(1,\text{start value})`$. Then $`\phi_v=m\rho\Phi`$ is bounded by the walk estimate of step D1 below, in its simpler form without delays. ∎

---

## D. The authors' discrete rule on all graphs with lossy cycles, for slow evaporation

**Theorem D.** Let $`G`$ be a directed graph in which every directed cycle has survival $`<1`$ (every acyclic graph qualifies), $`f,b>0`$ constant, and $`P^*`$ the unique best path. There is $`\varepsilon_0>0`$, depending only on $`G`$, the $`m_v`$, $`f`$ and $`b`$, such that for every $`\delta\in[1-\varepsilon_0,1)`$ and *every* start $`(p(0),F(0),B(0))`$ with positive pheromone on all edges of $`P^*`$, all shares on $`P^*`$ tend to 1, and $`p,F,B`$ converge to the steady state on $`P^*`$.

Zero-loss vertices are allowed on $`P^*`$. For starts with zero pheromone on some edges, apply the theorem to the subgraph of edges with positive start and take the minimum of $`\varepsilon_0`$ over the finitely many subgraphs that contain $`P^*`$. With this minimum $`\varepsilon_0`$ does not depend on the start. It is explicit in the constants below, but tiny.

If $`k=1`$ this is E1. Let $`k\ge2`$. Constants called $`C_0`$ may depend on the start and on $`\varepsilon`$, never on $`T`$; they are used only as additive constants. All others are given.

**Constants.**

- $`n`$ is the number of vertices; $`\lambda_c`$ the largest survival of a directed cycle (0 if none); $`L=\lambda_c^{1/n}`$; $`\Pi`$ the largest number of simple paths between two vertices.
- $`\Gamma=2/(1-L)`$; $`K=3\Pi\Gamma^n`$; $`N_1=n+1/(1-L)`$; $`m_0`$ the minimum of $`m_j`$ on the interior of $`P^*`$; $`w`$ the minimum of all $`\phi^*_j,\beta^*_j`$.
- $`\mu_2`$ as in C; $`c_D=(1-\mu_2/\mu^*)/k`$; $`Y_0=\log(2/m_0^2)+1`$; $`\omega_0=\min(f,b)/(2(f+b)N_1)`$; $`\omega_1=\omega_0(m_0^2/6)^k`$.

First conditions on $`\varepsilon`$:

```math
(1-\varepsilon)^{-1}L\le(1+L)/2,\qquad(1-\varepsilon)^{-2n}\le2,\qquad\varepsilon\le1/(16K).\qquad\text{(D.0)}
```

### Step D1. Bounds that hold from some time on

*(a) $`\phi_v`$ and $`\beta_v`$.* For $`v\ne s`$ with out-edges, $`F_v(t+1)=m_v\sum_u\phi_u(t)p_{uv}(t)`$ gives

```math
\phi_v(t+1)=\sum_uK_t(v,u)\,\phi_u(t),\qquad K_t(v,u)=\frac{m_v\,p_{uv}(t)}{\mathrm{out}_v(t+1)}.\qquad\text{(D.1)}
```

*Row sums.* Solve (0.1) for $`\mathrm{in}_v(t)`$ and $`\mathrm{out}_v(t+1)`$:

```math
\begin{aligned}
\mathrm{in}_v(t)&=(1-\varepsilon)^t\mathrm{in}_v(0)+\varepsilon\sum_{i=1}^{t}(1-\varepsilon)^{i-1}\Bigl[\frac{F_v(t+1-i)}{m_v}+B_v(t-i)\Bigr],\\
\mathrm{out}_v(t+1)&=(1-\varepsilon)^{t+1}\mathrm{out}_v(0)+\varepsilon\sum_{i=1}^{t+1}(1-\varepsilon)^{i-1}\Bigl[F_v(t+1-i)+\frac{B_v(t+2-i)}{m_v}\Bigr].
\end{aligned}
```

Compare term by term: the $`F`$ terms of $`m_v\mathrm{in}_v(t)`$ are bounded by those of $`\mathrm{out}_v(t+1)`$, and the $`B`$ terms by $`(1-\varepsilon)^{-2}`$ times those of $`\mathrm{out}_v(t+1)`$, except the one with $`B_v(0)`$. So

```math
\begin{aligned}
m_v\,\mathrm{in}_v(t)&\le(1-\varepsilon)^{-2}\,\mathrm{out}_v(t+1)+h_v(1-\varepsilon)^t,\qquad h_v=\mathrm{in}_v(0)+\frac{\varepsilon B_v(0)}{1-\varepsilon},\\
r_v(t):=\sum_uK_t(v,u)&\le(1-\varepsilon)^{-2}+h_v(1-\varepsilon)^{-1}\sigma_v(t+1),\qquad\sigma_v(t)=\frac{(1-\varepsilon)^t}{\mathrm{out}_v(t)}.
\end{aligned}\qquad\text{(D.2)}
```

$`\sigma_v`$ is nonincreasing by (0.2). So $`r_v`$ is bounded for all time.

*Closed walks.* Let $`c`$ be a closed walk at $`w`$ of length $`q`$, traversed from time $`t-q`$ to $`t`$. The product of the $`K`$'s along it telescopes: each factor is $`m\,p/\mathrm{out}`$ at the tail at time $`\tau`$, times $`\mathrm{out}_{\text{tail}}(\tau)/\mathrm{out}_{\text{head}}(\tau+1)`$. So the product equals (probability that an ant at $`w`$ at time $`t-q`$ follows $`c`$ and survives)$`\,\cdot\,\mathrm{out}_w(t-q)/\mathrm{out}_w(t)`$, and the last factor is $`\le(1-\varepsilon)^{-q}`$. A closed walk of length $`q`$ splits into at least $`q/n`$ simple cycles, so its survival is $`\le L^q`$. Summed over all closed walks of length $`q`$ the products are $`\le(L/(1-\varepsilon))^q\le((1+L)/2)^q`$. Summed over $`q`$: $`\le2/(1-L)=\Gamma`$.

*Walk sum.* Expand (D.1) backwards from $`(v,t)`$. Every walk ending at $`v`$ splits in one way as a simple path with a closed walk attached at each of its vertices: take the first visit to $`v`$; what follows is a closed walk at $`v`$; the walk up to the vertex $`w`$ before that first visit avoids $`v`$; repeat with $`w`$. Fix the simple path and sum over the attached closed walks starting from the end; each sum is $`\le\Gamma`$, and each step of the simple path contributes a factor $`\le R`$ if all $`r_v\le R`$ at the times used. So the total weight of all walks from a given vertex to $`v`$ is $`\le\Pi R^n\Gamma^n`$, and the weight of walks of length $`\ge q`$ tends to 0 geometrically in $`q`$.

With $`R=\sup r_v`$ this shows that $`\phi`$ is bounded for all time ($`\phi_s=f/\mathrm{out}_s`$ is bounded, as $`\mathrm{out}_s(t)\ge\varepsilon f`$ for $`t\ge1`$). Next, let $`U`$ be the set of $`v`$ with $`\sigma_v\to0`$. If $`v`$ is not in $`U`$, then $`\sum_t(\phi_v+\Psi_v)<\infty`$ by (0.2), so $`\phi_v\to0`$. For $`v`$ in $`U`$, $`\limsup r_v\le(1-\varepsilon)^{-2}`$. And $`\limsup\phi_s\le1`$ since $`\mathrm{out}_s(t)\ge(1-(1-\varepsilon)^t)f`$. Start the expansion at a late time $`t_1`$ and stop each walk at $`s`$, at a vertex outside $`U`$, or at $`t_1`$. As $`t\to\infty`$ the walks that reach back to $`t_1`$ lose all weight. Then letting $`t_1\to\infty`$:

```math
\limsup\phi_v\le\Pi\Gamma^n(1-\varepsilon)^{-2n}\le2\Pi\Gamma^n<K.\qquad\text{Mirror image: }\limsup\beta_v<K.\qquad\text{(D.3)}
```

*(b) Vertices of $`P^*`$: $`\sigma\to0`$ for out and in.* Suppose $`\sum_t\phi_j<\infty`$ for some $`1\le j\le k-1`$. We have $`\phi_j(t+1)=m\rho_j\Phi_j(t)\cdot\mathrm{out}_j(t)/\mathrm{out}_j(t+1)`$, and $`\rho_j`$ is bounded below by the mirror image of (D.2) and the boundedness of $`\phi,\beta`$. So $`\sum\Phi_j<\infty`$. As $`p_j\le\mathrm{in}_j`$, by (0.2)

```math
\begin{aligned}
0\ge\log\frac{p_j(T)}{\mathrm{in}_j(T)}&=C_0+\sum_{t<T}\bigl[\log(1-\varepsilon+\varepsilon(\phi_{j-1}+\beta_j))-\log(1-\varepsilon+\varepsilon(\Phi_j+\beta_j))\bigr]\\
&\ge C_0+\sum_{t<T}\Bigl[c\,\phi_{j-1}-\frac{\varepsilon}{1-\varepsilon}\Phi_j\Bigr]
\end{aligned}
```

with $`c>0`$ ($`\phi,\beta`$ bounded). So $`\sum\phi_{j-1}<\infty`$. Going down, $`\sum\phi_0<\infty`$, which is false because $`\mathrm{out}_s`$ is bounded and $`\phi_0=f/\mathrm{out}_s`$. So $`\sum\phi_j=\infty`$ for all $`j`$, hence $`\sum(\phi_j+\Psi_j)=\infty`$ and $`(1-\varepsilon)^t/\mathrm{out}_j\to0`$. If $`(1-\varepsilon)^t/\mathrm{in}_j`$ did not tend to 0, then $`\sum\Phi_j<\infty`$, and as before $`\sum\phi_{j-1}<\infty`$, false. Therefore (D.2) and its mirror image give, for $`t`$ large, with $`\mathrm{out}_j(t+1)/\mathrm{out}_j(t)\le1+2K\varepsilon`$:

```math
m_j\rho_j\le2,\quad m_j/\rho_j\le2\quad(1\le j\le k-1);\qquad\text{so } |y_j-y^*_j|\le\log(2/m_j^2)\le Y_0.\qquad\text{(D.4)}
```

*(c) $`\phi_0`$ from below.* An ant is still in the network after $`q`$ steps with probability $`\le\min(1,L^{q-n})`$ (a walk of length $`q`$ contains simple cycles of total length $`\ge q-n`$). So $`\mathrm{arr}_s(t)\le bN_1+o(1)`$, $`\limsup\mathrm{out}_0\le f+bN_1`$, and from some time on $`\phi_0\ge\omega_0`$. Same for $`\beta_k`$.

Fix $`t_0`$ (depending on the start) such that for $`t\ge t_0`$: $`\phi_v,\beta_v\le K`$ at all vertices, (D.4) holds, and $`\phi_0,\beta_k\ge\omega_0`$. From now on $`t\ge t_0+k`$.

### Step D2. The functional

Shares: $`a_j=p_{j+1}/\mathrm{out}_j`$ ($`0\le j\le k-1`$), $`c_j=p_j/\mathrm{in}_j`$ ($`1\le j\le k`$). Put

```math
\begin{aligned}
D(t)&=\sum(1-a_j)+\sum(1-c_j)\le2k,\qquad\Delta(t)=\sum_{j<k}|\phi_j-\phi^*_j|+\sum_{j\ge1}|\beta_j-\beta^*_j|,\\
R&=\Delta+KD,\qquad Y_j=|y_j-y^*_j|,\qquad Y^2=\sum Y_j^2.
\end{aligned}
```

The numbers $`A_j=\phi_{j-1}+\beta_j-1`$, $`I_j=\Phi_j+\beta_j-1`$, $`O_j=\phi_j+\Psi_j-1`$ are the growth rates of $`p_j,\mathrm{in}_j,\mathrm{out}_j`$: $`\log p_j(t+1)-\log p_j(t)=\log(1+\varepsilon A_j)`$ and so on. Since $`|\Phi_j-\phi_{j-1}|\le K(1-c_j)`$ and $`|\Psi_j-\beta_{j+1}|\le K(1-a_j)`$, all are $`\le R`$ in size, and $`\le2K`$. As $`\varepsilon\cdot2K\le1/8`$,

```math
|\log(1+\varepsilon A)-\varepsilon A|\le\varepsilon^2R^2,\qquad|\log(1+\varepsilon A)|\le\tfrac43\varepsilon R.\qquad\text{(D.5)}
```

Let $`g_j`$ be as in V1 if $`m_j<1`$ and as in V2(b) with a common $`\Lambda\ge1`$ if $`m_j=1`$, and $`G_j`$ its integral from $`y^*_j`$; $`G_j\ge0`$ and $`|g_j|\le1/w`$. Let $`\Lambda_1`$ be the largest Lipschitz constant of the $`g_j`$ (from V1; $`\Lambda`$ for lossless vertices); so $`|g_j|\le\Lambda_1Y_j`$. With $`V`$ from (C.1) put

```math
\begin{aligned}
W={}&V-\frac{\mathrm{out}_0}{b\mu^*}-\frac{\mathrm{in}_k}{f\mu^*}\\
&+\varepsilon\sum_{j=1}^{k-1}\Bigl[\frac{\phi_j}{\phi^*_j}+\log\mathrm{out}_j+g_j(\phi_j-\phi^*_j)+\frac{\beta_j}{\beta^*_j}+\log\mathrm{in}_j-g_j(\beta_j-\beta^*_j)\Bigr].
\end{aligned}\qquad\text{(D.6)}
```

**Claim.** For $`t\ge t_0+k`$ (a prime means the value at $`t+1`$), with $`C_E=12k(1/w+K\Lambda_1+1)`$,

```math
\begin{aligned}
W'-W&\ge\varepsilon S-\varepsilon^2C_E(R^2+R'^2+Y^2),\\
S&=\frac{(\phi_0-\phi^*_0)^2}{\beta^*_1\phi_0\phi^*_0}+\frac{(\beta_k-\beta^*_k)^2}{\phi^*_{k-1}\beta_k\beta^*_k}+\frac{b\mu^*-\mathrm{arr}_s}{b\mu^*}+\frac{f\mu^*-\mathrm{arr}_d}{f\mu^*}+\sum_j\mathcal T_j,
\end{aligned}\qquad\text{(D.7)}
```

$`\mathcal T_j`$ from (V.1) with the values $`\Phi_j,\Psi_j,\rho_j`$ at time $`t`$.

*Proof.* The logarithms in $`V`$: at most $`4k`$ terms with coefficients $`\le1/w`$, so by (D.5) their change is $`\varepsilon`$ times the linear expression, up to $`4k\varepsilon^2R^2/w`$. For $`G_j`$: $`G_j(y')-G_j(y)\le g_j(y)(y'-y)+\Lambda_1(y'-y)^2/2`$, $`y'-y=\varepsilon(I_j-O_j)+(\text{error}\le2\varepsilon^2R^2)`$ and $`|y'-y|\le\frac83\varepsilon R`$. So $`G_j'-G_j\le\varepsilon g_j(I_j-O_j)+\varepsilon^2R^2(2/w+4\Lambda_1)`$.

In the linear part $`I_j-O_j=\Phi_j+\beta_j-\phi_j-\Psi_j`$ contains the true $`\phi_j,\beta_j`$, while $`\mathcal T_j`$ contains $`\hat\phi_j,\hat\beta_j`$. So by the computation that led to (C.2) the linear part is $`\varepsilon`$ times

```math
\frac{\phi_0/\phi^*_0-1}{\beta^*_1}+\frac{\beta_k/\beta^*_k-1}{\phi^*_{k-1}}+\sum_j\mathcal T_j-\sum_j\Bigl[\Bigl(\frac1{\phi^*_j}+g_j\Bigr)(\hat\phi_j-\phi_j)+\Bigl(\frac1{\beta^*_j}-g_j\Bigr)(\hat\beta_j-\beta_j)\Bigr].
```

*The time shift.* By (D.1) $`\phi_j'=m_j\mathrm{in}_j\Phi_j/\mathrm{out}_j'=\hat\phi_j/(1+\varepsilon O_j)`$. So $`\hat\phi_j-\phi_j=(\phi_j'-\phi_j)+\varepsilon\phi_j'O_j`$. Hence:

- $`(1/\phi^*_j)(\hat\phi_j-\phi_j)=[\phi_j'-\phi_j]/\phi^*_j+\varepsilon O_j+\varepsilon(\phi_j'-\phi^*_j)O_j/\phi^*_j`$, and $`\varepsilon O_j\le\log\mathrm{out}_j'-\log\mathrm{out}_j+\varepsilon^2R^2`$. So it is at most the change of $`\phi_j/\phi^*_j+\log\mathrm{out}_j`$ plus $`\varepsilon^2R^2+\varepsilon RR'/w`$.
- $`g_j(\phi_j'-\phi_j)`$ is the change of $`g_j(\phi_j-\phi^*_j)`$ minus $`(\phi_j'-\phi^*_j)(g_j'-g_j)`$, and $`|g_j'-g_j|\le\Lambda_1\frac83\varepsilon R`$. The error is $`\le3\Lambda_1\varepsilon RR'`$.
- $`g_j\varepsilon\phi_j'O_j\le\varepsilon K\Lambda_1Y_jR`$.

The $`\beta`$ terms are the same with $`-g_j`$. All this carries one more factor $`\varepsilon`$. The bracketed changes are those of the last sum in (D.6). Adding the errors: the coefficient of $`R^2`$ is at most $`4k/w+2k/w+4k\Lambda_1+2k`$, that of $`RR'`$ at most $`2k(1/w+3\Lambda_1)`$, and $`2K\Lambda_1\sum Y_jR\le K\Lambda_1(Y^2+kR^2)`$; with $`2RR'\le R^2+R'^2`$ the total is below $`\varepsilon^2C_E(R^2+R'^2+Y^2)`$.

*The ends.* $`\phi_0/\phi^*_0-1=o^*/\mathrm{out}_0-1=(1-\mathrm{out}_0/o^*)+(o^*-\mathrm{out}_0)^2/(o^*\mathrm{out}_0)`$, and the last term is $`(\phi_0-\phi^*_0)^2/(\phi_0\phi^*_0)`$. By (E.3), which holds here too, $`\varepsilon(1-\mathrm{out}_0/o^*)/\beta^*_1=[\mathrm{out}_0'-\mathrm{out}_0]/(b\mu^*)+\varepsilon(b\mu^*-\mathrm{arr}_s)/(b\mu^*)`$. Same at $`d`$. ∎

*$`W`$ is bounded above* for $`t\ge t_0`$: $`\log p_1/\beta^*_1-\mathrm{out}_0/(b\mu^*)`$ and the same at $`d`$ are bounded above; $`\log(p/\mathrm{in}),\log(p/\mathrm{out})\le0`$; $`-G_j\le0`$; all pheromone is bounded, so $`\log\mathrm{out}_j,\log\mathrm{in}_j`$ are bounded above; $`\phi,\beta\le K`$ and $`|g|\le1/w`$. $`W(t_0+k)`$ is finite.

### Step D3. What S controls

Write sums over $`t`$ from $`t_0+k`$ to $`T`$, and $`q(t)=(\phi_0-\phi^*_0)^2+(\beta_k-\beta^*_k)^2`$.

(i) *Ends.* $`\beta^*_1\phi^*_0\le1/4`$ and $`\phi_0\le K`$, so the two square terms of $`S`$ are $`\ge(4/K)q`$.

(ii) *Arrivals.* An ant that leaves $`d`$ at $`\tau`$ follows $`P^*`$ with probability $`\pi(\tau)=c_k(\tau)c_{k-1}(\tau+1)\cdots c_1(\tau+k-1)`$, and $`1-\pi\ge\frac1k\sum_i(1-c_{k-i}(\tau+i))`$. Otherwise its chance to reach $`s`$ is $`\le\mu_2`$. Ants in the network at time $`t_0+k`$ contribute a finite total. So $`\sum(b\mu^*-\mathrm{arr}_s)/(b\mu^*)\ge(1-\mu_2/\mu^*)\sum(1-\pi)-C_0`$, and with the same at $`d`$ the arrival terms sum to $`\ge c_D\sum D-C_0`$.

(iii) *Vertices.* Let $`\tilde D(t)=\sum_{i=0}^{k}D(t-i)`$. If $`\tilde D(t)\le1/2`$, all shares on $`P^*`$ are $`\ge1/2`$ at times $`t-k,\dots,t`$, and by (D.4)

```math
\phi_j(\tau+1)=\frac{m_j\rho_j\Phi_j}{1+\varepsilon O_j}\ge\frac{m_j(m_j/2)\,c_j\,\phi_{j-1}(\tau)}{3/2}\ge\frac{m_0^2}{6}\,\phi_{j-1}(\tau).
```

So $`\phi_j(t)\ge\omega_1`$, likewise $`\beta_j(t)\ge\omega_1`$, and $`\Phi_j,\Psi_j\ge\omega_1/2`$.

- $`m_j<1`$: $`\mathcal T_j\ge0`$ always, and if $`\tilde D\le1/2`$, by V1, $`\mathcal T_j\ge(\omega_1/2)\min(z/2,(1-z)/Y_0^2)\,Y_j^2`$ with $`z=\min(z_1,z_2)`$ in the first and $`z=\max(z_1,z_2)`$ in the second place.
- $`m_j=1`$, $`\tilde D\le1/2`$, $`g_j`$ cut off: $`\mathcal T_j\ge4|y|\,\omega_1/2\ge2\omega_1Y_j^2/Y_0`$. Not cut off: $`|\Phi_j/\phi^*-\Psi_j/\beta^*|\le2R/w`$, and $`s\ge|y|/(1+Y_0)`$, $`s\le|y|`$; so with $`\gamma=\omega_1/(1+Y_0)`$: $`\mathcal T_j\ge\Lambda\gamma y^2-2|y|R/w\ge(\gamma/2)y^2-2R^2/(\Lambda\gamma w^2)`$ (as $`\Lambda\ge1`$).
- $`m_j=1`$, $`\tilde D>1/2`$: $`\mathcal T_j\ge0`$ if cut off or $`y=0`$, otherwise $`|y|\le1/(w\Lambda)`$ and $`\mathcal T_j\ge-K|y|/w\ge-2K\tilde D/(\Lambda w^2)`$.

If $`\tilde D>1/2`$ then $`Y_j^2\le Y_0^2\le2Y_0^2\tilde D`$. So there is $`c_V>0`$ (the minimum of the coefficients of $`Y_j^2`$ above; it does not depend on $`\Lambda`$) such that for every $`c_1\in(0,c_V]`$ and $`\Lambda\ge1`$

```math
\sum_j\mathcal T_j\ge c_1Y^2-2kc_1Y_0^2\tilde D-\frac{C_2}{\Lambda}(R^2+\tilde D),\qquad C_2=\frac{2k(1/\gamma+K)}{w^2}.\qquad\text{(D.8)}
```

(iv) *$`R`$ is controlled.* For $`\phi_j(t+1)-\phi^*_j`$ use $`\hat\phi_j-\phi^*_j=m\rho_j(\Phi_j-\phi^*_{j-1})+\phi^*_j(\rho_j/\rho^*_j-1)`$. By (D.4)

```math
|\phi_j(t+1)-\phi^*_j|\le2|\phi_{j-1}-\phi^*_{j-1}|+2K(1-c_j)+\frac{2}{m_0^2}Y_j+\varepsilon KR\qquad(\text{right side at time }t).
```

Square (four terms), use $`(1-c_j)^2\le1-c_j`$, sum over $`t`$, and iterate over $`j\le k`$; the mirror image for $`\beta`$ starts at $`d`$. This gives $`\sum\Delta^2\le C_4[\sum q+\sum D+\sum Y^2+\varepsilon^2\sum R^2]+C_0`$ with $`C_4=4k^3\,16^{k+1}K^2/m_0^4`$. As $`R^2\le2\Delta^2+4kK^2D`$, if $`4C_4\varepsilon^2\le1`$:

```math
\sum R^2\le C_6\Bigl[\sum q+\sum D+\sum Y^2\Bigr]+C_0,\qquad C_6=4C_4+8kK^2.\qquad\text{(D.9)}
```

### Step D4. Absorption

Sum (D.7) from $`t_0+k`$ to $`T`$, insert (i) to (iv), and note $`\sum\tilde D\le(k+1)\sum D+C_0`$ and $`\sum R'^2\le\sum R^2+C_0`$ (the term at $`T+1`$ is bounded, as $`R\le4kK`$):

```math
\begin{aligned}
W(T+1)-W(t_0+k)\ge{}&\varepsilon\Bigl[\frac4K\sum q+c_D\sum D+c_1\sum Y^2-2k(k+1)c_1Y_0^2\sum D\\
&\quad-\frac{C_2}{\Lambda}\Bigl(\sum R^2+(k+1)\sum D\Bigr)\Bigr]-\varepsilon^2C_E\Bigl(2\sum R^2+\sum Y^2\Bigr)-C_0.
\end{aligned}\qquad\text{(D.10)}
```

Choose in this order:

1. $`c_1=\min\bigl(c_V,\ c_D/(8k(k+1)Y_0^2)\bigr)`$.
2. $`c_3=\min(4/K,\ c_D/2,\ c_1)`$. Then the first four terms are $`\ge c_3(\sum q+\sum D+\sum Y^2)`$ with $`\frac{c_D}4\sum D`$ to spare.
3. $`\Lambda=\max\bigl(1,\ 8C_2(C_6+k+1)/c_3\bigr)`$. Then the $`\Lambda`$ terms are $`\le(c_3/8)(\sum q+\sum D+\sum Y^2)+C_0`$. Now $`\Lambda_1`$ and $`C_E`$ are fixed.
4. $`\varepsilon_0`$ is the minimum of the bounds in (D.0), $`1/(2\sqrt{C_4})`$ and $`c_3/(8C_E(2C_6+1))`$.

For $`\varepsilon\le\varepsilon_0`$ the last line is $`\le\varepsilon(c_3/8)(\dots)+C_0`$. So

```math
W(T+1)-W(t_0+k)\ge\frac{\varepsilon c_3}2\Bigl(\sum q+\sum D+\sum Y^2\Bigr)-C_0.
```

$`W`$ is bounded above, so $`\sum D<\infty`$ over all time. $`D(t)\to0`$: all shares on $`P^*`$ tend to 1.

*Limits of $`p,F,B`$.* Also $`q,Y\to0`$, and by (iv) $`\phi_j\to\phi^*_j`$, $`\beta_j\to\beta^*_j`$. $`\mathrm{out}_0=f/\phi_0`$ converges, $`p_1=a_0\mathrm{out}_0`$, $`\mathrm{in}_1=p_1/c_1`$, $`\mathrm{out}_1=\mathrm{in}_1/\rho_1`$, and so on along $`P^*`$: all converge to steady values. The number of ants that leave $`P^*`$ per step is $`\le\text{const}\cdot D(t)`$, summable; off $`P^*`$ survival decays geometrically, so the flow off $`P^*`$ is summable, and $`p_e\to0`$ for every edge off $`P^*`$ by (0.1). ∎

**What is and is not used.** Used: constant inflows; unique best path ($`c_D>0`$); lossy cycles ($`\Gamma`$, $`N_1`$, $`\mu_2`$); positive starting pheromone on $`P^*`$; $`\varepsilon\le\varepsilon_0`$. Not used: acyclicity, losses on $`P^*`$, any condition on starting pheromone elsewhere or on starting flows.

**Limits.** (1) Nothing is claimed for $`\varepsilon>\varepsilon_0`$. No argument can remove this bound for all graphs with lossy cycles: for every $`\delta`$ there are such graphs with small losses on which the flow can miss $`P^*`$ ([Theorem L](proof-lossy-cycle.md)). So $`\varepsilon_0`$ must depend on the losses. For acyclic graphs the question is open in general. If the best path has only unbranched bypasses, in blocks in series, [Theorem P](proof-no-cycles.md#p-blocks-in-series-small-evaporation-any-losses) replaces $`\varepsilon_0`$ by a bound that depends only on the number of edges of a longest path. (2) D does not give the multiplicative-growth part of the conjecture: after rescaling, the loss per vertex is $`1-1/A`$ and $`\varepsilon'=1-\delta/A\ge1-1/A`$, so $`\varepsilon'`$ cannot be small compared with the gap $`c_D\le1-1/A`$, which $`\varepsilon_0`$ requires. On general graphs that part can fail for $`A`$ close to 1 ([Theorem N](proof-multiplicative.md)). (For blocks in series, P covers it when $`1-\delta/A`$ is small.) (3) D does not cover ties. See E3 and [Theorem R](proof-no-cycles.md#r-tied-paths).

---

## F. Additive growth, every δ: the shortest path meets the rest only at s and d

**Theorem F1.** Let $`f(t)=f_0+\alpha t`$ and $`b(t)=b_0+\alpha t`$ with $`\alpha>0`$, $`f_0,b_0\ge0`$, and $`0<\delta<1`$. There is no leakage on $`P^*`$, which has $`k`$ edges, is the unique shortest $`s`$-$`d`$ path, has positive starting pheromone, and meets the rest of $`G`$ only at $`s`$ and $`d`$. The rest of $`G`$ is acyclic (leakage there is allowed). Then all shares on $`P^*`$ tend to 1.

For parallel paths of any lengths, and any number of them, this covers part 2 of the paper's Theorem 2.

*Proof.* **1. Reference.** Let $`a=p_1/\mathrm{out}_s`$ and $`c=p_k/\mathrm{in}_d`$. As in (E.1), for $`t\ge k`$

```math
\begin{aligned}
p_1(t+1)&=(1-\varepsilon)p_1+\varepsilon\bigl[f(t)a(t)+b(t-k+1)c(t-k+1)\bigr],\\
p_k(t+1)&=(1-\varepsilon)p_k+\varepsilon\bigl[b(t)c(t)+f(t-k+1)a(t-k+1)\bigr].
\end{aligned}
```

Let $`o(t)=2\alpha t+f_0+b_0-\alpha(k-1)-2\alpha/\varepsilon`$. Then exactly $`o(t+1)=(1-\varepsilon)o(t)+\varepsilon[f(t)+b(t-k+1)]=(1-\varepsilon)o(t)+\varepsilon[b(t)+f(t-k+1)]`$. Take $`t\ge t_0`$ with $`o>0`$ and $`f,b>0`$ at all times used. Put $`P_1=p_1/o`$, $`P_k=p_k/o`$, $`O=\mathrm{out}_s/o`$, $`I=\mathrm{in}_d/o`$ and

```math
\begin{aligned}
w_0&=\frac{(1-\varepsilon)o(t)}{o(t+1)},& w_1&=\frac{\varepsilon f(t)}{o(t+1)},& w_2&=\frac{\varepsilon b(t-k+1)}{o(t+1)},& w_0+w_1+w_2&=1,\\
&& \tilde w_1&=\frac{\varepsilon b(t)}{o(t+1)},& \tilde w_2&=\frac{\varepsilon f(t-k+1)}{o(t+1)},& w_0+\tilde w_1+\tilde w_2&=1.
\end{aligned}
```

As $`t\to\infty`$: $`w_0\to1-\varepsilon`$ and the other four tend to $`\varepsilon/2`$. $`1/w_2`$ and $`1/\tilde w_2`$ are quotients of two linear functions of $`t`$, so they are bounded and change by at most $`C/t^2`$ per step.

**2. One step.** $`a/P_1=1/O`$. So $`P_1(t+1)/P_1(t)=w_0\cdot1+w_1/O+w_2\,c(t-k+1)/(a(t)O)`$. Let $`J_1\ge0`$ be the logarithm of this mean minus the mean of the logarithms. Then $`\log P_1(t+1)-\log P_1(t)=J_1-(w_1+w_2)\log O+w_2[\log c(t-k+1)-\log a(t)]`$. From $`\mathrm{out}_s(t+1)=(1-\varepsilon)\mathrm{out}_s+\varepsilon(f+\mathrm{arr}_s)`$ we get $`O(t+1)-O(t)=-(w_1+w_2)O+w_1+w_2\,\mathrm{arr}_s(t)/b(t-k+1)`$, that is, $`(w_1+w_2)(1-O)=O(t+1)-O(t)+w_2E_s(t)`$ with $`E_s(t)=1-\mathrm{arr}_s(t)/b(t-k+1)`$. With $`J_2=(w_1+w_2)(O-1-\log O)\ge0`$:

```math
[\log P_1-O](t+1)-[\log P_1-O](t)=w_2\bigl[E_s(t)+\log c(t-k+1)-\log a(t)\bigr]+J_1+J_2.\qquad\text{(F.1)}
```

At $`d`$, in the same way, with $`I`$, $`P_k`$, $`\tilde w_2`$, $`E_d(t)=1-\mathrm{arr}_d(t)/f(t-k+1)`$, $`J_3,J_4\ge0`$, and $`a,c`$ exchanged.

**3. The functional.** $`x_1=\log P_1-O`$, $`x_2=\log P_k-I`$. As $`P_1\le O`$: $`x_1\le\log O-O\le-1`$, and $`x_2\le-1`$. Let

```math
U(t)=\frac{x_1}{w_2}+\frac{x_2}{\tilde w_2}+\sum_{i=1}^{k-1}\bigl[\log a(t-i)+\log c(t-i)\bigr]\qquad(w_2,\tilde w_2\text{ at time }t).
```

All terms are $`\le0`$. Divide (F.1) by $`w_2`$, its mirror image by $`\tilde w_2`$, and add; the logarithms of $`a`$ and $`c`$ telescope:

```math
\begin{aligned}
U(t+1)-U(t)&=E_s(t)+E_d(t)+J(t)+e(t),\qquad J=\frac{J_1+J_2}{w_2}+\frac{J_3+J_4}{\tilde w_2}\ge0,\\
|e(t)|&\le\frac C{t^2}\bigl(|x_1|+|x_2|\bigr)(t+1)\le\frac C{t^2}|U(t+1)|.
\end{aligned}\qquad\text{(F.2)}
```

**4. Arrivals.** For a backward ant that leaves $`d`$ at time $`\sigma`$ let $`q_j(\sigma)`$ be the probability that it reaches $`s`$ with $`j`$ steps more than along $`P^*`$, and $`q_\infty(\sigma)`$ that it never does. $`P^*`$ is the only $`s`$-$`d`$ path with $`k`$ edges or fewer, so $`q_0=c(\sigma)`$, and the others add to $`1-c(\sigma)`$. The rest is acyclic, so $`j\le N`$ for finite $`j`$. With $`T'=T-k+1`$, exchanging sums,

```math
\begin{aligned}
\sum_{t=t_0}^{T}E_s(t)={}&C_0+\sum_{\sigma\le T'}\Bigl[q_\infty(\sigma)+\sum_{1\le j\le N}q_j(\sigma)\Bigl(1-\frac{b(\sigma)}{b(\sigma+j)}\Bigr)\Bigr]\\
&+\sum_{\sigma\le T'}\ \sum_{j>T'-\sigma}q_j(\sigma)\frac{b(\sigma)}{b(\sigma+j)}.
\end{aligned}
```

($`C_0`$: ants that left before $`t_0`$; bounded, and constant for $`T\ge t_0+N+k`$.) The second sum is $`\ge0`$ and nondecreasing in $`T`$. Since $`1-b(\sigma)/b(\sigma+j)\ge\alpha/b(\sigma+1)`$, it is $`\ge\sum(1-c(\sigma))\,\alpha/b(\sigma+1)`$. The third sum is $`\ge0`$ and $`\le\sum_{\sigma=T'-N+1}^{T'}(1-c(\sigma))`$. The same holds at $`d`$ with $`a,f`$. Add both:

```math
\sum_{t=t_0}^{T}(E_s+E_d)=C_0+\mathrm{Mon}(T)+\mathrm{Tr}(T),\qquad\text{(F.3)}
```

where $`\mathrm{Mon}`$ is nondecreasing, $`\mathrm{Mon}\ge\alpha\sum[(1-c)/b+(1-a)/f]`$ (shifted), and $`0\le\mathrm{Tr}(T)\le`$ the sum of $`(1-a)+(1-c)`$ over the last $`N`$ times.

**5. U is bounded.** By (F.2) and (F.3), $`|U(T+1)|\le C_0'+\sum_{t=t_0}^{T}(C/t^2)|U(t+1)|`$. Take $`t_0`$ with $`C/t_0^2\le1/2`$, move the last term to the left, and use the discrete Gronwall inequality: $`\sum1/t^2<\infty`$ gives $`\sup|U|<\infty`$. So $`e`$ is absolutely summable. As $`U\le0`$, $`\mathrm{Mon}(T)+\sum J`$ is bounded; both are nondecreasing, so both converge. Consequences:

- (a) $`\sum[(1-a(t))+(1-c(t))]/t<\infty`$;
- (b) $`J\to0`$;
- (c) $`a,c\ge\text{const}>0`$ and $`x_1,x_2`$ are bounded, so $`O,I,P_1,P_k`$ stay in a compact part of $`(0,\infty)`$;
- (d) $`U(T+1)-\mathrm{Tr}(T)`$ converges to a finite limit.

**6. Slow variation.** By (b) and (c): $`J_2\to0`$ gives $`O\to1`$, and $`J_4\to0`$ gives $`I\to1`$. $`J_1\to0`$: the three numbers $`1`$, $`1/O`$, $`c(t-k+1)/(a(t)O)`$ lie in a compact set and have weights bounded below, so by strict concavity they become equal: $`c(t-k+1)-a(t)\to0`$ and $`P_1(t+1)/P_1(t)\to1`$. As $`P_1=aO`$, $`a(t+1)-a(t)\to0`$. The mirror image: $`a(t-k+1)-c(t)\to0`$. $`k`$ is fixed, so $`a(t-i)`$, $`c(t-i)`$, $`P_1`$, $`P_k`$ are all $`a(t)+o(1)`$ for each fixed $`i`$.

**7. End.** So $`U(T+1)=\Gamma_a\log a(T)-4/\varepsilon+o(1)`$ with $`\Gamma_a=4/\varepsilon+2(k-1)`$, and by (d)

```math
\Gamma_a\log a(T)-\mathrm{Tr}(T)\ \to\ \mathcal L.
```

By (a) and $`\sum1/t=\infty`$ there are times $`T_i`$ with $`a(T_i)\to1`$; by step 6, $`a`$ and $`c`$ tend to 1 on the whole window of $`N+k`$ steps before $`T_i`$, so $`\mathrm{Tr}(T_i)\to0`$. Hence $`\mathcal L=0`$. As $`\mathrm{Tr}\ge0`$: $`\liminf\Gamma_a\log a(T)\ge0`$. So $`a\to1`$, and $`c\to1`$. Interior shares on $`P^*`$ are 1. ∎

**Speed (a heuristic, not proved).** If one other path is used, with $`j`$ extra edges, steps 4 and 7 suggest $`(\Gamma_a+2j)\,d(1-a)/d\log t\approx-2j(1-a)`$ (the $`2j`$ on the left is the in-transit term $`\mathrm{Tr}`$), i.e. $`1-a\approx t^{-2j/(\Gamma_a+2j)}`$. It is compared with runs in [checks/check_F.py](checks/check_F.py). For $`\delta=0.9`$, $`k=3`$, $`j=1`$ the exponent is $`1/23`$, so a simulation cannot show convergence directly.

**Not covered:** general graphs under additive growth, where $`P^*`$ shares interior vertices with other paths. On graphs with directed cycles the statement can fail (section I). On acyclic graphs it is open, except for the blocks in series of [Theorem P](proof-no-cycles.md#p-blocks-in-series-small-evaporation-any-losses) with slow evaporation. Also not covered: ties, and different slopes at the two ends (not in the paper).

---

## I. The extension of Theorem 2 (additive growth) to general graphs fails on a graph with a directed cycle, for every δ

The paper proves its Theorem 2 for two parallel paths, and nothing here touches that. This section is about the step to general graphs, which the paper offers as a conjecture.

**Graph H.** $`s\to u\to d`$ (this is $`P^*`$, 2 edges), $`u\to x\to u`$, and $`s\to a\to b\to d`$ (3 edges). No leakage. $`P^*`$ is the unique shortest $`s`$-$`d`$ path. All 7 edges get positive starting pheromone. $`f(t)=f_0+\alpha t`$, $`b(t)=b_0+\alpha t`$.

**The mechanism.** One group of $`c`$ forward ants and one group of $`c`$ backward ants are both at $`u`$ at even times and both at $`x`$ at odd times. They keep the scaled pheromone $`c`$ on both cycle edges, and then $`\phi_u,\beta_u`$ alternate between 1 and 0. The inflow keeps $`\phi_s,\beta_d`$ near $`1/2`$. So $`p_{su}`$ and $`p_{ud}`$ are multiplied by about $`(1+\varepsilon/2)(1-\varepsilon/2)=1-\varepsilon^2/4<1`$ every two steps.

**Notation** (scaled pheromone, section 0). $`x=p_{su}`$, $`z=p_{ud}`$, $`q_1=p_{ux}`$, $`q_2=p_{xu}`$, $`Y_s=p_{sa}`$, $`Y_d=p_{bd}`$. $`F,B`$ are forward and backward flows. $`\phi_s=f/(x+Y_s)`$, $`\beta_d=b/(z+Y_d)`$, $`\phi_u=F_u/(z+q_1)`$, $`\beta_u=B_u/(x+q_2)`$. Then

```math
\begin{aligned}
x(t+1)&=x\,(1-\varepsilon+\varepsilon(\phi_s+\beta_u)),& z(t+1)&=z\,(1-\varepsilon+\varepsilon(\phi_u+\beta_d)),
\end{aligned}\qquad\text{(I.1)}
```

```math
\begin{aligned}
F_u(t+1)&=F_x+\phi_sx,& F_x(t+1)&=F_u-\phi_uz,\\
B_u(t+1)&=B_x+\beta_dz,& B_x(t+1)&=B_u-\beta_ux,
\end{aligned}\qquad\text{(I.2)}
```

```math
\begin{aligned}
q_1(t+1)&=(1-\varepsilon)q_1+\varepsilon(F_u+B_x-\phi_uz),& q_2(t+1)&=(1-\varepsilon)q_2+\varepsilon(F_x+B_u-\beta_ux).
\end{aligned}\qquad\text{(I.3)}
```

### Lemma I.0 (trap)

Let $`0<\varepsilon<1`$, $`c>0`$, $`\theta=\varepsilon/50`$, $`\xi=\varepsilon^3c/10^4`$, $`r=1-\varepsilon^2/16`$. Suppose at time 0

```math
F_u,B_u\in[(1-\theta)c,(1+\theta)c],\qquad F_x,B_x\in[0,\theta c],\qquad q_1,q_2\ge(1-\theta)c,\qquad0<x,z\le\xi,
```

and let $`n\ge0`$ be such that $`\phi_s(t),\beta_d(t)\le1/2+\varepsilon/50`$ for $`0\le t\le n`$. Then $`x(t+2)\le r\,x(t)`$ and $`z(t+2)\le r\,z(t)`$ for $`t+1\le n`$, and $`x(t),z(t)\le2\xi`$ for $`t\le n+1`$.

*Proof.* Put $`g(t)=(\phi_s+\beta_u)x+(\phi_u+\beta_d)z`$ and $`\Gamma=\varepsilon c/50`$. We show by induction on $`t\le n`$:

- (a) $`\sum_{\tau<t}g(\tau)\le\Gamma`$;
- (b) $`\beta_u(t),\phi_u(t)\le1+0.084\,\varepsilon`$ for $`t`$ even, and $`\le0.042\,\varepsilon`$ for $`t`$ odd;
- (c) $`x(t+1)\le2x(t)`$ and $`z(t+1)\le2z(t)`$;
- (d) if $`t\ge1`$: $`x(t+1)\le r\,x(t-1)`$ and $`z(t+1)\le r\,z(t-1)`$.

Let (b), (c), (d) hold before $`t`$. *(a):* before $`t`$ we have $`\phi_s+\beta_u\le0.52+1.084<2`$, and the same for $`\phi_u+\beta_d`$, so $`g\le2(x+z)`$. By (c), (d) the sum of $`x`$ over times $`\le t-1`$ is at most $`(\xi+2\xi)/(1-r)`$, the same for $`z`$. So the sum of $`g`$ is $`\le12\xi/(1-r)=192\,\xi/\varepsilon^2=0.0192\,\varepsilon c\le\Gamma`$.

*(b):* By (I.2) each of the pairs $`(F_u,F_x)`$, $`(B_u,B_x)`$ swaps in one step up to an error $`\le g`$. So $`F_u(t),B_u(t)`$ are within $`\Gamma`$ of their value at $`u`$ at time 0 for $`t`$ even, and of the value at $`x`$ at time 0 for $`t`$ odd. The numbers $`N=F_u+B_x`$ and $`M=F_x+B_u`$ also swap up to an error $`\le g`$: $`N(t+1)=F_x+\phi_sx+B_u-\beta_ux`$, so $`|N(t+1)-M(t)|\le g(t)`$, and $`M(t+1)=F_u-\phi_uz+B_x+\beta_dz`$. Both are $`\ge(1-\theta)c`$ at time 0. So in (I.3) both brackets at a time $`\tau<t`$ are $`\ge(1-\theta)c-\sum_{\sigma\le\tau}g(\sigma)\ge(1-\theta)c-\Gamma`$, and $`q_1(t),q_2(t)\ge(1-\theta)c-\Gamma`$. With $`\theta=\Gamma/c=\varepsilon/50`$, for $`t`$ even

```math
\phi_u(t)\le\frac{F_u}{q_1}\le\frac{1+\varepsilon/25}{1-\varepsilon/25}=1+\frac{2\varepsilon/25}{1-\varepsilon/25}\le1+0.084\,\varepsilon,\qquad\text{and for }t\text{ odd}\quad\phi_u(t)\le\frac{\varepsilon/25}{1-\varepsilon/25}\le0.042\,\varepsilon.
```

The same for $`\beta_u`$. *(c):* the factor in (I.1) is $`\le1+\varepsilon(0.52+1.084-1)<2`$. *(d):* of $`t-1,t`$ one is even and one odd. The factors are positive and at most $`1+\varepsilon(1/2+0.104\varepsilon)`$ (even) and $`1-\varepsilon(1/2-0.062\varepsilon)`$ (odd). Their product is at most

```math
\begin{aligned}
1+0.166\,\varepsilon^2-\varepsilon^2(\tfrac12+0.104\varepsilon)(\tfrac12-0.062\varepsilon)&=1+0.166\,\varepsilon^2-\varepsilon^2(\tfrac14+0.021\varepsilon-0.006448\varepsilon^2)\\
&\le1-0.084\,\varepsilon^2\le r.
\end{aligned}
```

Finally $`x,z\le2\xi`$ by (c), (d). ∎

### Theorem I1

Let $`0<\delta<1`$, $`\alpha>0`$, $`f_0\ge0`$, $`b_0\ge0`$, $`c>0`$ be **arbitrary**. There is a non-empty open set of starting states of H (all 7 pheromones positive) for which the shares $`p_{su}/\mathrm{out}_s`$, $`p_{ud}/\mathrm{in}_d`$, $`p_{ud}/\mathrm{out}_u`$ and $`p_{su}/\mathrm{in}_u`$ all tend to 0. All of the flow that enters at $`s`$ and at $`d`$, up to a part that tends to 0 exponentially in absolute size, goes through the longer path $`s`$-$`a`$-$`b`$-$`d`$; the two trapped groups, of size about $`c`$, stay on the cycle. The set: the inequalities of Lemma I.0, $`p_{ab}>0`$ arbitrary, and

```math
\begin{aligned}
&F_a(0)\ge f_0-\alpha,\quad F_b(0)\ge f_0-2\alpha,\quad B_b(0)\ge b_0-\alpha,\quad B_a(0)\ge b_0-2\alpha,\\
&Y_s(0),Y_d(0)\ \ge\ \max(0,\ f_0+b_0-2\alpha-2\alpha/\varepsilon)+\kappa\,(1-\varepsilon)^{-t_1},\\
&\kappa=2\alpha(1+1/\varepsilon)+|f_0-b_0|+2.4\,\xi,\qquad t_1=\frac{15\,\kappa}{\varepsilon\alpha}.
\end{aligned}
```

(With strict inequalities this is an open set.)

**How special these starts are.** The factor $`(1-\varepsilon)^{-t_1}`$ is astronomically large ($`t_1\ge30(1+1/\varepsilon)/\varepsilon`$; about $`10^{151}`$ for $`\delta=0.9`$). It is not needed if $`f_0`$ and $`b_0`$ are large compared with $`\alpha`$: if $`\min(f_0,b_0)\ge15\kappa/\varepsilon`$, then $`Y_s(0),Y_d(0)\ge\max(0,f_0+b_0-2\alpha-2\alpha/\varepsilon)`$ is enough, because then $`(\varepsilon/25)f(t)\ge0.6\kappa`$ already at $`t=0`$.

*Proof.* We show $`\phi_s,\beta_d\le1/2+\varepsilon/50`$ at every $`t`$ by induction; suppose it holds before $`t`$. Then Lemma I.0 gives $`x,z\le2\xi`$ up to time $`t`$. Let $`o(t)=2\alpha t+f_0+b_0-2\alpha-2\alpha/\varepsilon`$. Then $`o(t+1)=(1-\varepsilon)o(t)+\varepsilon(f(t)+b(t-2))`$, with $`b(-1),b(-2)`$ given by the formula. The edge $`s\to a`$ gets the forward flow $`f-\phi_sx`$ and the backward flow $`B_a`$, and $`B_a(\tau)=b(\tau-2)-\beta_d(\tau-2)z(\tau-2)`$ for $`\tau\ge2`$, $`B_a(1)=B_b(0)\ge b(-1)`$, $`B_a(0)\ge b(-2)`$. So for $`w=Y_s-o`$: $`w(t+1)\ge(1-\varepsilon)w(t)-\varepsilon\cdot0.52\cdot(2\xi+2\xi)`$, hence

```math
Y_s(t)\ \ge\ o(t)+(1-\varepsilon)^t\,(Y_s(0)-o(0))-2.4\,\xi.
```

Now $`o(t)=2f(t)+(b_0-f_0)-2\alpha-2\alpha/\varepsilon\ge2f(t)-\kappa+2.4\xi`$. So $`x+Y_s\ge2f(t)-\kappa+(1-\varepsilon)^t(Y_s(0)-o(0))`$. If $`t\le t_1`$ the last term is $`\ge\kappa`$, so $`\phi_s\le1/2`$. If $`t>t_1`$ then $`(\varepsilon/25)f(t)\ge(\varepsilon/25)\alpha t_1=0.6\kappa\ge(1/2+\varepsilon/50)\kappa`$, so $`(1/2+\varepsilon/50)(2f(t)-\kappa)=f(t)+(\varepsilon/25)f(t)-(1/2+\varepsilon/50)\kappa\ge f(t)`$, i.e. $`\phi_s\le1/2+\varepsilon/50`$. The same at $`d`$ with $`f`$ and $`b`$ exchanged. This closes the induction, and Lemma I.0 holds for all times. So $`x,z\to0`$ exponentially, $`Y_s,Y_d\ge o(t)-2.4\xi\to\infty`$, and $`q_1,q_2\ge(1-\varepsilon/25)c`$. The four shares tend to 0. The flow into $`P^*`$ at $`s`$ is $`\phi_sx\le2\xi\cdot0.52\cdot r^{\lfloor t/2\rfloor}`$. ∎

*Remarks.* (1) The trapped groups have fixed size $`c`$ while the inflow grows without bound, and still the inflow never gets onto $`P^*`$. (2) The paper's Theorem 2 names no starting flows; here some ants are inside at time 0. Theorem I2 removes this. (3) No symmetry and no exact tuning is needed: the set of starts is open.

### Theorem I2 (no ants inside at time 0)

For every $`\delta\in(0,1)`$ and $`f_0>0`$ there are $`\alpha>0`$ and positive starting pheromones on all edges of H such that, with all interior flows zero at time 0 and $`b_0=f_0`$, the shares on $`P^*`$ tend to 0. One can take $`p_{su}=p_{ud}=p_{sa}=p_{ab}=p_{bd}=f_0`$ (scaled) and $`p_{ux}=p_{xu}=Q`$, for all $`\alpha\le\alpha_0(\varepsilon)f_0`$ and $`Q\ge Q_0(\varepsilon)f_0`$.

*Proof.* Scale $`f_0=1`$. The start is mirror symmetric ($`s\leftrightarrow d`$, forward $`\leftrightarrow`$ backward), so the solution is too: $`x=z`$, $`q=q_1=q_2`$, $`U=F_u=B_u`$, $`X=F_x=B_x`$, $`y=Y_s=Y_d`$, $`F_a=B_b`$, $`F_b=B_a`$. Put $`S=U+X`$, $`\Delta=U-X`$, $`h=x/(x+y)`$, $`\phi_s=f/(x+y)`$, $`\phi_u=U/(x+q)`$.

**Lemma I.3.** Let $`T\ge2`$, $`\xi=x(T)`$, $`0\le\eta\le0.1`$, $`0<r<1`$, $`\Gamma=6\xi/(1-r)`$, $`E=\max(0,S(T)-q(T))+\Gamma`$, $`S_-=S(T)-\Gamma-E>0`$, and assume (all at time $`T`$)

- (i) $`(S+2\Gamma)/S_-\le1.4`$;
- (ii) $`|\Delta|>2\Gamma`$;
- (iii) $`\Bigl(1+\varepsilon\bigl(\eta-\frac12+\frac{S+2\Gamma}{2S_-}\bigr)\Bigr)^2-\varepsilon^2\Bigl(\frac{|\Delta|-2\Gamma}{2S}\Bigr)^2\le r`$;
- (iv) $`\omega:=\bigl(\alpha(1+1/\varepsilon)+\nu/2+1.2\xi\bigr)/f(T)<1`$ and $`\frac1{2(1-\omega)}\le\frac12+\eta`$, where $`\nu=\max(0,\ o(T)-y(T),\ f(T-2)-F_b(T),\ f(T-1)-F_a(T))`$ and $`o(t)=2\alpha t+2-2\alpha-2\alpha/\varepsilon`$.

Then $`x(t+2)\le r\,x(t)`$ for $`t\ge T`$, and the shares on $`P^*`$ tend to 0.

*Proof.* Induct on $`t\ge T`$ with the claims: $`\phi_s(t)\le1/2+\eta`$, $`\phi_u(t)\le1.4`$, $`x(t+1)\le2x(t)`$, and $`x(t+1)\le r\,x(t-1)`$ if $`t>T`$. Put $`g=(\phi_s+\phi_u)x\le2x`$; as before the sum of $`g`$ over $`T,\dots,t-1`$ is $`\le2\cdot3\xi/(1-r)=\Gamma`$, and $`x\le2\xi`$ so far.

*$`\phi_s`$.* $`w=o-y`$ satisfies $`w(t+1)=(1-\varepsilon)w+\varepsilon(\phi_sx+f(t-2)-F_b(t))`$. Here $`f(t-2)-F_b(t)\le\nu`$ for $`t=T,T+1`$ (as $`F_b(T+1)=F_a(T)`$), and it equals $`\phi_sx`$ at time $`t-2`$ for $`t\ge T+2`$. So $`w(t)\le\nu+0.6(2\xi+2\xi)=\nu+2.4\xi`$, and $`x+y\ge2f(t)-2\alpha-2\alpha/\varepsilon-\nu-2.4\xi\ge2f(t)(1-\omega)`$, because $`f(t)\ge f(T)`$. So $`\phi_s\le1/2+\eta`$ by (iv).

*$`\phi_u`$.* $`S(t+1)=S+\phi_sx-\phi_ux`$ and $`\Delta(t+1)=-\Delta+\phi_sx+\phi_ux`$. So $`|S(t)-S(T)|\le\Gamma`$ and $`\bigl||\Delta(t)|-|\Delta(T)|\bigr|\le\Gamma`$. For $`w=q-S`$: $`w(t+1)=(1-\varepsilon)w-\phi_sx+(1-\varepsilon)\phi_ux\ge(1-\varepsilon)w-g`$. So $`q(t)\ge S(t)-E\ge S_-`$, and $`\phi_u(t)\le U(t)/S_-\le(S+\Gamma)/S_-\le1.4`$.

*One step:* the factor $`1+\varepsilon(\phi_s+\phi_u-1)\le1+\varepsilon<2`$. *Two steps:* $`U(t-1)+U(t)=S(t-1)+\phi_sx(t-1)\le S+2\Gamma`$ and $`|U(t)-U(t-1)|=|-\Delta(t-1)+\phi_sx(t-1)|\ge|\Delta|-2\Gamma`$. The two factors are positive and at most $`c_i=1+\varepsilon(\eta-1/2+U_i/S_-)`$. We have $`c_1c_2=((c_1+c_2)/2)^2-((c_1-c_2)/2)^2`$, and as $`S_-\le S`$ this is at most the left side of (iii). So it is $`\le r`$.

So $`x\to0`$ and $`y\ge o-\nu-2.4\xi\to\infty`$. ∎

**The limit system $`\alpha=0`$, $`Q=\infty`$.** For fixed $`T`$ the state $`(x,y,U,X,F_a,F_b)`$ at time $`T`$ and $`1/q(T)`$ are continuous functions of $`(\alpha,1/Q)`$ near $`(0,0)`$, because they are given by finitely many rational steps with positive denominators; at $`(0,0)`$ we have $`\phi_u=0`$ and $`1/q=0`$. In this limit let $`e_t=h(t)`$ be the flow that enters $`P^*`$ at time $`t`$, and $`O=x+y`$. Nothing leaves the cycle, so $`S(t)=\sum_{\tau<t}e_\tau`$ and $`\Delta(t+1)=-\Delta(t)+e_t`$, so $`|\Delta(t)|=\bigl|\sum_{\tau<t}(-1)^\tau e_\tau\bigr|`$. Further $`O(t+1)=(1-\varepsilon)O+\varepsilon(1+F_b)`$ and $`x(t+1)=x\,((1-\varepsilon)O+\varepsilon)/O`$, so

```math
\frac{e_{t+1}}{e_t}=\frac{(1-\varepsilon)O+\varepsilon}{(1-\varepsilon)O+\varepsilon+\varepsilon F_b(t)}\le1.
```

$`F_b(0)=F_b(1)=0`$, and $`F_b(t)=1-e_{t-2}\ge1/2`$ for $`t\ge2`$, as $`e_0=1/2`$. $`O(0)=2`$, so $`O\le2`$ always, and the ratio is $`\le2/(2+\varepsilon/2)<1`$ for $`t\ge2`$. Hence $`e_0=e_1=e_2>e_3>e_4>\dots`$, $`e_t\to0`$ geometrically, $`S(t)\to S_\infty<\infty`$, and $`|\Delta(t)|\to d_\infty=(e_0-e_1)+(e_2-e_3)+\dots\ge e_2-e_3>0`$. $`O\to2`$ because $`F_b\to1`$, and $`x=e_tO\to0`$, $`y\to2`$, $`F_a,F_b\to1`$.

Choose $`r=1-\varepsilon^2d_\infty^2/(8S_\infty^2)`$ and check Lemma I.3 at a large time $`T`$ in this limit: $`\xi\to0`$, $`\Gamma\to0`$, $`q=\infty`$, so $`E=\Gamma`$, $`\nu\to0`$, $`\omega\to0`$. Take $`\eta>0`$ so small that $`(1+\varepsilon\eta)^2\le1+\varepsilon^2d_\infty^2/(16S_\infty^2)`$ and $`\eta\le0.1`$. The left sides of (i) to (iv) tend to $`1`$, to $`|\Delta|=d_\infty>0`$ (while $`2\Gamma\to0`$), to $`(1+\varepsilon\eta)^2-\varepsilon^2d_\infty^2/(4S_\infty^2)\le1-3\varepsilon^2d_\infty^2/(16S_\infty^2)<r`$, and to $`1/2<1/2+\eta`$. So for some $`T\ge3`$ all hold with strict inequality, and $`q(T)>S(T)`$. By continuity they hold for all small $`\alpha>0`$ and large $`Q`$. ∎

**Certified examples.** The programs [checks/cert_I.py](checks/cert_I.py) and [checks/cert_full.py](checks/cert_full.py) use interval arithmetic with outward rounding, from the start with no ants inside to a time $`T`$ at which Lemma I.3 applies. The first uses the mirror symmetry. The second was written separately and steps the full model without it. Both certify the same four starts at the same $`T`$. Scaled starting pheromone: 1 on $`su`$ and $`ud`$, 2 on $`sa`$, $`ab`$, $`bd`$, and $`Q`$ on the cycle; $`f_0=b_0=1`$. These starts differ from Theorem I2 (2, not 1, on the longer path). They are separate examples, not instances of the theorem.

| $`\delta`$ | $`\alpha`$ | $`Q`$ | $`T`$ | scaled pheromone on $`su`$ at $`T`$ |
|---|---|---|---|---|
| 0.5 | $`10^{-4}`$ | $`10^{20}`$ | 4640 | $`5.008\cdot10^{-9}`$ |
| 0.1 | $`10^{-4}`$ | $`10^{20}`$ | 2880 | $`1.972\cdot10^{-7}`$ |
| 0.9 | $`10^{-7}`$ | $`10^{40}`$ | 560 | $`3.559\cdot10^{-13}`$ |
| 0.5 | $`10^{-2}`$ | $`10^{30}`$ | 4060 | $`6.542\cdot10^{-12}`$ |

## J. Constant inflow: a cycle with exactly zero loss

**Theorem J.** Graph H, $`f=b=1`$, no loss at $`u`$ and $`x`$, $`m_am_b=1-\lambda`$ with $`0<\lambda\le0.07\,\varepsilon`$. $`P^*`$ is the unique best $`s`$-$`d`$ path (survival 1 against $`1-\lambda`$). There is a non-empty open set of starts with positive pheromone on every edge for which the shares on $`P^*`$ tend to 0 and all flow that enters goes to the path with **more** leakage: the conditions of Lemma I.0 with $`c=1`$, and $`Y_s,Y_d\ge2-\lambda`$, $`F_a\ge m_a`$, $`B_b\ge m_b`$, $`F_b,B_a\ge1-\lambda`$.

*Proof.* As in I1, with the constant $`o=2-\lambda=(1-\varepsilon)o+\varepsilon(1+(1-\lambda))`$: as long as Lemma I.0 applies, $`Y_s,Y_d\ge2-\lambda-2.4\xi`$. Here $`2.4\xi\le0.00024\,\varepsilon`$. And $`2/(1+\varepsilon/25)=2-0.08\varepsilon/(1+\varepsilon/25)\le2-0.0769\,\varepsilon\le2-\lambda-2.4\xi`$. So $`\phi_s,\beta_d\le1/(2-\lambda-2.4\xi)\le1/2+\varepsilon/50`$, and the induction closes. $`x,z\to0`$ exponentially and $`Y`$ stays $`\ge1`$. ∎

*An exact degenerate case.* Without any second route: $`s\to v\to d`$, $`v\to x\to v`$ without loss. For every $`c\ge0`$ there is an exact steady state in which $`v\to d`$ has share $`1/(1+c)`$ (checked in exact fractions by [checks/check_llc.py](checks/check_llc.py)). So "all flow on $`P^*`$" already fails there as a statement about shares at $`v`$.

**What J does and does not say.** It needs a directed cycle with *exactly* zero loss. The paper allows $`l_v=0`$ (it uses such vertices to model longer edges). In its leakage simulations all $`l_v>0`$ almost surely, and J does not touch those. If each cycle loses something, D applies for slow evaporation. For a fixed $`\delta`$ a cycle with small losses can still trap the flow, on a different graph and from starts of a similar kind: [Theorem L](proof-lossy-cycle.md). In I the zero loss is the hypothesis of the paper's Theorem 2 itself, so there every directed cycle is of this kind.

---

## G. Against the exact wording of the paper

**Theorem 1 (paper).** Two parallel paths; constant non-zero inflows at both ends; positive starting pheromone on all edges of the least-leakage path $`P_1`$; linear rule. Claim: "converges to a state where all the flow goes through" that path. In their proof this means: the normalised pheromone of every edge of $`P_1`$, in both directions, is eventually $`\ge1-\epsilon`$ for every $`\epsilon`$. That is our "shares tend to 1".

**Theorem 2 (paper).** Same graph and start, no leakage, $`P_1`$ the shorter path, inflow (1) $`A^t`$ times the start with $`A>1`$, or (2) start $`+\,\alpha t`$ with $`\alpha>0`$, the same growth constant at both ends.

**Conjecture 1 (paper).** "The provable convergence results in Theorems 1 and 2 hold for general graphs."

| item | paper | here |
|---|---|---|
| model | equations (1) to (5), one step per edge, both flows, linear rule | the same in E, A, B, D, F, I, J. **C uses a different model** |
| delays | an edge of length r is r unit edges with zero-loss vertices in between | covered: zero-loss vertices are allowed on the best path and elsewhere in E, B, D |
| inflows | both non-zero | f, b > 0 (F also allows a starting inflow of 0) |
| starting pheromone | positive on the best path | the same; anything ≥ 0 elsewhere, read as in section 0, convention 1 |
| starting flows | not mentioned | arbitrary in the positive results |
| "the" best path | unique, implied by the wording | unique; ties in E3 and [R](proof-no-cycles.md#r-tied-paths) |
| δ | every δ in (0,1) | E, A, B, F, I, J: every δ. **D: only δ near 1, depending on graph, leakage and inflow** |

**The part for Theorem 1 (constant inflow).**

- *Proved:* every graph in which the best path meets the rest only at $`s`$ and $`d`$, every $`\delta`$ (E1). Every graph whose directed cycles are lossy (so every acyclic graph), if $`\delta`$ is close enough to 1, where "close enough" depends on graph, leakages and inflows but not on the start (D). For lossy cycles and every $`\delta`$: the state on the best path is the only stable steady state (B1, B3). This does not mean that most starts end there, see the remark after B3. Blocks in series with unbranched bypasses, if $`\varepsilon\le1/(6\Lambda^2)`$, however close the losses are to a tie ($`\Lambda`$ = edges of a longest path; [P](proof-no-cycles.md#p-blocks-in-series-small-evaporation-any-losses)). Some networks with bypasses at interior places, for every $`\delta`$ ([S1, S2](proof-no-cycles.md#s-bypasses-that-may-branch)).
- *Open:* acyclic graphs outside E1, S1 and S2 for $`\delta`$ below the thresholds in D, P and S3. The smallest one is $`s\to v\to d`$ with $`s\to x\to v`$ and $`v\to y\to d`$, open near ties for $`\delta<0.93`$. For graphs with lossy cycles: which losses and which $`\delta`$ are enough.
- *Can fail:* if a directed cycle through an interior vertex of $`P^*`$ has exactly zero loss (J: an example for every $`\delta`$). Also if every vertex and every cycle loses ants, but only few ([Theorem L](proof-lossy-cycle.md): an example for every $`\delta`$, with ants inside at time 0; [L′](proof-long-cycle-and-empty-starts.md#l-the-trap-of-theorem-l-from-a-start-without-ants): also without ants inside, with very much pheromone on the pair of edges). On a long cycle a loss per vertex of order $`1-\delta`$ can be enough ([Q2](proof-long-cycle-and-empty-starts.md#q-a-long-cycle-visited-by-two-bunches)).
- *How D and L fit together:* for fixed losses, $`\delta`$ close enough to 1 works. For fixed $`\delta`$, small enough losses can fail.

**The part for Theorem 2 (1), multiplicative growth.** Proved: graphs as in E1 (E4), and blocks in series if $`1-\delta/A`$ is small ([P](proof-no-cycles.md#p-blocks-in-series-small-evaporation-any-losses)). For general graphs only the local statement (B1, B3 after rescaling). D gives nothing here. *Can fail:* for every $`\delta`$, on a graph with a directed cycle, if $`A`$ is close enough to 1 ([Theorem N](proof-multiplicative.md), with ants inside at time 0; [N′](proof-long-cycle-and-empty-starts.md#n-the-trap-of-theorem-n-from-a-start-without-ants): also without). On a graph with a long directed cycle $`A^2(A-1)<1-\delta`$ is enough ([Q1](proof-long-cycle-and-empty-starts.md#q-a-long-cycle-visited-by-two-bunches)). *Open:* larger $`A`$ on graphs with directed cycles, and acyclic graphs outside E4 and P. The paper's simulations ($`\delta=0.9`$, $`A=1.1`$) lie far outside the range of N, but only just outside that of Q1 (0.121 against 0.1). What separates them from Q1 is mainly the start and the long cycle.

**The part for Theorem 2 (2), additive growth.** It fails for some starts on a graph with a directed cycle, for every $`\delta`$ (I1: every $`\alpha>0`$ and $`f_0,b_0\ge0`$, an open set of starts with some ants inside at time 0; I2: no ants inside at time 0, $`\alpha`$ small compared with $`f_0`$). Proved true: $`P^*`$ meets the rest only at $`s`$ and $`d`$, rest acyclic (F1), and blocks in series for slow evaporation ([P](proof-no-cycles.md#p-blocks-in-series-small-evaporation-any-losses)). Open: other acyclic graphs.

**Is the counterexample a fair reading?** Checked point by point against the paper: directed graph; one unique shortest path; positive starting pheromone on all edges; no leakage, as Theorem 2 demands; the same $`\alpha`$ at both ends; linear rule; any $`\delta`$. "General graphs" includes directed cycles: two of the paper's random families have a version with edges in both directions, and the example needs only one such pair ($`u\leftrightarrow x`$). The paper simulated growth only by a constant factor per step, not additive growth. Three limits: (1) in I1 ants are inside at time 0, and in I2 the cycle starts with very much pheromone; from the starts the paper simulated we never saw a trap; (2) the paper motivates directed edges by ants not turning around, which a cycle $`u\to x\to u`$ does not fit well; (3) on acyclic graphs the example says nothing.

**What it does not touch.** The examples in I, J and L say nothing about multiplicative growth. After rescaling every cycle is lossy there, with the same loss at every interior vertex, and L needs $`K<m`$ on two paths with the same number of edges. That case needs Theorem N or Q1.

So Conjecture 1, read for all directed graphs, fails in its additive part, and its Theorem 1 part fails if a directed cycle may have exactly zero loss (J). If every directed cycle loses something, the Theorem 1 part still fails for every $`\delta`$ on some graphs with small losses (L), and holds on each such graph for $`\delta`$ near 1 (D). The multiplicative part fails for every $`\delta`$ if $`A`$ is close enough to 1 (N; with a long cycle whenever $`A^2(A-1)<1-\delta`$, Q1), and holds for every $`A`$ on graphs as in E4. All these failures are on graphs with a directed cycle and from special starts. For acyclic graphs we know no counterexample to any part.

## H. Trivial failures of a too literal reading

1. *A best path with a zero starting edge.* That edge stays at zero for ever (section 0, convention 1). The colony then goes to the best path among those with positive start, if the theorems apply to that smaller graph. The paper's hypothesis (positive start on $`P_1`$) excludes this.
2. *Ties.* With two best paths meeting only at $`s`$ and $`d`$, both keep a positive share for ever (E3; other ties without directed cycles: [R](proof-no-cycles.md#r-tied-paths)). "The minimum leakage path" must be unique.
3. *0/0.* If all out-edges of a vertex have zero pheromone the rule is undefined. This matters only for ants in flight at time 0. We let them vanish.
4. *One-way flow* ($`b=0`$): the conjecture's hypothesis excludes it. The paper's Theorem 3 shows failure.

None of these four is a counterexample to the conjecture under a fair reading. Sections I and J are of a different kind.
