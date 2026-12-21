# A finite-accuracy formula for the realized multi-unit prophet ratio

## 1. Statement

Fix an integer $k\ge1$. A list has finite length and known ordered laws. Offer $i$ pays $w_i\ge0$ on success, zero otherwise, with success probability $p_i\in[0,1]$. The trials are independent. An online policy sees each realized reward and may take it irrevocably, using one of $k$ places. Write $V$ for the optimal expected sum and $P$ for the expectation of the sum of the $k$ highest realizations, padding by zeros. Define $\rho_k=\inf V/P$ over all such lists with $P>0$. The order is arbitrary but fixed. This uses the realized prophet benchmark throughout.

**Theorem.** Take independent counts $X_1,\ldots,X_{k-1}$. In each block use the sum of an integer constant in $[0,k]$ and at most $k$ independent variables of the forms $\mathrm{Bin}(n,p)$ or $\mathrm{Pois}(\mu)$, where $n$ is a positive integer, $0\le p\le1$, and $0\le\mu<\infty$. All sums can be capped at $k$. Initialize $a=(1,0,\ldots,0)$. In order $j=1,\ldots,k-1$ set $t_j=a_j$ and replace $a$ by $\mathbb E L_j(X_j)a$, where
\[
 (L_j(x)a)_r =
 \begin{cases}
 a_r & r\le j,\\
 a_{\max(j,r-x)} & r> j .
 \end{cases}
\]
Use the old vector on the entire right side. Set $t_k=a_k$. For $S_j=X_1+\cdots+X_j$, define
\[
 B=\sum_{j=1}^k t_j,\qquad
 D=1+k t_k+\sum_{j<k}(t_j-t_{j+1})\,\mathbb E\min(k,S_j).
\]
Then
\[
 \boxed{\displaystyle \rho_k=\min B/D.} \tag{1}
\]
The minimum exists on this domain of capped laws. Section 7 gives a finite rational enclosure and a finite list within any prescribed positive rational error, uniformly in the original length. For $k=1$ the empty parameter list gives $1/2$.

We first prove equality of infima using arbitrary sums of independent Bernoullis for the counts. Sections 2–4 extend the [three-choice argument](base/proof.md) without using any estimates specific to three choices. The rare last offer and initial sure offers follow the construction in [Jiang, Ma and Zhang, Proposition 1](https://arxiv.org/abs/2107.02058).

## 2. Order and ties

Write $V_r$ for the optimal continuation value with $r$ slots and $a_r=V_r-V_{r-1}$ for $1\le r\le k$, with $V_0=0$ and $a_0=+\infty$. Prepending a trial $(w,p)$ gives
\[
 V'_r=(1-p)V_r+p\max(V_r,w+V_{r-1})=V_r+p(w-a_r)^+,
 \qquad
 a'_r=(1-p)a_r+p\min(a_{r-1},\max(a_r,w)).                  \tag{2}
\]
Indeed the suffix law is unchanged after either decision. Conditional optimization, attainable by choosing the better alternative and then continuing optimally, bounds even randomized history-dependent policies. Subtraction gives the second formula inductively from the zero vector. On success the clamp inserts $w$ in decreasing order and truncates. Thus the marginals stay decreasing in the weak sense, nonnegative and coordinatewise nondecreasing as offers are prepended. The value recursion is monotone in the entire continuation value vector.

**Sorting.** Fix a continuation and $r$ places. Consider prices $u\le w$ with probabilities $p,q$ traveling with their prices. Write $b=a_r,\ s=a_{r-1}$. If $u\le b$, it changes neither continuation value at $r,r-1$ (including the constant $V_0$) and is also ignorable when first. For $u>b$, use $V_r+p(u-b)+q(w-b)$ as reference. By (2) its excess over the value for order $u,w$ equals
\[
 p\min(u-b,q(\min(w,s)-b)).
\]
For order $w,u$ it equals $pq(\min(u,s)-b)$ since $w-b\ge p(\min(u,s)-b)$. Both arguments of the first minimum are at least $q(\min(u,s)-b)$. Increasing order therefore weakly decreases the value at every capacity. Prefix monotonicity allows adjacent interchanges anywhere. Sorting increasingly is worst and leaves $P$ unchanged.

**Order information.** The same worst-order value holds if the multiset of laws is known and the fixed permutation is hidden but each identity is revealed on arrival. For a remaining multiset $A$ and $r$ slots let $v(A,r)$ denote the sorted optimum. Upon seeing identity $i$ and its reward $w$, choose the better of $v(A\setminus\{i\},r)$ and $w+v(A\setminus\{i\},r-1)$ when $r>0$, and stop at zero capacity. Induct on $|A|$, with the empty multiset trivial. For any remaining fixed order starting with $i$, independence and induction guarantee the selected continuation value in expectation after each decision. Before observing $w$, the resulting guarantee is the optimum for $i$ followed by the sorted remainder, hence at least $v(A,r)$ by sorting. The sorted permutation supplies the opposite bound, even with advance knowledge. This corollary assumes revealed identities only in this hidden-order formulation.

**Cell vertices.** Prove any desired linear bound $V\ge cP$, $c\ge0$, first for $0<p_i<1$. For a fixed finite list continuity then gives all endpoints. Fix the ordered probabilities after sorting, discard the trivial all-zero price case and normalize the largest price to 1 by homogeneity. The sorted weight polytope is compact. On it $P$ is linear, by taking the last at most $k$ successes for every fixed outcome. Choose a weak sign for each $w_i-a_r$ in the backwards recursion (2), using the suffix just beyond $i$. Inductively the chosen branches give linear expressions and linear constraints. The finitely many resulting closed polytopes cover the domain, and on each the objective $V-cP$ is linear. It suffices to prove the bound at their vertices, since a linear functional on a nonempty compact polytope attains its minimum at a vertex.

Group equal positive weights at a vertex, in backwards order, into $h$ blocks of strictly decreasing prices. Treat any zero prefix separately.

1. Positive neighboring marginals are strictly separated. An old strict gap stays strict by the positive failure weight in (2) and the weak ordering after insertion. If both old entries are zero, the second stays zero, proving the assertion by induction. Also the number of positive marginals is the number of positive offers processed, capped at $k$, since the success weight is positive. Zero offers leave the vector unchanged.
2. Within a block of price $w$, a marginal strictly below $w$ stays strictly below by the positive failure weight. A marginal above $w$ stays above, and equality persists. Thus any tie in the block already holds at its right boundary in chronological order. There can be at most one tied index, by strict separation at positive values. The highest block has none. Tied indices strictly increase across successive tied blocks in backwards order, since indices up through a tied index stay at least at its price.
3. Each block below the highest has a tie. Otherwise vary the $h$ block prices keeping repeated weights equal, the zeros zero and the top fixed. Impose one linear equation per tied block equating its price with the corresponding boundary marginal from the chosen cell expressions. There are fewer than $h$ equations including normalization. Take a nonzero direction in their common homogeneous kernel. Both small signs of the perturbation preserve order, positivity and all strict comparisons by continuity. To see that the actual ties persist, induct through the blocks backwards. The later chronological blocks still follow their cell branches, hence their boundary expressions are correct. Each imposed equality therefore holds in the actual recursion, and persists throughout its own block by (2), so either weak branch remains valid. In the zero prefix all zero ties persist by the support count in step 1. The resulting segment in the same cell contradicts extremality.

Consequently after the highest block one may process blocks indexed $j=1,\ldots,k$ backwards, with price equal to the then current $a_j$. Insert empty blocks for skipped indices. At such a price the success operation in (2) is exactly $L_j(1)$, even with repeated marginals. It fixes the first $j$ entries, including the price itself. Thus successive recorded prices decrease weakly and remain as the final marginal vector. Since $L_j(x)L_j(y)=L_j(x+y)$, independence and linearity give the block update $\mathbb E L_j(X_j)$ for its number of successes. Prepend $k$ sure offers at the last price. This does not change any online marginal and can only increase $P$. With these sure offers the original block at $j=k$ can be dropped entirely, even if the price is zero.

## 3. Replacing the highest block

Let $H$ count successes in the highest block, $q=\Pr(H>0)$, and rescale all prices so the high price is $1/q$. Here $0<q<1$. The high block alone gives marginal vector
\[
 b_r=\Pr(H\ge r)/q \quad(1\le r\le k)
\]
by taking every success up to capacity. In particular $b_1=1$. Call the subsequent recorded prices $t_j$ as before, now starting at $b$. Let $X_j,S_j$ describe the lower blocks as in §1, $\Delta_j=t_j-t_{j+1}$ for $j<k$, and put $d(Z)=\mathbb E(k-Z)^+$. For the augmented vertex from §2,
\[
 V=\sum_j t_j,\qquad
 P=k+(1-q)A-\sum_{j<k}\Delta_j d(H+S_j),
 \qquad A=\mathbb E\min(k,H)/q.                                    \tag{3}
\]
Indeed all $k$ places earn at least $t_k$. Each layer from $t_{j+1}$ to $t_j$ is paid on $\min(k,H+S_j)$ places, and above 1 the extra is $(1/q-1)\min(k,H)$. Telescope using $t_1=1$. Counts in this section may always be left uncapped until evaluation.

Enumerate the high trials in any fixed order. Let $\lambda_i$ be the conditional probability that $i$ is the first success given $H>0$. Let $R_i$ count successes strictly after $i$ with their original independent probabilities. The event specifying the first success only constrains trials through $i$. Thus the mixture of the laws of $R_i$ with weights $\lambda_i$ is the law of $H-1$ given $H>0$. In particular
\[
 b=\sum_i\lambda_i\,\mathbb E L_1(R_i)e_1
\]
where $e_1=(1,0,\ldots,0)$, since entry $r$ of $L_1(x)e_1$ is $\mathbf1_{\{1+x\ge r\}}$.

For each $i$ form the §1 model starting at $e_1$ with $R_i$ added independently to $X_1$ and all other counts unchanged. At $k=1$ there are no counts and this operation is omitted. Denote the resulting data by $t_{ij},\Delta_{ij},B_i,D_i$. Since all later operators are linear, including the padding by the current tied value, the semigroup property for $L_1$ gives
\[
 t_j=\sum_i\lambda_i t_{ij},\qquad V=\sum_i\lambda_i B_i,\qquad
 D_i=k+1-\sum_{j<k}\Delta_{ij}d(R_i+S_j).
\]
These equations concern deterministic prices obtained by expectation. There is no conditioning of online decisions on future successes.

For each fixed $i$ couple $R_i$ with the **unconditional** $H$ by taking its actual strict suffix, independently of the lower blocks. Then $R_i\le H$. For $0\le r\le h$ and $s\ge0$, $\min(k,h+s)-\min(k,r+s)$ lies between zero and $\min(k,h)-\min(k,r)$, by truncation. Hence simultaneously for all $j<k$,
\[
 0\le d(R_i+S_j)-d(H+S_j)\le \delta_i
 :=\mathbb E[\min(k,H)-\min(k,R_i)].
\]
By the first-success mixture,
\[
 \sum_i\lambda_i\delta_i=qA-\mathbb E[\min(k,H-1)\mid H>0]
 \le qA-(A-1)=1-(1-q)A .                                         \tag{4}
\]
The inequality uses $\min(k,h-1)\ge\min(k,h)-1$ for $h\ge1$. Since $\Delta_{ij}\ge0$ and $\sum_{j<k}\Delta_{ij}=1-t_{ik}\le1$, subtracting (3) yields
\[
 \sum_i\lambda_i D_i-P
 =1-(1-q)A-\sum_i\lambda_i\sum_{j<k}\Delta_{ij}
                 [d(R_i+S_j)-d(H+S_j)]\ \ge 0 .                     \tag{5}
\]
The same allowance in (4) pays for all layers together. In particular if $c$ is the infimum of $B/D$ for finite Bernoulli sums, then $V=\sum_i\lambda_i B_i\ge c\sum_i\lambda_i D_i\ge cP$. By §2 this applies before augmentation, to all cells, all probabilities and all orders. This proves $\rho_k\ge c$.

## 4. Finite lists approaching the formula

Conversely fix any finite Bernoulli sums and use the §1 prices. Present in chronological order $k$ sure offers at $t_k$, the trials of blocks $k-1,\ldots,1$ at their own prices, and finally a single independent price $J>1$ with probability $1/J$. The last trial alone gives exactly $e_1$ in (2). The shifts and sure offers give $V=B$ exactly. Write $P_m^0$ for the expected best $m$ places without the last trial, $P_0^0=0$. The same layer decomposition gives $1+P_k^0=D$. The jackpot always takes one place on success, so
\[
 P_J=D-(P_k^0-P_{k-1}^0)/J,\qquad 0\le P_k^0-P_{k-1}^0\le1 .
\]
In particular $P_k^0-P_{k-1}^0=t_k+\sum_{j<k}(t_j-t_{j+1})\Pr(S_j\ge k)$ by subtracting the layers at the two capacities. All earlier prices are at most 1. As $P_J\ge B\ge1$ by offline feasibility,
\[
 0\le B/P_J-B/D\le 1/J .                                           \tag{6}
\]
Consequently $\rho_k=c$. In particular $1\le B\le D\le k+1$ on the finite domain. These inequalities extend to its closure by continuity since all evaluations use finite sums and products of capped masses. There are no division-by-zero exceptions.

## 5. Compressing each count exactly

Only the masses at $0,\ldots,k-1$ are needed for each count. They determine the residual mass at the cap, and both the shifts and the capped sums are unchanged by capping each input first. The next argument is related to [Mattner's moment-constrained extremal theorem](https://arxiv.org/abs/2204.06040), but uses a different constraint and is included in full.

Fix an arbitrary sum of $n$ independent Bernoullis. In the compact cube $[0,1]^n$ require that the coefficients of degrees $0$ through $k-1$ of
\[
 F(z)=\prod_{\ell=1}^n (1-p_\ell+p_\ell z)
\]
match those of the sum. This is a nonempty closed set. Maximize $[z^k]F$ there. At an optimizer omit parameters zero and write
\[
 F(z)=z^s C(z)G(z)
\]
where $s$ is the number of sure successes, $G$ contains one normalized factor for each distinct interior probability, and $C$ the remaining copies. Both $C(1)=G(1)=1$ and $C(0)>0$. If $s\ge k$ the capped law is simply constant $k$. Otherwise let $m=\deg G$. If $m>k-s$, consider
\[
 G_\epsilon(z)=G(z)+\epsilon z^{k-s}(1-z).
\]
Its degree remains $m$ for all sufficiently small $|\epsilon|$, including when the perturbation has degree $m$. All $m$ roots of $G$ are simple and strictly negative. Take disjoint closed intervals inside $(-\infty,0)$ about them with opposite signs at each pair of ends. The signs persist for small $|\epsilon|$, so all $m$ roots remain real and negative. Since $G_\epsilon(1)=1$, factoring at roots $-a$ gives factors $(z+a)/(1+a)$, all valid Bernoulli factors. Restoring omitted zero probabilities keeps $n$ fixed. The change to $F$ is $\epsilon z^k(1-z)C(z)$, preserving all constrained terms but increasing the objective by $\epsilon C(0)$ for small positive $\epsilon$. This contradiction proves $m\le k-s$. Grouping identical factors gives the required shifted sum of at most $k$ binomials. This argument also covers $n<k$ (then the contradiction case cannot occur).

## 6. Compactness and a two-copy evaluation

Work in the simplex of laws on $\{0,\ldots,k\}$. The domain of (1) is compact. To see this, first consider one component, allowing a binomial, a Poisson or a constant $k$. For a sequence of binomials one can pass to a subsequence with fixed $n$ and convergent $p$, or with $n\to\infty$ and $np$ converging in $[0,\infty]$. In the latter case a finite limit $\mu$ gives Poisson masses at every $r<k$ by
\[
 \Pr(\mathrm{Bin}(n,p)=r)=
 \frac{(np)^r}{r!}\prod_{\ell=0}^{r-1}(1-\ell/n)\,(1-p)^{n-r}.
\]
Here $(1-p)^{n-r}\to e^{-\mu}$ by the logarithm expansion at zero. For mean $m\to\infty$ the variance is at most $m$, so the mass below $k$ is at most $m/(m-k)^2$ once $m>k$. The same variance argument and continuity at finite parameters handle Poisson sequences. The additional limit $k$ can be absorbed into the shift of the entire block. Pad unused components by zero, take finite products and use continuity of capped convolution to conclude compactness. Conversely every Poisson component is approximated by $\mathrm{Bin}(n,\mu/n)$ for $n\ge\mu$ tending to infinity. Thus by §5 the indicated domain is exactly the closure of the finite capped laws block by block. The ratio is continuous there by §4, proving existence and (1).

Here is a useful probabilistic evaluation. On a single vector of independent counts define
\[
 T=\min\big(\{j:1\le j<k,\ S_j<j\}\cup\{k\}\big).
\]
Execute the shifts with sampled counts and no averaging, starting at $e_1$. The vector always consists of an initial run of ones followed by zeros. Immediately before step $j$, if no earlier failure $S_i<i$ has occurred, its run has length $\min(k,1+S_{j-1})\ge j$ (with $S_0=0$). Step $j$ extends that run to $\min(k,1+S_j)$. If $S_j<j$, its length is then exactly $j$ and all subsequent shifts leave it fixed. These assertions follow directly from $L_j$ and also describe the case of no failure. The final length is $T$. Independence and linearity give the deterministic §1 vector by expectation, so $t_j=\Pr(T\ge j)$ and $\Delta_j=\Pr(T=j)$ for $j<k$. With a second independent copy $\widetilde S$ of the prefix sums, set
\[
 U=
 \begin{cases}
 \min(k,\widetilde S_T)&T<k,\\
 k&T=k .
 \end{cases}
 \qquad B=\mathbb E T,\qquad D=1+\mathbb E U .                        \tag{7}
\]
Using the same path for both roles could correlate the two factors in a layer and is not justified.

Suppose two models can be coupled so that their entire sequences of capped prefix sums agree except on an event of probability at most $\delta$. Then their $B$ values differ by at most $(k-1)\delta$, and by using two independent copies of the coupling their $D$ values differ by at most $2k\delta$. Since $D,D'\ge1$ and $B'/D'\le1$,
\[
 \left|\frac BD-\frac{B'}{D'}\right|
 \le \frac{|B-B'|+(B'/D')|D-D'|}{D}
 \le (3k-1)\delta .                                                  \tag{8}
\]

## 7. An explicit finite grid with no mean cutoff

Take positive integers $N,H$. Use all shifts $0,\ldots,k$ and at most $k$ binomials per count with
\[
 1\le n\le N,\qquad p=\frac{a}{nH},\qquad a=0,\ldots,nH.
\]
Write $g_{N,H}$ for the finite minimum of $B/D$ on this grid. Then
\[
 \boxed{\displaystyle
 g_{N,H}-(3k-1)k(k-1)(1/N+1/H)\ \le\ \rho_k\ \le\ g_{N,H}.}          \tag{9}
\]

**Uniform shortening.** Replace all Poissons and all binomials of size $n>N$ by size $N$ binomials. For a binomial with $p<1$ put $\mu=-n\log(1-p)$. For a Poisson use its given mean $\mu$. Use replacement probability $1-e^{-\mu/N}$. A size $n>N$ binomial with $p=1$ can first be absorbed into the shift, capped at $k$.

For the coupling take $M\sim\mathrm{Pois}(\mu)$ raw points for each affected component, independently. With $b$ labels, assign each point an independent uniform label from $1,\ldots,b$. The number of occupied labels is $\mathrm{Bin}(b,1-e^{-\mu/b})$. Indeed for label counts $m_1,\ldots,m_b$ of sum $m$, multiplying the Poisson probability at $m$ by $m!b^{-m}/\prod_\ell m_\ell!$ gives the product of the Poisson masses of means $\mu/b$. Use $b=n$ on the original binomial side, no labels on the original Poisson side (count every point), and $b=N$ on the replacement side. On each side use independent labelings across components. Couple unchanged counts identically.

Order *all* raw points by increasing block, then by component, then by point number, using no labels in this ordering. Conditional on all raw counts, inspect the first at most $k$ points **in total**. A pair within one component collides with probability at most $1/N$ on each side. Different components cannot collide. Except with probability at most $2\binom{k}{2}/N$, there is no inspected collision on either side. On this event every block prefix containing fewer than $k$ raw points counts every such point on both sides. Any prefix containing at least $k$ already has $k$ distinct contributions on both sides. Adding the unchanged counts preserves equality after capping. This proves the coupling needed for (8), uniformly even for unbounded means and with no factor for the number of components.

**Rounding.** At size $n\le N$ round $p$ down to the indicated mesh. Coupling individual trials by common independent uniforms, the chance of any discrepancy in a component is at most $n/(nH)=1/H$. There are at most $k(k-1)$ components. Applying (8) separately for the two operations and adding gives the error in (9). The reverse inequality is inclusion. The real transformations used to prove coverage are unnecessary to run the grid.

**Terminating prescription.** For a positive rational tolerance $\varepsilon$, take
\[
 N=H=\max(1,\lceil 4(3k-1)k(k-1)/\varepsilon\rceil),\qquad
 J=\max(2,\lceil 2/\varepsilon\rceil).
\]
Evaluate (9) and realize a minimizer as in §4 with this $J$. The interval from the left endpoint of (9) to the *actual finite ratio* has width at most $\varepsilon$. In particular the witness needs at most
\[
 1+k+(k-1)(k+kN)
\]
offers. All parameters, prices, ratios and comparisons used by the search are rational. For example, enumerate each block by a shift and $k$ possibly empty component slots. There are at most
$(k+1)(1+N+HN(N+1)/2)^k$ descriptions per block. Use binomial masses up through $k-1$, subtract their sum from 1 for the last cell, convolve with the same cap, and evaluate (1). Enumerating all $(k-1)$-tuples gives a finite algorithm polynomial in $1/\varepsilon$ at fixed $k$, including bit costs. Indeed each component denominator divides $(nH)^n$, the products over the list have polynomial bit size, and (7) uses at most two independent copies of the list. The degree of this polynomial can be large. No claim of practical exhaustive enumeration at high accuracy is needed.

Every model point, even if not minimizing, admits finite approximants with this same shortening, rounding and jackpot error bound. If a convention requires $0<p_i<1$, delete zero trials and approximate sure trials by probabilities below one, using continuity for each fixed witness.

## 8. A faster lower bound and a certified example at four slots

This section is optional for (1) and (9). It gives a separate way to prove numerical lower bounds at small $k$ without enumerating the grid. It uses a relaxation, with no claim that the relaxation is exact. We obtain
\[
                       0.72\ \le\ \rho_4\ <\ 0.721596 .               \tag{10}
\]

### A monotonicity lemma

For any finite Bernoulli sum $X$ let $F_i=\Pr(X\le i)$. Define $\lambda_i$ by
\[
 F_i=C_i(\lambda_i),\qquad C_i(u)=e^{-u}\sum_{r=0}^i u^r/r!,
 \quad C_i(\infty)=0.
\]
There is a unique solution in $[0,\infty]$ since $C_i(0)=1$, $C_i$ tends to zero and $C'_i(u)=-e^{-u}u^i/i!<0$ for $u>0$. Then
\[
                 \lambda_0\ge\lambda_1\ge\lambda_2\ge\cdots.            \tag{11}
\]

To prove it, write $p_r=\Pr(X=r)$ and $G$ for the probability generating polynomial. The positive coefficients have consecutive indices, by the independent factors. The sequence $r!p_r$ is log-concave. Indeed each nonzero derivative $g=G^{(r-1)}$ for $r\ge1$ has only real roots by Rolle's theorem, counting repeated roots with their reduced multiplicities. The inequality $g'^2\ge gg''$ follows off the roots by logarithmic differentiation of the product, giving $g'^2-gg''=g^2\sum_a (z-a)^{-2}$ over roots with multiplicity, and on the roots by continuity. Evaluation at zero proves the asserted log-concavity, also trivial for zero derivatives.

Suppose $0<F_i<1$ and take the Poisson masses $\pi_r$ at the finite positive mean $\lambda_i$. The ratios $p_r/\pi_r$ are log-concave on their interval of positivity, since they multiply $r!p_r$ by a positive geometric sequence. Their superlevel set at 1 is an interval (successive log differences are nonincreasing). Equality of total masses through $i$ gives an index at most $i$ with ratio at least 1. Equality of tail masses and the strictly positive Poisson mass beyond the finite support give an index above $i$ with ratio greater than 1. Hence $p_{i+1}\ge\pi_{i+1}$ and $F_{i+1}\ge C_{i+1}(\lambda_i)$. This proves (11). The cases $F_i=0,1$ are immediate.

### Relaxing the two copies

Take a nonnegative proposed lower bound $c$. In block $j$ retain only parameters $\lambda_0,\ldots,\lambda_{k-j-1}$ from (11) and repeat the last one at all higher indices through $k-1$. Every decreasing parameter list in the weak sense defines a valid capped law because $C_i(u)$ increases weakly in $i$ and decreases weakly in $u$. This extension of the retained list makes the count stochastically larger (every cumulative probability weakly smaller). The law of $T$ in (7) stays fixed. In fact, if still alive before step $j$, one already has $S_{j-1}\ge j-1$. A count $X_j\ge k-j$ guarantees $S_j\ge k-1$ and no failure before $k$. The probabilities of all smaller values are preserved. In the second copy the extension can only increase $\mathbb E U$, by coupling ordered distributions with a common uniform quantile for each independent block. Thus it suffices to show $B-cD\ge0$ for these extended laws over all weakly decreasing retained parameters. We apply this to finite Bernoulli sums before taking the infimum in §4.

In a coordinate box, evaluate a small law at the lower parameter endpoints and a large law at the upper endpoints. Increasing the parameters stochastically increases the counts. Consequently $t_j=\Pr(T\ge j)$ is between its values for the small and large laws. In the second copy bound each $\mathbb E\min(k,S_j)$ from above by $m_j$ computed for the large laws. Put $m_k=k$. Since the price drops are nonnegative, telescoping yields
\[
 B-cD\ \ge\ 1-c(1+m_1)+
 \sum_{j=1}^{k-1}\big[1-c(m_{j+1}-m_j)\big]\,t_{j+1}.               \tag{12}
\]
The lower bound used at a leaf takes the smaller of the two endpoint products for each summand separately. This also works if the stochastic endpoints themselves have been rounded outwards.

### Tree verification

[check_four.py](check_four.py) reads [four.tree](four.tree) with no dependence on the search program. There are six retained coordinates grouped as $(3,2,1)$ in block order. The initial interval in each coordinate runs from 0 through $+\infty$. Endpoints are integer codes $m$ denoting $m/1024$ for $0\le m<16384$, with 16384 denoting $+\infty$. After ignoring whitespace the tree is in preorder. A digit 1 through 6 bisects the indicated coordinate at the floor of the midpoint of its two codes, an interior cut. Visit the lower half first. Inside a group, all later upper endpoints can be decreased to at most the cut on the lower side, and all earlier lower endpoints raised to at least the cut on the upper side by (11). These two children cover every ordered tuple of the parent, including the infinite endpoints. Digit 0 checks a leaf. The stack must finish exactly at the end of the tree.

For clarity, here is the arithmetic performed by the checker.

1. Use $Q=2^{55}$. For a finite endpoint $u$, the alternating Taylor sums of degrees 17 and 18 enclose $\exp(-u/32)$ because $0\le u/32\le1/2$. Bound these by multiples of $1/Q$ outwards and square five times with outward rounding. Multiply the endpoints by the exact rational $\sum_{r=0}^i u^r/r!$ and round out to the same mesh, clipping the upper bound to 1. Infinite endpoints give exact zero. For the small law take upper bounds on the CDF, for the large law take lower bounds. Replace each by the running maximum so it is nondecreasing. This preserves both directions because the true CDF is nondecreasing. Append the certain cap and difference to obtain masses.
2. In probability units let $x,y,z$ be the three endpoint mass arrays. Directly counting first failures in (7) gives
   \[
   t_2=1-x_0,\quad t_3=t_2-x_1y_0,\quad
   t_4=t_3-(x_2y_0+x_1y_1)z_0 .
   \]
   Evaluate for both endpoints. For the large laws also compute $d_j=4-m_j$ by convolving the first $j$ arrays through degree three and summing the four coefficients with weights $4,3,2,1$. Put $d_4=0$.
3. Use (12) with $c=18/25$. The survival probabilities and deficits have denominator $Q^3$. The checker multiplies (12) by $25Q^6$ and requires a nonnegative integer at each leaf. All 323,557 leaves pass. The branch selection in [boxes.py](boxes.py) is for reproducibility only. If an attempted search exhausts the mesh without closing a box, it supplies no conclusion for that threshold.

**Finite upper bound.** Use three independent binomials in §4, all of size $n=2048$, with numerators $(1194,1125,1511)$ in block order over the common denominator $M=1024n$. Use $J=10^6$. The four prices are 1 and the three preceding survival formulas with these binomial masses. In chronological order present the four sure offers, then the blocks in reverse block order, then the rare offer, for 6,149 offers in total. The function `finite` in [check_four.py](check_four.py) multiplies each block's masses by $q=M^n$, calculates $B$ with denominator $q^3$ and $D$ with denominator $q^6$, and checks $B<(721596/10^6)(D-1/J)$ by integers. This suffices by §4.
