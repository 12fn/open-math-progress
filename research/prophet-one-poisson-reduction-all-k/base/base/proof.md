# A sharp three-choice prophet inequality

## 1. Statement and conventions

[ORdős 59](https://ordos-problems.github.io/problems/kunit-prophet-onl-off-adversarial.html), attributed there to Will Ma, asks in part

> Determine the tight value of $\inf_F \mathrm{ONL}(F,k)/\mathrm{OFF}(F,k)$ for adversarial-order $k$-unit prophet inequalities when $k>1$, or prove nontrivial upper and lower bounds.

The specific ceiling in `scout/NOVELTY.md`, item 7, is “ONL/OFF < 0.6853 at k = 3”. We give an explicit finite example and determine the infimum in the following model.

An instance is a finite ordered list of known independent nonnegative integrable rewards. The adversary chooses the list. The online policy sees each reward in turn, may irrevocably take at most three, and maximizes the expectation of their sum. Write $V$ for its optimum and $P$ for the expected sum of the largest three realized rewards, padding with zeros. Exclude $P=0$ from ratios. The ordered laws are known to the policy, as in the indexed model of [Jiang, Ma and Zhang, §1.1](https://arxiv.org/pdf/2107.02058#page=3). Equivalently, take the worst permutation of each multiset of laws with the optimum evaluated for that permutation. A weighted Bernoulli reward is $w$ with probability $p$ and zero otherwise.

**Theorem.** The infimum of $V/P$ for three slots equals $\rho=1/c_*$ both for all such laws and for weighted Bernoulli laws alone. For weighted Bernoullis the same result holds if only the multiset is initially known and the current identity is revealed on arrival, even if the next index can depend on the observed past, with all pending draws still independent of that choice. In all these cases
\[
 0.68523537308737325534163 < \rho < 0.68523537308737325534164 .
\]
The exact specification of $c_*$ below uses only a maximum of elementary functions. The infimum is approached by finite weighted Bernoulli lists. One such list with 5,118 entries already gives $V/P<0.68525$.

Define
\[
 Z(t)=e^{-t},\quad D(t)=Z(t)(3+2t+t^2/2),\quad
 H(t)=Z(t)(4+3t+t^2),\quad a=1.54,\quad b=2.4 .
\]
For $1.459\le c\le1.46$ set
\[
 A_c(x)=Z(x)(2c-D(x)),\qquad B_c(l)=Z(l)(c-D(l)),
\]
\[
 M(c)=4-3c+\max_{0\le x\le a,\ 2\le l\le3}
              [A_c(x)+xB_c(l)] .                                      \tag{1}
\]
Then $c_*$ is the unique zero of $M$ in this range. All terminating decimals used in inequalities are rationals.

We first give the hard instances. For the reverse inequality we prove that a worst weighted Bernoulli list can be sought among four price levels. We eliminate the top level by conditioning on the first success, and control the other levels using the probabilities of zero and one success. The calculus verifying (1) is in §§7–8. Section 9 extends the ordered-list result to general distributions. All the arguments concern the realized top three.

## 2. Online recursion and hard instances

For a suffix let $V_j$ be the optimum with $j$ slots, $V_0=0$, and $t_j=V_j-V_{j-1}$, for $1\le j\le3$. Prepending an independent value $W$ gives
\[
 V'_j=V_j+\mathbb E(W-t_j)^+,\qquad
 t'_j=\mathbb E\min(t_{j-1},\max(t_j,W)),\quad t_0=+\infty .          \tag{2}
\]
Indeed, conditioning on the first observation gives a choice between $V_j$ and $W+V_{j-1}$. This proves optimality by induction for all history-dependent policies, including randomized ones. The second formula follows by subtraction. Starting with zero marginals, the clamp formula proves inductively that they are nonnegative, nonincreasing in $j$, and each is nondecreasing as we prepend offers. The update of the vector of **values** is monotone in each continuation value, by the max formula.

For the hard instances, use the following order.

* Three sure offers of price $B$.
* Independent offers of price $A$, with success count $Y$.
* Independent offers of price 1, with success count $X$.
* A single jackpot of price $J>1$ with probability $1/J$.

Set $z=\Pr(X=0)$, $v=\Pr(X=1)$, $r=\Pr(Y=0)$, and
\[
 A=1-z,\qquad B=1-z-vr .
\]
These prices are ordered since $z+v\le1$. Backwards, (2) gives marginals $(1,0,0)$ after including the jackpot, then $(1,1-z,1-z-v)$ after including the units. In fact each unit success in the linear update shifts the previous marginal vector one place right with a 1 inserted, and failure leaves it alone. At price $A$ only the third marginal can change, mixing towards $A$ until the residual gap is $vr$. Finally all three sure offers leave the marginals unchanged. Thus
\[
 V=3-2z-vr .
\]
Write $d_j(N)=\mathbb E(j-N)^+$ for an integer count, and $d=d_3$. Without the jackpot, the prophet with $j=2,3$ earns
\[
 P_j=j-zd_j(X)-vr\,d_j(X+Y).
\]
Indeed all $j$ places earn at least $B$, the first $\min(j,X+Y)$ earn an additional $A-B$, and the first $\min(j,X)$ another $1-A$. The full prophet earns
\[
 P=1+(1-1/J)P_3+P_2/J .                                                \tag{3}
\]
The deterministic offers, random block and rare last offer in the two-choice construction are due to [Jiang, Ma and Zhang, Proposition 1 and Appendix B.7](https://arxiv.org/pdf/2107.02058#page=57). The two-block three-choice lead and its prices were in `scout/SHORTLIST.md` item 7.

**Finite certificate.** Take $J=10^6$, $X\sim\mathrm{Bin}(2356,1/2048)$ and $Y\sim\mathrm{Bin}(2758,1/2048)$. The choices of $A,B$ above are exact rationals. The finite comparison is
\[
  0.6852488491048\,P < V < 0.6852488491049\,P .
\]
Here is a compressed integer verification recipe implemented in `check_finite.py`. Put $D_0=2048$, $n=2356$, $m=2758$, $S=D_0^{n+m}$. For $k=n,m$ form
$h_{k,i}=\binom{k}{i}(D_0-1)^{k-i}$ for $0\le i<3$, with $h_{k,3}=D_0^k-\sum_{i<3}h_{k,i}$. Use prices $S,SA=S-h_{n,0}D_0^m,SB=SA-h_{n,1}h_{m,0}$. Sum the three largest scaled prices for each $(i,j,e)\in\{0,1,2,3\}^2\times\{0,1\}$ with $i$ units, $j$ middle successes, three bottom prices and $e$ jackpots of scaled price $JS$. Multiply each sum by $h_{n,i}h_{m,j}$ and by $J-1$ if $e=0$. This gives $JS^2P$. Compare to $JS(S+SA+SB)=JS^2V$ by cross multiplication. Capping each count at three preserves the three best offers. The independent Lean check uses every offer and proves the slightly weaker strict ceiling $0.68525$.

**Limits.** For any $0\le x\le l<\infty$, take two blocks of length $N$ with probabilities $x/N,(l-x)/N$ respectively for $X,Y$, and $J=N$, with $N$ large. For a block of intensity $u$, probabilities at $i=0,1,2$ converge to $e^{-u}u^i/i!$ by the binomial formula, including the degenerate case $u=0$. Convolution gives the corresponding limits at $l$ for the sum. Hence $z\to Z(x)$, $vr\to xZ(l)$, $d(X)\to D(x)$ and $d(X+Y)\to D(l)$. Equation (3) gives
\[
 \lim (P-cV)=4-3c+A_c(x)+xB_c(l).                                    \tag{4}
\]
The rectangle in (1) lies inside $x\le l$ and the maximum is attained by compactness. Taking a maximizer at $c_*$ proves the claimed upper bound since $V\ge1$ and $P\ge V$. Deterministic offers may also be approximated by probabilities strictly below one, by continuity for each finite list.


## 3. Sorting and extreme prices for Bernoulli offers

Fix the success probabilities attached to the offers. For an adjacent pair of prices $u\le w$ with probabilities $p,q$, fix $j$ slots and the continuation after the pair, with $t=t_j,\ s=t_{j-1}$. If $u\le t$, the smaller offer does not affect either value $V_j,V_{j-1}$ of that continuation (only $V_j$ matters when $j=1$ besides the constant zero). It is also ignored if seen first, by monotonicity of $t_j$. Suppose $u>t$. Starting from
$V_j+p(u-t)+q(w-t)$, the loss for the order $u,w$ by (2) is
\[
 p\min\{u-t,q(\min(w,s)-t)\}.
\]
For the reverse order it is $pq(\min(u,s)-t)$ since $w-t\ge p(\min(u,s)-t)$. Both entries of the first minimum are at least $q(\min(u,s)-t)$. The order $u,w$ therefore has weakly smaller online value for every capacity. Monotonicity in continuation values propagates this comparison to any prefix. Sorting by increasing weight is worst and leaves $P$ invariant.

This also proves the unknown-order assertion for weighted Bernoullis. With index $i$ presented from a remaining multiset, compare the accept and reject options using the sorted values of the remaining multiset after removing $i$. By induction the same policy subsequently earns at least those values in conditional expectation, even if future choices of indices depend on the past. Before observing the draw at $i$ the resulting lower bound is the optimum for $i$ followed by the sorted rest. By sorting, it is at least the sorted optimum for the original multiset. This works for each possible next index. The offline value is unchanged because all rewards are eventually drawn. The fixed sorted order gives the opposite inequality.

For the rest of the Bernoulli lower bound take probabilities strictly between zero and one. Continuity of the two finite expectations in the probabilities (for $V$ use (2)) then includes all boundary cases. We want $P-c_*V\le0$. Fix the number and ordered probabilities, normalize the largest weight to 1 unless all are zero, and vary the sorted nonnegative weights. On this compact polytope $P$ is linear by the sorted order. The recursion (2) for $V$ is linear on each of finitely many closed polyhedral cells. Indeed choose at every position and capacity a weak sign for the difference between the weight and the current suffix marginal. Recursively this gives linear expressions and linear inequalities, using either choice at a tie. Every point belongs to at least one cell. The maximum of $P-c_*V$ can therefore be taken at a vertex of one of the cells.

Group equal positive weights at this vertex into blocks, ignoring any zeros at the front. For a block of weight $w$, a tie with $t_j$ anywhere in it requires a tie already at its right boundary, just before processing the block backwards. To see this, an input marginal strictly below $w$ remains strictly below it by the positive failure probability and (2), and one above $w$ stays above. A tie persists. Moreover **all** ties of this block for that $j$ impose at most one linear equality in the block variables. When the boundary tie holds and the block weights stay equal, the marginal stays equal to $w$ throughout. One can see this directly in the cell's linear recursion. For $j-1$ with marginal strictly larger the update is zero, and if it too is tied the same reasoning applies from smaller indices upwards. In particular, keeping all boundary ties preserves all internal ties. The zero-weight prefix adds no independent constraint. With strictly positive success probabilities a suffix containing $h$ positive offers has strictly positive $t_j$ for $j\le\min(h,3)$ and zero for $j>h$, by (2) and induction. Thus ties at zero are automatic with the same support.

Across distinct blocks a given $j$ can tie only once, since marginals never decrease and the processed prices decrease. In fact tied indices strictly increase between blocks in backward order, as every index up to and including a tied one stays at least as large as the previous tied price. No tie occurs in the highest block. Each tied block may have several tied indices, so a dimension count alone needs care. The following observation rules out this issue for interior probabilities. At the right boundary of any positive block, **positive** adjacent marginals are strictly separated. Induct on the number of processed positive offers. In an update, the gap between adjacent marginals is a mixture of its old value with a nonnegative gap, so a positive gap stays positive. If two old marginals are zero, the second of them remains zero, and the first can become positive only with a strict gap. This proves the observation.

It follows that every block below the highest must have a tie. In detail, for $h$ distinct positive prices there are $h$ variables on the face preserving equalities of sorted weights and zeros. Normalization fixes one, and each tied block contributes at most one further linear equation. If any lower block lacked a tie, there would be a nonzero two-sided perturbation preserving these equations. For sufficiently small magnitude all strict comparisons remain strict, while all ties persist by the preceding argument (or induction in the recursion along the perturbation). This contradicts being a vertex.

We may consequently describe a vertex by a highest block and then, in backward order, a block at marginal 1, a block at marginal 2, and a block at marginal 3. Insert empty blocks for any skipped indices with prices defined by those marginals. These insertions respect the order since the preceding tie persists and the marginals are ordered. At the end we may insert three sure offers at the final third marginal, or add them to its block. This leaves $V$ unchanged and only increases $P$. This reduction was obtained with all original probabilities interior, before inserting the sure offers.

## 4. Removing a block of jackpots

Let $J_0$ count successes in the highest block, $q=\Pr(J_0\ge1)>0$, $u=\Pr(J_0\ge2)/q$, $w=\Pr(J_0\ge3)/q$. Rescale the high price to $1/q$. The first three marginals after this block in backward time are $(1,u,w)$, since all its successes can be taken up to capacity. Let $X$ count successes at price 1, $Y$ at the next price and $r=\Pr(Y=0)$. The next two prices are $1-z$ and $1-z-t$, where
\[
 z=(1-u)\Pr(X=0),\qquad
 t=r\big((u-w)\Pr(X=0)+(1-u)\Pr(X=1)\big).
\]
Indeed the 1-block shifts the vector at each success as in §2. After this block the second marginal is $1-z$, and its gap to the third is the expression in parentheses. The next block multiplies the gap by $r$. Marginal 3 stays fixed in its own block. Price layers, including the sure bottom offers, give
\[
 V=3-2z-t,\qquad
 P=3+(1-q)(1+u+w)-z\,d(J_0+X)-t\,d(J_0+X+Y).                       \tag{5}
\]
Here the premium above 1 contributes $(1/q-1)\mathbb E\min(3,J_0)$.

Conditional on at least one jackpot success, let $i$ be the first success in any fixed enumeration, with conditional probabilities $\lambda_i$. Let $R_i$ be the count in the strict suffix of the high block after $i$, with its original independent law. Put
\[
 X_i=R_i+X,\qquad z_i=\Pr(X_i=0),\qquad t_i=r\Pr(X_i=1).
\]
The mixture of $R_i$ is distributed as $J_0-1$ conditional on $J_0\ge1$. Hence the averages of $z_i,t_i$ are $z,t$. For each $i$ couple the suffix to the original **unconditional** block so $R_i\le J_0$. For either $N=X$ or $X+Y$,
\[
 0\le d(R_i+N)-d(J_0+N)\le
 \delta_i=\mathbb E[\min(3,J_0)-\min(3,R_i)] .
\]
This holds pointwise since adding $N\ge0$ can only shorten the difference of the capped counts. Since $z_i+t_i\le1$, and the mixture of $\min(3,R_i)$ has mean at least $u+w$,
\[
 \sum_i\lambda_i\delta_i\le q(1+u+w)-(u+w)=1-(1-q)(1+u+w).
\]
In (5), write the two deficit terms using the averages of $z_i,t_i$. Replacing each unconditional deficit there by its suffix counterpart costs at most $\sum_i\lambda_i(z_i+t_i)\delta_i$ in the upper bound. The preceding inequality pays that cost from the difference between 1 and the jackpot premium. Thus
\[
 P-cV\le\sum_i\lambda_i\{4-3c+z_i(2c-d(X_i))+t_i(c-d(X_i+Y))\}.        \tag{6}
\]
In particular we only have to prove, for arbitrary independent Bernoulli sums $X,Y$ (empty allowed), that
\[
 T_c=z(2c-d(X))+vr(c-d(X+Y))\le3c-4,\qquad c=c_* ,                   \tag{7}
\]
where $z=\Pr(X=0),\ v=\Pr(X=1),\ r=\Pr(Y=0)$. We have $z,r>0$.


## 5. Controlling concentration at fixed zero probabilities

Write $x=-\log z,\ y=-\log r,\ l=x+y$. Splitting a single Bernoulli into two independent trials of probabilities $p_1,p_2$ with the same probability of at least one success preserves the probability of zero. Couple the old indicator to the OR of the new ones. The new count gains one precisely on a double hit. If the other trials have count $N$, the decrease in the probability of exactly one success is $p_1p_2\Pr(N=0)$, and the decrease in the deficit $d$ is $p_1p_2\Pr(N\le1)$. Thus $d$ drops by at least as much as the probability of one.

Replace each original trial with failure probability $e^{-u}$ by $m$ such trials with failure probability $e^{-u/m}$ using successive splits. The count from that trial has limiting probabilities $e^{-u}u^i/i!$ for $i=0,1,2$ as in §2, since $m(1-e^{-u/m})\to u$. Convolving the finitely many blocks gives the Poisson probabilities with parameter the sum of the $u$'s at those indices. Applying this argument to $X$ and to the combined count gives
\[
 v\ge xz,\qquad d(X)\ge D(x)+v-xz=zC(x)+v,\quad
 C(x)=3+x+x^2/2,\qquad d(X+Y)\ge D(l).                               \tag{8}
\]
Splitting only $Y$ and conditioning on its limiting count gives the additional inequality
\[
 d(X+Y)\ge r\left[d(X)+y(2z+v)+\tfrac12y^2 z\right].                 \tag{9}
\]
For example the coefficient of $yr$ is the deficit with two slots after $X$. The coarser estimate $d(X)\ge3z+2v$ follows from its definition.

## 6. The ranges of $x$

In this section assume $c=c_*$ exists as in (1), as proved in §7. Let $p=1.459,\ q_1=1.46$.

**First range, $0\le x\le a$.** Write $h=v/z-x\ge0$. From (8),
\[
 T_c\le A_c(x)+xB_c(l)+h[B_c(l)-z^2].
\]
By §7, $\max_{l\ge0}B_c(l)<0.045<Z(a)^2$ and this maximum is attained in $[2,3]$. Dropping the last term and using (1) proves (7).

For both remaining ranges it suffices to use $c=p$. Indeed $T_c-(3c-4)$ has slope $2z+vr-3\le-1$, and $c_*\ge p$. Put $K=3p-4$.

**Far range, $x\ge b$.** Using $d(X)\ge3z+2v$ and (9) we get, with $t=vr$,
\[
 T_p\le z(2p-3z)+t\big[p-z(2e^y+e^{-y}(3+2y+y^2/2))\big]-(2+y)t^2.
\]
The parenthesized function is at least 5 on $y\ge0$. Its derivative is $2e^y-e^{-y}(1+y+y^2/2)>0$ by the exponential series. Completing a square yields
\[
 T_p\le z(2p-3z)+(p-5z)^2/8
       =p^2/8+3pz/4+z^2/8<K ,
\]
using $z\le Z(b)$ and the endpoint inequality of §8.

**Middle range, $a\le x\le b$.** Use $d(X)\ge zC(x)+v$ in both places in (7),(9). With $t=vr$ and $C=C(x)$,
\[
 T_p\le z(2p-zC)+t[p-z(e^y+e^{-y}(C+2y+y^2/2))]-(1+y)t^2 .
\]
Define on $Z(b)\le z\le Z(a)$, with $x=-\log z$,
\[
 f(z)=K-2pz+z^2C(x),\qquad
 g(z,y)=z(e^y+e^{-y}(C(x)+2y+y^2/2))+2\sqrt{(1+y)f(z)}.
\]
It suffices to show $f>0$ and $g\ge p$. Indeed the linear coefficient of $t$ is then at most $2\sqrt{(1+y)f}$, so the last two terms sum to at most $f$ for $t\ge0$.

First,
\[
 f'=-2p+z(5+x+x^2),\quad f''=4-x+x^2>0,\quad f'''=(1-2x)/z<0 .
\]
The tests $f'(Z(a))<0,\ f(Z(a))>0$ imply positivity throughout. The derivative of $2ff''-(f')^2$ is $2ff'''<0$, and $2ff''-(f')^2<0$ at $Z(b)$, so $\sqrt f$ is concave. Also $(zC(x))''=-x/z$ with derivatives taken in $z$. Thus $g$ is concave in $z$ for each fixed $y$, and it remains to check the two endpoints.

At either endpoint
\[
 g_{yy}=z\big(e^y+e^{-y}(C-3+y^2/2)\big)
         -\tfrac12\sqrt f\,(1+y)^{-3/2}
 \ge 2z\sqrt{C-3}-\tfrac12\sqrt f=:\mu>0 .
\]
Integrating this lower bound twice, or applying convexity to $g-\mu y^2/2$, gives
\[
 g(z,y)\ge g(z,y_0)-g_y(z,y_0)^2/(2\mu),\quad
 g_y=z(e^y+e^{-y}(2-C-y-y^2/2))+\sqrt{f/(1+y)} .
\]
At $x=a$ take $y_0=0.7$, and at $x=b$ take $y_0=0$. Both bounds exceed $1.52>p$ by §8. This finishes (7), hence by §§3–4 the lower bound on $V/P$ for all Bernoulli lists.

## 7. The unique constant

On $t\ge0$, $H'(t)=-Z(t)(1+t+t^2)<0$. Since
\[
 B'_c(l)=Z(l)(H(l)-c),
\]
the unique global maximum of $B_c$ is at $l_c$ solving $H(l_c)=c$, in $(2,3)$ by §8 ($H(3)<p$ also follows from $H(3)=22e^{-3}$). Its value $B_*=B_c(l_c)$ is positive since $H>D$. It increases with $c$ by pointwise comparison. For $c=q_1$, $2.496<l_c<2.497$. As $D$ decreases, we obtain the uniform bound
\[
 B_*\le Z(2.496)(q_1-D(2.497))<0.045<Z(a)^2 .
\]
On $[0,a]$,
\[
 A'_c(x)=Z(x)(H(x)-2c),\quad
 A''_c(x)=Z(x)\big(2c-Z(x)(5+4x+2x^2)\big)<0
\]
because the product $Z(x)(5+4x+2x^2)$ decreases and exceeds $2q_1$ at $a$. The function $A_c(x)+xB_*$ has positive derivative at zero and negative derivative at $a$ by §8. Its unique maximizer $x_c$ solves $A'_c(x_c)+B_*=0$.

The maximum (1) is continuous and strictly decreasing. Indeed its affine functions of $c$ on this compact rectangle have bounded slopes $-3+2Z(x)+xZ(l)\le-1$ by $(2+x)e^{-x}\le2$, since $l\ge x$. Section 8 gives two interior arguments of opposite signs and encloses the reciprocal of its unique zero. This establishes the specification used above without any assumption about local optimization.

## 8. Rational verification of the constants

All numerical inequalities needed above can be checked with rational arithmetic. The following are the auxiliary tests in `check_roots.py` (along with redundant endpoint tests).
\[
\begin{gathered}
 H(2)>q_1,\quad H(3)<p,\quad H(2.496)>q_1>H(2.497),\\
 Z(2.496)(q_1-D(2.497))<0.045<Z(a)^2,\quad
 Z(a)(5+4a+2a^2)>2q_1,\quad Z(a)(H(a)-2p)+0.045<0,\\
 p^2/8+3pZ(b)/4+Z(b)^2/8<K.
\end{gathered}
\]
At $x=a,b$ check $f>0,f'<0,2ff''-(f')^2<0$, and for the two choices of $y_0$ in §6 check $\mu>0.2$ and $g-g_y^2/(2\mu)>1.52$.

For the signs in (1), `roots.json` gives exact decimal pairs of boxes $X,L$ for each of two rational test ratios $r_-,r_+$ strictly between the displayed theorem endpoints. At each $c=1/r_\pm$ verify $p<c<q_1$ and
\[
 2<L_-<L_+<3,\quad H(L_-)>c>H(L_+),\qquad 0<X_-<X_+<a.
\]
Enclose $B_*$ by evaluating $B_c(L)$ in interval arithmetic. Verify $A'_c(X_-)+B_*>0>A'_c(X_+)+B_*$. By §7 these are brackets for the unique maximizers. Enclosing $4-3c+A_c(X)+X B_c(L)$ then gives a strictly negative interval at $r_-$ and a strictly positive one at $r_+$. Since $M$ decreases in $c$, $r_-<1/c_*<r_+$.

For reproducibility, each evaluation of $Z$ on a nonnegative interval $[s,t]$ uses the degree 59 Taylor sum at $-t$ as lower bound and degree 60 at $-s$ as upper bound. These bounds follow from the sign of the Taylor remainder. Round the lower endpoint down and the upper up to multiples of $10^{-38}$. For a square root of a nonnegative rational $a'/b'$ take the integer square root of $\lfloor10^{76} a'/b'\rfloor$, divide by $10^{38}$, and add one mesh step for an upper bound. All other operations use rational interval endpoints, all four products for multiplication and only positive denominators for division. These rules together with the certificate specify small finite checks. No floating-point function or root-finder is trusted.


## 9. Reduction of general rewards for a known ordered list

Consider one position with reward $W$ and fixed independent suffix whose marginals are $t_1\ge t_2\ge t_3\ge0$. We can replace $W$ by a short sequence of independent weighted Bernoullis so that the online optimum changes arbitrarily little and the prophet loses arbitrarily little at worst. We give the details since a direct replacement by independent trials for all prices can change the online value.

Cap $W$ at $t_1$. Round the capped value randomly to the adjacent distinct points of $\{0,t_3,t_2,t_1\}$, preserving the conditional mean, and leave a grid point fixed. Call the resulting variable $U$, and write $E=\mathbb E(W-t_1)^+$. All clamping functions in (2) are affine on each rounding interval. Thus for the update by $W$, the first new marginal is $t_1+E$, and the second and third are exactly those for $U$. In the offline comparison with all other draws fixed, the prophet's sum as a function of this single bid is convex and 1-Lipschitz (a maximum of affine functions of slopes 0 and 1). Hence replacing $W$ by $U$ loses at most $E$ in expectation.

Represent the law of $U$ by the maximum of independent offers at $t_3,t_2,t_1$ in that chronological order. Assign its probabilities to three labeled categories with these prices and to zero, breaking equalities arbitrarily, with zero mass assigned to any redundant category. Let $p_i$ be the probability of category $i$ conditional on absence of all higher categories, taking zero if the conditioning probability vanishes. Then independent trials with probabilities $p_i$ have the specified maximum by considering the highest successful category first. This replacement lets the prophet obtain at least the value with $U$.

For a moment take the suffix marginals to be $(t_1+E,t_2,t_3)$. Applying (2) backwards to the $t_1$ trial leaves the first coordinate unchanged and updates the next two to
\[
 t_2+p_1(t_1-t_2),\qquad t_3+p_1(t_2-t_3).
\]
The $t_2$ trial leaves the first two alone and takes the third to
$t_3+(p_1+(1-p_1)p_2)(t_2-t_3)$. The $t_3$ trial does nothing. These are exactly the required marginals after $W$, by the clamping formula for $U$ and the expression for the first marginal. This step uses the three-slot restriction.

It remains to produce the extra $E$ in the first coordinate. When $E>0$, put an independent offer of price $t_1+E/\epsilon$ with probability $\epsilon$ immediately after the three trials, just before the suffix. Its update yields
\[
 (t_1+E,\ t_2+\epsilon(t_1-t_2),\ t_3+\epsilon(t_2-t_3)).
\]
The error from the temporary vector tends to zero. All three trial updates and the finitely many earlier updates are continuous in the input marginals, by (2) (the first-coordinate update is Lipschitz as well). Consequently the online optimum converges to its original value. For the prophet let $L$ be the maximum of zero and all other draws, excluding the rare offer. Its expectation is finite and independent of $\epsilon$. Including the offer increases the prophet's value in expectation by at least $\epsilon(t_1+E/\epsilon-\mathbb E L)$, by displacing at worst a value bounded by $L$ on success. This recovers at least $E$ in the limit. If $E=0$, simply omit the offer.

Apply this single-position replacement once for each of the original positions with the other current laws held fixed, choosing the tolerance at each step smaller than a given total tolerance divided by the original length. All new offers are independent. For every $\eta>0$ we obtain a finite Bernoulli list with $V_{\rm new}\le V+\eta$ and $P_{\rm new}\ge P-\eta$. Applying the proved inequality and sending $\eta$ to zero yields $P\le c_*V$. Together with (4) this proves the theorem. This last replacement uses a fixed suffix for the chosen position. We make no assertion here about hidden order for general laws.


## Appendix. Independent check without root isolation

For an independent verification of the decimal enclosure, `tangent.py` uses `point.json`, a single rational pair $(x_0,l_0)$. It works directly at the two **displayed** rational endpoints for $\rho$.

The second derivatives on the respective ranges in (1) are bounded above by $-0.01$. Indeed for $A$ and $B$ the negative second derivative is
$Z(t)[Z(t)(5+4t+2t^2)-mc]$ with $m=2,1$ respectively. The factors are positive and decreasing, as checked by differentiation and testing the right endpoints at $c=1.46$. If $h''\le-0.01$ on an interval, the quadratic Taylor upper bound gives $\max h\le h(t)+50h'(t)^2$ for any point $t$ in it. At the reciprocal of the smaller ratio endpoint compute an upper bound $U$ on $\max B_c$ this way at $l_0$. Since $x\ge0$, apply the same bound at $x_0$ to $A_c(x)+xU$. After adding $4-3c$ this is negative. At the reciprocal of the larger ratio endpoint, evaluating the original expression at $(x_0,l_0)$ already gives a positive value.

This check uses the degree 50 positive exponential series for $e^t$ on $[0,3]$, adding twice term 51 for an upper bound because subsequent ratios are below $1/2$. Reciprocation bounds $Z$. In evaluating either function $mcZ-Z^2(3+2t+t^2/2)$ and its derivative $Z^2(4+3t+t^2)-mcZ$, substitute the two bounds according to the sign of each term. The checker also verifies the coarse estimates separately, using rational square comparisons for the radicals and the weaker curvature constant $0.2$ in the middle range.

