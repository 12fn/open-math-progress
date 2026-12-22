# A two-sided matching bound on simplex gaskets

## Statement

Consider the ordinary $SG_d(n)$ of [Chang and Chen, §§II–III and VI](https://arxiv.org/pdf/cond-mat/0702071). Write $N=d+1$ and $E=\binom N2$. A dimer configuration is a matching, with a monomer at every uncovered vertex and all weights one. For a **specified** subset $T$ of the $N$ outer corners, let $v_n(|T|)$ count matchings with exactly $T$ covered among those corners. Put

```math
f_n=v_n(0),\qquad \alpha_n=v_n(1)/v_n(0),\qquad
\gamma_n=v_n(N)/v_n(N-1),\qquad
M_n=\sum_{T\subseteq [N]}v_n(|T|).
```

**Theorem.** If $2\le d\le11$, then $v_n$ is positive and strictly log-concave for every $n\ge1$. The limit $z=\lim_{n\to\infty}(\log M_n)/|V(SG_d(n))|$ exists. For every integer $m\ge1$,

```math
\frac{2\log f_m+N\log(1+2\gamma_m)}{N^{m+1}}
< z <
\frac{2\log f_m+N\log(1+2\alpha_m)}{N^{m+1}}.\qquad\text{(1)}
```

The lower endpoints $L_m$ increase strictly and the upper endpoints $U_m$ decrease strictly. Both tend to $z$, with
```math
0<U_m-L_m\le\frac{4}{dN^m}\left(\frac14\right)^{2^{m-1}}.
```
Only the stage-one verification uses an upper limit on $d$.

## Gluing matchings

Start with $K_N$ and distinguish its vertices as corners. At each step use $N$ copies indexed by $i\in[N]$. In copy $i$ retain corner $i$ as outer corner $i$. Identify its corner $j$ with corner $i$ of copy $j$ for each $`i<j`$. These are $E$ separate pair identifications. The vertex count obeys $V_0=N$, $V_{n+1}=NV_n-E$, whence $V_n=N(N^n+1)/2$. Every permutation of labels acts by an automorphism, by induction applying it to the copies and simultaneously to their corner labels. This proves the cardinality dependence used in the definition of $v_n$.

The edge sets of different copies are disjoint. At a junction $ij$ a matching can use an incident edge from copy $i$, from copy $j$, or from neither. Record these three choices as sending one labelled ball to bin $i$, to bin $j$, or skipping it. For an allocation $\omega$ let $x_i(\omega)$ count balls sent to $i$. Restriction to each copy and union in the reverse direction give a bijection, with the junction choices uniquely recovered. Thus

```math
v_{n+1}(|T|)=\sum_\omega \prod_{i=1}^N
v_n\big(x_i(\omega)+{\bf1}_{i\in T}\big).\qquad\text{(2)}
```

Here $x_i\le N-1$. This bound will allow sequence extensions in the proof without changing any counts.

## An allocation inequality

The proof below uses the idea of marking a ball, as in [Kahn and Neiman, Observation 7, p. 7](https://arxiv.org/pdf/1001.0610#page=7). We give the full argument for the weighted form we need.

Let $B$ be any finite list of labelled balls with at most two allowed destinations each and a skip option, and a fixed finite set of bins. Each assignment has unit multiplicity, with repeated destinations counted separately. For a function $F$ of the nonnegative integer load vector write

```math
Z_B(F)=\sum_{\omega} F(x(\omega)),\qquad
S_i F(x)=F(x+e_i).
```

If $F(x)=\prod_i w_i(x_i)$ with each $w_i$ positive and log-concave on $\mathbb N_0$, then for every $i,j$, including $i=j$,

```math
Z_B(S_j S_i F)\, Z_B(F)\ \le\ Z_B(S_i F)\, Z_B(S_j F).\qquad\text{(3)}
```

In fact the proof only needs $F>0$ and $S_i F(x)=r_i(x_i)F(x)$ for positive nonincreasing sequences $r_i$.

**Proof.** Induct on the number of balls. Assume (3) for all shorter lists and all such weights. For a shorter list it also holds for the cut weight $C_k(x)=F(x){\bf1}_{x_i=k}$, where $i$ is fixed for the argument. Indeed, multiply $F(x)$ by $t^{|x_i-k|}$ with $`0<t\le1`$. The multiplier's successive ratios are first $1/t$ and then $t$, so the hypotheses continue to hold. Let $t\downarrow0$ in the finite sums. In particular, the cut is shifted along with the weight when applying $S_j$.

For any sublist $L$ define
```math
P_L(k)=Z_L(C_k),\qquad Q_L(k)=Z_L(S_j C_k).
```
Thus the second count includes a compulsory extra ball in bin $j$, including in the test for load $k$ at $i$. Write $P,Q$ for the full list. For a ball $b$ in $B$ with destinations $a,c$ put $L=B-b$. Adding $b$ acts on the weight by $1+S_a+S_c$. Applying the induction hypothesis with the cut on $L$ to $(j,a)$ and $(j,c)$ and adding the common skip term gives

```math
Q(k) P_L(k)\le Q_L(k) P(k).\qquad\text{(4)}
```

Let $D$ list the deletions $B-b$ over all choices of a destination of $b$ equal to $i$, with multiplicity. Mark one of the $k+1$ balls in bin $i$, then remove the marked ball. Its weight factor upon reinsertion is $r_i(k)$. This proves

```math
(k+1)P(k+1)=r_i(k)\sum_{L\in D}P_L(k),\qquad
(k+1)Q(k+1)\ge r_i(k)\sum_{L\in D}Q_L(k).
```

For a ball with fewer than two destinations one simply omits the missing terms in the derivation of (4). In the second marking formula we have counted marks on original balls only. Summing (4) now gives $Q(k)P(k+1)\le Q(k+1)P(k)$. These formulas also work when $B$ is empty, supplying the base case without a separate hypothesis.

If $P(k)=0$, all $P_L(k)$ are zero by the skip option, so $P(k+1)=0$ as well. Consequently
```math
Q(k)P(t)\le Q(t)P(k)\qquad (k\le t).
```
Indeed if $P(t)>0$ we may chain the adjacent comparisons of ratios. If $P(t)=0$ the left side is zero.

Write $r=r_i$. The four sums in (3), in order of appearance, are $\sum r(k)Q(k)$, $\sum P(k)$, $\sum r(k)P(k)$ and $\sum Q(k)$, all supported within $0,\ldots,|B|+1$. The right side minus the left is
```math
\sum_{k<t}(r(k)-r(t))\big[Q(t)P(k)-Q(k)P(t)\big]\ge0 .
```
This closes the induction. $\square$

**Strictness.** For $i=j$, if $r_i(0)>r_i(1)$ then (3) is strict. Indeed $P(0)>0$ by skipping, $Q(0)=0$, and $Q(1)=r_i(0)P(0)>0$. Thus the summand $(k,t)=(0,1)$ is positive.

Now let $i\ne j$ and suppose $r_i(0)>r_i(1)$, $r_j(0)>r_j(1)$ and there is a ball with destinations $i,j$. For its deletion, (4) at $k=0$ is strict. In fact the term from destination $j$ uses the self-comparison at $j$ for $C_0$ on the shorter list. This is the self-comparison for $F$ on that list with destinations $i$ disallowed, since the shifts at $j$ leave the cut at $i$ unchanged. The self-comparison just proved is strict in this system. The other terms are weak in the same direction. Since this deletion occurs in $D$ and $r_i(0)>0$, the marking comparison gives $`Q(0)P(1)<Q(1)P(0)`$. Again the $(0,1)$ summand makes (3) strict.

## Consequences for the signatures

Extend any positive log-concave row $v(0),\ldots,v(N)$ beyond $N$ by repeating its last successive ratio. For $|T|=k$ use $F(x)=\prod_i v(x_i+{\bf1}_{i\in T})$ and take the junctions as balls. For distinct $i,j$ outside $T$, the two shifts in (3) add $i$ and $j$ to $T$. Hence (2) maps a positive log-concave row to another such row $v'$ since
```math
v'(k+2)v'(k)\le v'(k+1)^2\qquad(0\le k\le N-2).
```
Positivity follows already from the all-skip term. If $v(1)^2>v(0)v(2)$, both unmarked bins have a strict first ratio drop and share a ball. Thus all these new inequalities are strict. A strictly log-concave positive base therefore propagates.

Write $\alpha=v(1)/v(0)$ and $\gamma=v(N)/v(N-1)$. Adding just $i$ outside $T$ makes $v'(k+1)/v'(k)$ a weighted average of successive ratios of $v$, with positive weights $F(x(\omega))$. Therefore all new ratios lie in $[\gamma,\alpha]$. If the first ratio drop is strict, the average is strictly inside this interval. The all-skip term uses $\alpha>\gamma$, and sending exactly one ball to $i$ and skipping the rest uses a ratio strictly below $\alpha$. In particular from the strictly log-concave base, the $\gamma_n$ strictly increase and the $\alpha_n$ strictly decrease.

Also $v(0)\gamma^k\le v(k)\le v(0)\alpha^k$ by multiplication. Formula (2) is order preserving for nonnegative inputs. For a row $a r^k$ it gives precisely
```math
a^N (1+2r)^E r^{|T|},
```
by the independent junction choices. Thus with $A(a,r)=a^N(1+2r)^E$,
```math
A(f_n,\gamma_n)\le f_{n+1}\le A(f_n,\alpha_n).
```

## Entropy

Set $H_m(a,r)=(2\log a+N\log(1+2r))/N^{m+1}$. Since $2E=N(N-1)$,
```math
H_{m+1}(A(a,r),r)=H_m(a,r).
```
The function is strictly increasing in both positive arguments. The preceding inequalities, with strictness in the second argument, imply that $L_m=H_m(f_m,\gamma_m)$ increases strictly and $U_m=H_m(f_m,\alpha_m)$ decreases strictly. Their gap is bounded by
```math
0\le U_m-L_m\le N^{-m}\log\big((1+2\alpha_1)/(1+2\gamma_1)\big).
```
They have a common limit and bracket it strictly at every $m\ge1$.

The common limit also equals the limit of $2\log f_n/N^{n+1}$ since the logarithmic correction in $H_n$ tends to zero. From $f_n\le M_n\le f_n(1+\alpha_1)^N$ we obtain the same limit after replacing $f_n$ by $M_n$. Finally $2V_n/N^{n+1}=1+N^{-n}$ tends to one. This proves the identification with $z$ and (1), subject only to the stage-one calculation below.

## A quantitative gap estimate

Fix $v=v_n$, $v'=v_{n+1}$, and abbreviate $\gamma=\gamma_n,\alpha=\alpha_n$. Choose a pattern $T$ of size $k\le N-2$ and two distinct outside bins $i,j$. Give each allocation probability proportional to $F(x(\omega))$ as above. Define $R_i=v(x_i+1)/v(x_i)$ and $R_j$ likewise. Then
```math
b:=v'(k+1)/v'(k)=\mathbb E R_i=\mathbb E R_j,\qquad
\mathbb E R_i R_j=v'(k+2)/v'(k).
```
For $c=\gamma$ or $\alpha$, the product $(R_i-c)(R_j-c)$ is nonnegative pointwise. Taking expectations gives $b^2-\mathbb E R_i R_j\le (b-c)^2$. The smaller of the two squared distances is at most $(\alpha-\gamma)^2/4$. Consequently
```math
0\le b-\frac{v'(k+2)}{v'(k+1)}
=\frac{b^2-\mathbb E R_iR_j}{b}
\le\frac{(\alpha-\gamma)^2}{4\gamma}.
```
Summing over $k=0,\ldots,N-2$ and using $\gamma_{n+1}\ge\gamma_n$ yields
```math
q_{n+1}\le q_n^2,\qquad q_n=\frac{(N-1)(\alpha_n-\gamma_n)}{4\gamma_n}.
```
The stage-one check also gives $q_1\le 1/4$, so $q_m\le (1/4)^{2^{m-1}}$. Finally
```math
U_m-L_m=N^{-m}\log\frac{1+2\alpha_m}{1+2\gamma_m}
\le N^{-m}\frac{\alpha_m-\gamma_m}{\gamma_m}
=\frac{4q_m}{dN^m},
```
using $\log(1+x)\le x$ for $x\ge0$.

## Finite start of the induction

Let $P(s)$ count perfect matchings on $s$ labelled vertices of a clique. We have $P(0)=1$, $P(1)=0$ and $P(s+2)=(s+1)P(s)$ by choosing a partner. This is $v_0(s)$, with zeros on odd indices. Log-concavity with positive entries can only be used here after one gluing.

The certificate stores the entire row $v_1$ under the key $d$ for each $2\le d\le11$. The following methods compute the row or verify it from scratch. All operations use integers. For the base we check positivity of every entry and
```math
v_1(k+1)^2 > v_1(k)v_1(k+2)\qquad(0\le k\le N-2).
```
For the rate we also test
```math
(N-1)v_1(1)v_1(N-1)\le N v_1(0)v_1(N),
```
which is equivalent to $q_1\le1/4$ by positivity. All tests pass throughout this range.

### Direct checker by eliminating cliques

Mark the covered outer corners by an indeterminate $y$. Eliminate one clique at a time, keeping a nondecreasing list of loads on the remaining cliques. A load counts the specific junctions to eliminated neighbours at which the remaining clique is required to cover its side. All other junctions to eliminated neighbours are forbidden on that side. Their identities are immaterial for local pairings, since all corners of a clique are equivalent. Permuting the remaining cliques preserves the complete system of unprocessed junctions and the total number of marked outer corners. Thus sorting the loads preserves the continuation polynomial.

Choose one remaining clique with load $p$, and let $R$ index the others. For each subset $S\subseteq R$, require the neighbours in $S$ to cover their respective junctions with the chosen clique. Increase their loads by one. At the remaining $t=|R|-|S|$ junctions the chosen clique may cover or skip. Define $C(p,0)=P(p)$ and
```math
C(p,t+1)=C(p,t)+C(p+1,t).
```
This counts local pairings with $p$ forced and $t$ optional vertices and the rest forbidden. The multiplier for the chosen clique is
```math
C(p,t)+y C(p+1,t).
```
Multiply by the continuation on the updated list and sum over all $S$. The empty list has polynomial $1$. This is exhaustive with no duplicates, since each junction has its own three disjoint choices. Starting with $N$ zeros gives
```math
B_N(y)=\sum_{k=0}^N \binom Nk v_1(k)y^k
```
by corner symmetry. The standalone checker `check.py` eliminates the smallest load and loops over all labelled subsets. It recomputes every coefficient, compares by multiplication with the binomial factor and tests every minor and the initial spread bound.

### Independent generation by tournaments

Let $\mathcal L$ be the linear functional on polynomials in $X_1,\ldots,X_N$ that takes a monomial $\prod_i X_i^{s_i}$ to $\prod_i P(s_i)$. Denote its one-variable version by $\ell$. Expanding the junction and outer factors gives exactly (2) at stage zero,
```math
B_N(y)=\mathcal L\left[\prod_{i<j}(1+X_i+X_j)\prod_i(1+yX_i)\right].
```
Twice each junction factor equals $(1+2X_i)+(1+2X_j)$. Choosing one endpoint for every pair gives a tournament, scored by the numbers $s_i$ of choices won by each vertex. Its contribution to $2^E B_N(y)$ is
```math
\prod_i(a_{s_i}+y b_{s_i}),\qquad
a_s=\ell((1+2X)^s),\qquad b_s=\ell(X(1+2X)^s).
```
The perfect-pairing recursion gives $\ell(Xg)=\ell(g')$ on monomials and hence polynomials. Consequently $a_0=1$, $b_0=0$, $b_s=2s a_{s-1}$ and $a_s=a_{s-1}+2b_{s-1}$ for $s\ge1$.

The generator `generate.py` grows tournaments one labelled vertex at a time. Among $c$ old vertices with common score $s$, choose $u$ to beat the new vertex, in $\binom cu$ ways. The others keep their scores and the new vertex gets one win for each such other vertex. The product of these multiplicities counts all extensions of every labelled tournament represented by that sorted score list. Summing the polynomial contributions and dividing coefficient $k$ by $2^E\binom Nk$ recovers the specified count. This yields the supplied certificate without the checker's clique elimination.

### Packed computation used in Lean

The formal definition in `lean/Packed.lean` uses the direct elimination identity above with the largest load eliminated. It evaluates at $y=2^{512}$. For $N\le12$, stage one has $N(N+1)/2\le78$ vertices. Each vertex can be left unmatched or specify its partner among at most $2(N-1)$ neighbours. These choices encode matchings injectively. Thus the total is bounded by $`32^{78}<2^{512}`$, and each coefficient is a base-$`2^{512}`$ digit with no carry. All intermediate arithmetic uses unbounded naturals.

For sorted loads $p_0\le\cdots\le p_{r-1}$, encode the list by setting precisely bits $p_j+j$, numbering from zero. This is injective since the bit positions increase strictly. An all-zero list of length $N$ has code $2^N-1$. Removing the largest bit at position $h$ from a list of length $r+1$ gives load $h-r$ and leaves the code of the other $r$ loads intact.

In the remaining code, a maximal run of ones represents a group of equal loads. In `visit`, $h$ is now one past the top bit of the remaining input. Its highest run is $[\ell,h)$, with $\ell$ one past the highest missing bit below $h$ or zero if none. Indeed $2^h-1-\mathrm{code}$ is the bitwise complement in those $h$ positions. Subtraction of $2^h-2^\ell$ removes this run. Put $g=h-\ell$. Choosing $s$ members of the group for $S$ has multiplicity $\binom gs$ and leaves $g-s$ more optional junctions. Sort the incremented members last in their group. Their positions move up by one. The new run has bits $[\ell,h+1)$ except for $h-s$, contributing
```math
2^{h+1}-2^\ell-2^{h-s}.
```
This includes both extremes $s=0,g$. Separate groups cannot cross since increments are at most one. The gap of at least one missing bit between original runs prevents overlap of the new bit positions. Thus addition to the output code is valid even when neighbouring loads become equal. At most $r$ groups are processed, so the recursion fuel suffices. At exhaustion the factor from `clique` is exactly the local multiplier above, evaluated at the radix, and `dp` continues on the new code. The zero-code branch with positive list length is unreachable on valid inputs.

Finally `digit` extracts the coefficient, `entry` divides by the binomial factor and `validate` verifies division by multiplication, positivity and strict minors. The additional Boolean `small` checks the initial spread. In `lean/Finite.lean` the kernel verifies both validation and equality of the computed rows with the printed certificate. See [the formalization map](lean/faithfulness.md) for the boundary of the formal proof.

These finite checks supply the base for (2)–(3). They complete the proof of the theorem. $\square$

