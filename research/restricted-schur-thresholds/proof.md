# The two-colour thresholds for restricted generalized Schur numbers

## Statement

The source is Collier Gaiser, [*Restricted generalized Schur numbers*, arXiv:2608.08789v1, p. 12](https://arxiv.org/pdf/2608.08789v1#page=12). In the notation of that version the question reads

> **Open Question 6.4.** Let $\ell\geq 3$. What is the smallest $K\in\mathbb N$ such that
> $$S_2(k;\ell)=k^2+\left[\frac{(\ell+1)(\ell-2)}{2}+2\right]k+\ell(\ell-2)$$
> for all $k\geq K$? What about $S_2(k;\tilde\ell)$?

Write $[n]=\{1,\ldots,n\}$. We colour $[n]$ red and blue, allowing either class to be empty. We want $k$ positive summands and their sum, all in one colour class. We require exactly $\ell$ distinct summand values, or in the relaxed version at least $\ell$. The sum exceeds every summand. Thus the total number $c(S)$ of different values is respectively $\ell+1$ or at least $\ell+1$. The latter agrees with the introduction on p. 2 and the indexing of Corollary 6.3. The definition printed on p. 12 instead has $c(S)\ge\ell$. We give the answer to that reading as well.

Set
$$
 C_t=\binom t2,\quad C=C_\ell,\quad m=k-\ell,\quad A=k+C,\quad D=A-\ell=C+m,
 \quad N=kA+C+D.
$$
Here $N$ is the displayed polynomial in the question. Thresholds are taken in the domain $k\ge\ell$.

**Theorem.** For both summand conventions the first threshold is
$$
\boxed{K(\ell)=\ell+\min\{m\in\mathbb Z_{\ge0}:\ (m\ge1\text{ or }\ell\le4)
  \ \text{and}\ F_s(m)\le0\ \text{for every }1\le s<\ell\},}
$$
where, with $k=\ell+m$,
$$F_s(m)=-(k-1)s^2+((\ell-1)k-C-\ell+1)s-mA-C.$$
For every admissible $k<K(\ell)$ both numbers strictly exceed $N$. For every $k\ge K(\ell)$ both equal $N$.

This is an explicit integer formula. Equivalently put $a_s=\ell+C-s(\ell-1-s)>0$ and $b_s=F_s(0)$. Take the maximum of $\mathbf 1_{\ell\ge5}$ and
$$
 \left\lceil\frac{\sqrt{a_s^2+4\max(b_s,0)}-a_s}{2}\right\rceil
 \qquad (1\le s<\ell)
$$
and add $\ell$. Indeed $F_s(m)=b_s-a_s m-m^2$, with $s(\ell-1-s)\le (\ell-1)^2/4$. This proves monotonicity and finiteness. For $\ell=3,4$, $b_s=-(\ell-1)s^2+(\ell-1)(\ell-2)s/2-C<0$ throughout. 

## Existence and lower bounds

For completeness, existence even below the threshold follows from the finite van der Waerden theorem. Set $M=(A+1)^{\ell-1}$. Take the original interval long enough to guarantee a monochromatic progression $a,a+d,\ldots,a+kMd$ with $d>0$, say red. For each $0\le i\le\ell-2$ the set $(A+1)^i d\cdot[A]$ must have a red member if we are avoiding solutions. Indeed, an all-blue dilate of $[A]$ gives the dilated blue solution from $[\ell]$ and $m$ extra ones with sum $A$. The dilates are disjoint since $A(A+1)^i<(A+1)^{i+1}$. The chosen $\ell-1$ red terms are then distinct multiples of $d$ at most $Md$. With $m$ extra copies of the first, their sum is $qd$ for some $q\le(k-1)M$. Adjoining $a+Md$ as the last summand gives the red sum $a+(M+q)d$ in the progression, a contradiction.

If $k$ summands have at least $\ell$ different values and are at least $u$, their sum is at least $ku+C$. The analogous upper bound when all are at most $v$ is $kv-C$. Both follow by setting aside $\ell$ different terms. Removing one term leaves at least $\ell-1$ different values.

First use the colouring of §3 of the paper. On $[N-1]$ colour $[A-1]$ and $[kA+C,N-1]$ red and the rest blue. Blue sums are at least $kA+C$. Red sums using only the lower block are at least $A$ and at most $k(A-1)$, hence blue. A red sum using the upper block is at least $kA+C+(k-1)+C_{\ell-1}=N$. This proves the common lower bound $N$.

For $1\le s<\ell$ put $j=\ell-s$, $X_s=A+ks$, and
$$
 Y_s=jX_s+\tbinom{s+1}2+m+C_j.
$$
Direct expansion gives $Y_s-N=F_s(m)$. If $Y_s>N$, colour $[s]$ and $[X_s,N]$ blue and the intervening interval red. Any red sum is at least $k(s+1)+C=X_s$. Any blue sum is at least $Y_s$ by taking the $\ell$ least available distinct values and $m$ extra ones as a lower bound. This rules out equality even in the relaxed case.

For $k=\ell\ge5$, use $s=1$ and recolour everything from $Y_1$ onwards red. In fact $N-Y_1=2\ell-2<D$, and $Y_1-[\ell(X_1-1)-C]=(\ell-1)(\ell-4)/2>0$. Thus low red sums land in $[X_1,Y_1-1]$, high red sums exceed $N$ by the remaining-summands bound, and blue sums are at least $Y_1$. This handles the extra diagonal exception.

## Two tools for the upper bound

Assume a colouring of $[N]$ avoids exact solutions. A **red step** $d$ is a sum of $k-1$ red terms using exactly $\ell-1$ values. Whenever $x$ is red and larger than the values used, $x+d$ must be blue if in range. Use the analogous convention for blue.

**Period lemma.** Let $d,d+q$ be red steps and $e$ a blue step, all using values below $u$. Then $P=d+e$ and $P+q$ are periods on $[u,N]$ in the sense that two numbers in this interval at either distance have the same colour. Indeed from red apply the red and then blue step, and from blue apply them in reverse order. Hence $x$ and $x+q$ agree for $u\le x\le N-P-q$, by comparing both to $x+P+q$.

For $q=1$ we conclude
$$N< u+2d+e.\tag{1}$$
Otherwise $[u,u+d]$ is constant. If red it contradicts step $d$. If blue its translate by $e$ is red and gives the same contradiction.

For $q=2$ with $e$ even we have
$$N< u+d+e+\max(d,e)+1.\tag{2}$$
Otherwise the interval from $u$ through $N-P$ is constant on each parity class. A blue among $u,u+1$ contradicts the even blue step. If both are red the interval is red and contradicts $d$.

**Dense interval lemma.** In $[1,M]$ suppose at most $h$ values are missing. For $k=\ell+m$, $\ell\ge4$, $m\ge0$, and
$$2M\ge 4(h+\ell-2)+5+h,$$
every integer in
$$[k(h+1)+C,\ k(M-h)-C]$$
is a $k$-term sum of available numbers with exactly $\ell$ distinct values.

Reserve two slots. For the other $k-2$ use a moving block of $p=\ell-2$ consecutive entries in the increasing list of available numbers, with $m$ extra copies of one entry. There are at least $p$ entries by the hypothesis. Start at the first block with extras on the first entry. Slide the block forward by one index by moving the rightmost entry to its successor, then the next from the right to its successor, and so on. Before moving the leftmost entry, transfer all extras one by one from it to the updated second entry. After moving it, transfer them back to the new first entry. At the last block transfer them along the block to its last entry, one copy and one index at a time. Throughout there are exactly $p$ distinct values in these slots. A single move changes their sum by at most $h+2$, since indices at distance at most two are involved. Monotonicity is unnecessary.

For each such partial sum, forbid the missing and already used values, at most $r=h+p$ in total. Every integer from $2r+3$ through $2M-2r-1$ has at least $r+1$ disjoint pairs of distinct elements of $[M]$ summing to it. Up to $M+1$ the count is $\lfloor(t-1)/2\rfloor$ at sum $t$, and above that reflect the interval. Some pair therefore works. The resulting intervals of total sums meet or are adjacent at successive moves since their span is $2M-4r-4\ge h+1$. The first left endpoint is at most
$$p(h+1)+C_p+m(h+1)+2r+3=k(h+1)+C,$$
and the last right endpoint satisfies the reflected bound. This proves the lemma. Translating the original interval by $a$ translates the covered sums by $ka$.

## The forcing argument

Suppose $m\ge1$ and $Y_s\le N$ for every $1\le s<\ell$. We prove the upper bound when $\ell\ge7$ or $m\ge4$. The other cases are handled below. Work in an avoiding colouring. Stop at the first occurrence of $\ell$ members of either colour, say red. Write these in order as $r_1,\ldots,r_\ell$, with $r_\ell=\ell+s\le2\ell-1$. Denote the blues in increasing order by $b_i$. Put
$$
 X=\sum_{i=1}^\ell r_i+m r_1,\qquad d_0=X-r_\ell.
$$
Here $d_0$ is a red step. If there are adjacent reds in this list we have consecutive red steps $d,d+1$ with $d\le X-1$. Indeed for the first two adjacent use $d_0$ and change one extra copy to $r_2$. For an adjacent pair not involving $r_1$, omit one or the other from the sum defining $X$.

Whenever there are $\ell-1$ blues define the blue step $e=\sum_{i<\ell} b_i+m b_1$. If there is another blue put
$$
 T=b_\ell,\quad Y=e+T.
$$
Thus $Y$ is a blue sum. When $b_{\ell-1}>r_\ell$ and we have consecutive steps, take $u=b_{\ell-1}+1\le T$ in (1) to obtain
$$Y>N-2d.\tag{3}$$

### A pure start, $s=0$

In this case $d=d_0=D$. The interval $[A,A+\ell-1]$ is blue by using $[\ell]$ and varying one extra copy. If $b_1\le2\ell$, then $b_1<A$, and using it and the first $\ell-1$ of that interval gives
$$Y\le (m+1)2\ell+(\ell-1)A+C_{\ell-1}\le N-2D.$$
The slack in the last inequality is $(m+1)(A-2\ell)-C_{\ell-1}-m$, which is $C-\ell$ at $m=1$ and increases thereafter. This contradicts (3).

Otherwise $[2\ell]$ is red. Using $[\ell-1]$, the last value $\ell+i$ for $0\le i\le\ell$, and one extra copy varying over $[\ell-1]$ with all other extras ones, forces $[A,A+2\ell-2]$ blue. From these blues, offsets $0,\ldots,\ell-1$ from $A$ with $m$ extra zero offsets force $kA+C$ red. Offsets $1,2,3$ together with $2i$ for $3\le i\le\ell-1$ have sum $2C$. With $m$ extra offsets of one they force $N$ red. This contradicts red step $D$ from $kA+C$.

### A mixed start, $s\ge1$

Write $j=\ell-s$ and $H=X_s-1$. We have $r_i\le s+i$, so $X\le X_s$. All candidate values below are in range since $X_s+j-1\le A+k(\ell-1)+\ell-1\le N$.

First, if $j=1$ then $b_{\ell-1}<2\ell-1=r_\ell$, so use $u=2\ell$. Put
$$B=\sum_{i=\ell}^{\ell+s-1}i+m\ell.$$
We have $e\le B\le H$ since $b_1\le\ell$ and the first $s$ blues are below $\ell+s$. For the second inequality, substituting $s=\ell-1$ gives $H-B=2\ell-2$. With an adjacent red pair use (1). Without one, the reds must be the odds through $2\ell-1$. Omitting 3 or 5 from $X$ gives steps at distance two, the smaller at most $H$, and $e$ is even. Apply (2). Either way
$$N<2H+B+2\ell+1,$$
contradicting the arithmetic bounds below.

Now let $j\ge2$. The reds have an adjacent pair because $\ell+s\le2\ell-2$, and $b_{\ell-1}>r_\ell$ once there are enough blues. For each $0\le i<j$, either $r_\ell+i$ is blue or $X+i$ is blue by step $d_0$. These choices give $j$ different blues above the first $s$, since $X\ge A>2\ell-1$. Consequently $T$ exists and
$$
 Y\le \sum_{i=1}^s b_i+m b_1+jX+C_j\le Y_s\le N.\tag{4}
$$
Indeed let $a=\sum_{i=1}^s (b_i-i)\ge0$. Subtracting the missing blues from the sum through $\ell+s$ gives $X_s-X=a+m(s+1-r_1)$. If $b_1=1$ the second inequality follows immediately. Otherwise $r_1=1$ and $js=s(\ell-s)\ge\ell-1\ge b_1-1$, which suffices too.

For $\ell=3$ we now have $s=1$, $m\ge4$, and $N-2H-Y_1=(k-6)(k+1)\ge0$, contrary to (3). Suppose then $\ell\ge4$. With $B$ as above set
$$L=N-2H+1,\qquad V=L-B+C_j,\qquad h=j-1.$$
By (3) and the upper bound on the last $j$ blue values in terms of $T$,
$$
 L\le Y\le B+jT-C_j,\qquad jT\ge V.
$$
The interval $[\ell+s+1,T-1]$ has exactly $h$ holes in red. With $M=T-1-\ell-s$ the arithmetic below gives
$$
 2M\ge 4(h+\ell-2)+5+h,\qquad
 2k\ell+C\le L,\qquad B+jT-C_j\le k(T-j)-C.
$$
The dense interval lemma, translated by $\ell+s$, thus gives a red representation of $Y$. By (4) we have representations of both colours in range, a contradiction.

## Arithmetic details

Here is a reproducible polynomial positivity calculation, including a short way to check the signs by hand. All polynomials below are doubled to remove denominators. For $j=1$ use
$$Q=2(N-2H-B-2\ell-1).$$
For $j\ge2$, $\ell\ge4$ use
$$
\begin{aligned}
 Q_1&=2V-j[2(1+\ell+s)+4(h+\ell-2)+5+h],\\
 Q_2&=2(L-2k\ell-C),\\
 Q_3&=2[(k-j)V-j(kj+C-C_j+B)].
\end{aligned}
$$
Nonnegativity suffices by $jT\ge V$ and $k-j>0$. Substitute $s=s_0+x$, $m=m_0+z$ and, unless $j=1$ is fixed, $j=j_0+y$, always taking $\ell=s+j$. The following origins cover the required ranges. For $\ell\ge7$ take an origin of sum $s_0+j_0=7$ below the given pair. For $m\ge4$ use the last three rows.

Each entry gives (constant, coefficient of $x$, coefficient of $y$), using the first column of results for $Q$ when $j=1$.

| $(s_0,j_0,m_0)$ | $Q_1$ or $Q$ | $Q_2$ | $Q_3$ |
|---|---|---|---|
|1,6,1|2,71,43|142,65,97|4,384,14|
|2,5,1|27,71,49|110,61,93|326,455,181|
|3,4,1|46,71,55|78,57,89|552,514,336|
|4,3,1|59,71,61|46,53,85|682,561,479|
|5,2,1|66,71,67|14,49,81|716,596,610|
|6,1,1|88,75,0| | |
|1,3,4|35,17,19|34,5,37|418,249,239|
|2,2,4|30,17,25|2,1,33|380,224,310|
|2,1,4|16,4,0| | |

For all other coefficients it suffices to expand once at $(1,2,1)$ for $Q_i$ and $(2,1,1)$ for $Q$. Substituting directly, the negative terms are respectively
$$-26-9x-13y,\quad -22-15x,\quad -20-4x-2y,\quad -20-5x.$$
Translating by nonnegative amounts can thus only leave possible negative terms in the three positions tabulated above. All coefficients are nonnegative, as required.

For an independent exact check, `cert/polynomials.json` gives the complete polynomials at the nine origins and the two origins used for the sign shortcut in the form $[i,r,t,c]$ for $cx^iy^rz^t$. The checker tests the signs and verifies each expansion against the defining expression at every point of $\{0,1,2,3,4\}^3$. Both sides have degree at most four in each variable. The difference is identically zero by the univariate root bound applied successively in each variable. Thus the finite identity check proves the bounds on the whole indicated domain.

## Finite cases

The following cases have an exact solution in every colouring of $[N]$.

| $\ell$ | $k$ |
|---|---|
|3|3,4,5,6|
|4|4,5,6,7|
|5|6,7,8|
|6|7,8,9|

The proof consists of the trees in `cert/ℓ-k.json` (with decimal parameter values), checked by `python3 check.py`. Here is the full inference rule. Label the colour of 1 by 0, the other by 1. At $[2,x,P,Q]$ split on an unassigned $x\in[N]$ and prove impossibility recursively by $P,Q$ in order. At $[b,x_1,\ldots,x_k,P]$ all $x_i$ must have known colour $b\in\{0,1\}$, with exactly $\ell$ distinct values. Their sum must be in range and unassigned, and $P$ proceeds with that sum assigned $1-b$. The same node without $P$ ends a branch when the sum is already coloured $b$. Induction on the tree excludes every avoiding extension. No search or completeness assumption on a list of potential sums is needed. The independent checker enforces these rules at every node. See `mutate.py` for negative tests.

Combining the finite and general cases gives an exact solution at $N$ whenever the stated criterion holds. The same solution qualifies for the relaxed version. The colouring of $[N-1]$ proves minimality in both variants. When the criterion fails we gave colourings of $[N]$ avoiding even the relaxed solutions. Strict decrease of each $F_s$ now proves the claimed first thresholds.

## Literal indexing on p. 12

With $c(S)\ge\ell$ the requested threshold does **not** exist. This convention allows exactly $\ell-1$ distinct summands. For $\ell\ge4$ apply the theorem at $\ell-1$. For $\ell=3$ use Gaiser's Theorem 1.1 for two distinct summands, proved separately in §4. In both cases the corresponding upper bound for all sufficiently large $k$ is the polynomial at $\ell-1$, strictly smaller than the one asked for, since the difference is $(\ell-1)k+2\ell-3$.

Here are details of the two-distinct-summand bound used in the last paragraph, following [Gaiser, §4](https://arxiv.org/pdf/2608.08789v1#page=6). For $k\ge3$ work on $[k^2+2k]$ in an avoiding colouring with 1 red. For like-coloured distinct $u,v$ the numbers $[u,v]=(k-1)u+v$ and $[u,v]_2=(k-2)u+2v$ must have the other colour when in range. In this paragraph only, brackets on two entries denote these sums.

* If 2 is red then $[1,2]=k+1$ and $[1,2]_2=k+2$ are blue, hence $[k+1,k+2]=k^2+k+1$ is red, forcing $[1,k^2+k+1]=k^2+2k$ blue. If 3 is red, $[2,3]=2k+1$ is blue. If 3 is blue, $[3,k+2]=4k-1$ is red so $2k+1$ is blue again since $[2,2k+1]=4k-1$. Now $[k+1,2k+1]=k^2+2k$ contradicts avoidance.
* If 2 and 3 are blue then $[2,3]=2k+1$ and $[3,2]=3k-1$ are red. Hence $[1,2k+1]=3k$ and $[1,3k-1]=4k-2$ are blue. Then $[2,3k]=5k-2$ is red, forcing $2k$ blue by $[1,2k]_2=5k-2$. This contradicts $[2,2k]=4k-2$.
* If 2 is blue and 3 red then $[1,3]=k+2$ is blue, $[2,k+2]=3k$ is red, $[1,3k]=4k-1$ is blue and $[2,4k-1]=6k-3$ is red. This contradicts $[3,3k]=6k-3$.

All pairs used are distinct for $k\ge3$, and $6k-3\le k^2+2k$ since $(k-1)(k-3)\ge0$.
