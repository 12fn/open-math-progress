# The limiting exponent for the path in chemical trees

## Statement and convention

Jie Zheng, [*Two Results on Extremal Chemical Trees with Maximum General Randić Index* $R_\alpha$ *for* $`\alpha<0`$](https://match.pmf.kg.ac.rs/electronic_versions/Match60/n2/match60n2_555-566.pdf#page=11), MATCH **60** (2008), 555–566, §4, p. 565, ends with the following sentence (math typeset here).

> There is a conjecture that $\tilde\alpha(n)\to\alpha_1$ when $n\to\infty$.

On p. 557 the specified $\alpha_1$ is the negative zero near $-0.747$ of
```math
Z(x)=3\cdot4^x+8^x-2^x-2\cdot6^x-12^x.
```
The threshold comes from Theorem 2.2 on p. 559 and its discussion on p. 561. We resolve the ambiguity in the open interval by proving the endpoint behavior as well.

A chemical tree is a finite simple tree of maximum degree at most four. Put
```math
R_x(T)=\sum_{ij\in E(T)}(d_i d_j)^x,\qquad
R_x(P_n)=2\cdot 2^x+(n-3)4^x\quad(n\ge3).
```
The latter formula follows from the two leaf edges and the $n-3$ remaining edges. Uniqueness throughout is up to isomorphism.

**Theorem.** For each $n\ge10$ there is a threshold $`\tilde\alpha(n)<0`$ such that, among chemical trees of order $n$, for $`x<0`$ the path

* is the unique maximizer if $x>\tilde\alpha(n)$,
* is a maximizer tied with a nonpath if $x=\tilde\alpha(n)$,
* is strictly beaten if $`x<\tilde\alpha(n)`$.

These thresholds are nondecreasing, all strictly below their limit $\beta$. The limit is the **unique negative zero** of
```math
\boxed{D(x)=4\cdot 2^x-11\cdot4^x+4\cdot6^x+2\cdot12^x+16^x.}
```
Moreover $`Z(\beta)<0`$, disproving the conjecture. In particular the two possible maximum conventions give the same limiting endpoint.

**Earlier work.** The threshold is not new. Vukičević (Discrete Appl. Math. 158 (2010) 2056–2065) determined it, and it also follows from Balister, Bollobás and Gerke (J. Graph Theory 56 (2007) 270–286). The proof below is independent of both.

## 1. Normalization and the three local quantities

Write $t=-x>0$ and set
```math
u=2^t,\quad w=(2/3)^t,\quad v=(1/2)^t,\qquad
q=u-1,\quad a=1-w,\quad b=1-v.
```
Then $`0<v<w<1<u`$ and $`0<a<b`$. The weight of a vertex of degree $d$ is $(2/d)^t$, respectively $u,1,w,v$. The product of endpoint weights is $4^t$ times the original edge contribution. Write
```math
H_T(t)=4^t(R_{-t}(T)-R_{-t}(P_n)).
```
Define
```math
\begin{aligned}
A&=q-3a+ab=u+2w+(1/3)^t-v-3,\\
B&=2q-4b+b^2=2u+2v+(1/4)^t-5,\\
C&=q-3a+a^2=u+w+(4/9)^t-3,\\
F&=2A+B=4u+4w+2(1/3)^t+(1/4)^t-11 .
\end{aligned}
```
Direct substitution gives $4^t Z(-t)=-A(t)$ and $4^t D(-t)=F(t)$.

All four functions vanish at zero. Each of $F,B,C$ is strictly convex, being a positive combination of strictly convex exponentials plus a constant. Thus $`G(s)/s<G(t)/t`$ for $`0<s<t`$ for each such $G$, by the chord from zero. For $A$, the second derivative of $u-v$ is $(\log 2)^2(u-v)>0$ on $t>0$, and the remaining nonconstant terms have positive second derivatives. The same chord inequality holds for $A$.

Here are sufficient rational bounds. Entries give strict bounds on the indicated powers multiplied by $1000$. A dash means the bound is unused.

| $t$ | direction | $2^t$ | $(2/3)^t$ | $(1/2)^t$ | $(1/3)^t$ | $(1/4)^t$ | $(4/9)^t$ |
|---|---|---:|---:|---:|---:|---:|---:|
| $3/4$ | upper | 1682 | 738 | — | 439 | 354 | — |
| $4/5$ | lower | 1741 | 722 | — | 415 | 329 | — |
| $4/5$ | upper | 1742 | 723 | 575 | — | 330 | 523 |

Each upper entry $h$ for base $i/j$ at $t=m/n$ amounts to $`1000^n i^m<h^n j^m`$, and a lower entry reverses this inequality. These small integer comparisons are also in [check.py](check.py) and [Exponent.lean](lean/Exponent.lean). The rows give
```math
F(3/4)<0,\quad F(4/5)>0,\quad B(4/5)<0,\quad C(4/5)<0.
```
By continuity and the chord inequality there is exactly one positive zero $r$ of $F$, with $`3/4<r<4/5`$. We have $`F<0`$ on $(0,r)$ and $F>0$ on $(r,\infty)$. Both $B$ and $C$ are strictly negative on $(0,4/5]$. In particular $A(r)=-B(r)/2>0$. Thus already $`Z(-r)<0`$. It remains to show that the limit really is $-r$.

## 2. A recurrence covering every chemical tree

Root the tree at a leaf. A limb consists of the edge from a parent to one child, followed by everything descended from that child. Its first vertex after the parent has zero to three children. Denote the parent's weight by $p$. Sum the normalized edge weights minus one per edge over the limb to obtain $G$. Define its excess by
```math
X(p)=G-(p-1)-q.
```
For the entire limb from the root, $p=u$ and $X(u)=H_T(t)$, since the normalized path score is $(n-1)+2q$.

For a limb with first vertex of degree $d$ let $X_i$ be the excesses of its child limbs. Then
```math
\begin{array}{c|l}
d & X(p)\\ \hline
1 &(p-1)q\\
2 &X_1(1)\\
3 &A-(p-v)a+X_1(w)+X_2(w)\\
4 &B-(p-v)b+X_1(v)+X_2(v)+X_3(v).
\end{array}\qquad\text{(1)}
```
Indeed, with first weight $z$ the incoming edge contributes $pz-1$ to $G$, and each child limb contributes $X_i(z)+(z-1)+q$. Subtract $(p-1)+q$ to get the table. Ordering children in any way has no effect. Conversely, assembling disjoint child limbs at a new vertex creates exactly the indicated degrees and no cycle. For brevity, a two, three or four means a vertex of that degree. A limb is called branched if it contains a first or descendant vertex of degree three or four. A full tree of order at least three is a nonpath exactly when its limb is branched.

## 3. Uniform strict path optimality through the limiting exponent

Fix $`0<t\le r`$ and put $L=\max(0,A)$. The key inequalities are
```math
A\le L,\qquad B+2L\le0,\qquad 0\le L<(w-v)a.\qquad\text{(2)}
```
The middle one follows from $`B<0`$ and $2A+B=F\le0$. For the last one use $`A-(w-v)a=C<0`$ and $(w-v)a>0$.

For every limb we prove simultaneously
```math
X(v)\le L,\quad X(w)\le0,\quad X(1)\le0,
\quad\text{and if branched, } X(p)<0\text{ for every }p\ge w.\qquad\text{(3)}
```
Use induction on the number of edges. For a leaf the first row of (1) suffices. Degree two just passes on the child value at $1$, including strictness if branched. For degree three the child terms sum to at most zero. At $p=v$ the result is at most $A\le L$. At $p\ge w$ it is at most $`A-(w-v)a<0`$. For degree four the child terms sum to at most $3L$. At $p=v$ this gives $B+3L\le L$. At $p\ge w$ the bound is $`L-(w-v)b<0`$ by (2) and $b>a$. This proves (3). At the root $p=u>w$, so **every nonpath loses strictly**, even at $t=r$.

## 4. A family giving the matching limit

Let an arm be a limb consisting of a two followed by a leaf. Its excess is zero by (1). A fork is a three with two arms, including its incoming edge. It has five vertices besides the parent and excess $A$ when the parent is a four.

Start with a fork and iterate the following operation $j$ times. Make a four the new first vertex, with the old limb and two fresh forks as children. At parent weight $v$, the excess increases by $B+2A=F$ and the size increases by $11$. For $j\ge1$ the first vertex is a four. Attach this limb to a two whose other neighbor is the root leaf. Changing the incoming parent weight from $v$ to $1$ subtracts $b^2$ in (1). The extra two passes this value to the root. Insert $m\ge0$ further twos between the root leaf and the first four without changing the excess. This gives
```math
n=7+11j+m,\qquad H_T(t)=jF(t)+A(t)-b^2.\qquad\text{(4)}
```
For each fixed $t>r$ we have $F(t)>0$, so choose a positive integer $j$ making (4) positive. Varying $m$ proves strict defeat of the path at **every sufficiently large order** for that $t$.

As a concrete check, $j=10,m=0$ gives $n=117$. The counts of edges of degree product $2,6,8,12,16$ are $43,42,1,21,9$ respectively. In fact the ten fours form a chain, with one arm and 21 forks attached. At $t=4/5$, lower bounds for $10^4$ times the corresponding normalized weights are $17411,7229,5743,4152,3298$ by raising to the fifth power. Consequently
```math
10^4 H_T(4/5)>
41\cdot17411+42\cdot7229+5743+21\cdot4152+9\cdot3298-114\cdot10000>0.
```
[check_example.py](check_example.py) verifies the strict win directly from [the edge list](certificates/tree117.txt), checking simplicity, connectivity, edge count and degrees. For each product $p$ it finds $k$ with $`k^5p^4\le S^5<(k+1)^5p^4`$ for $S=10^{12}$. It uses the lower bounds $k/S$ on the tree and upper bounds $(k+1)/S$ on the path, with no use of (4).

## 5. The first tie and the entire finite-order interval

For fixed $n\ge10$ let $s_n$ be the infimum of $t>0$ for which some nonpath has $H_T(t)\ge0$. This set is nonempty. Join two threes by an edge and give each two arms. The resulting ten-vertex tree has
```math
H_T(t)=2u+4w+(4/9)^t-7,\qquad H_T(1)=1/9.
```
Subdividing a leaf edge adjacent to a two adds a normalized weight of one to both scores, so this witness works for all $n\ge10$. By continuity $`s_n<1`$. By §3 the set defining $s_n$ is unchanged if restricted to $[r,\infty)$. It is closed there as a finite union of closed sets, hence contains its infimum. Strictness at $r$ gives $s_n>r$. At $s_n$ some nonpath ties and none wins strictly, since a strict win persists just to the left. Below $s_n$ all nonpaths lose.

To exclude a later return we need to control the negative path term $-2u$. Denote by $M$ the number of edges of types $1$–$`2`$ in a tree or limb, counting the incoming edge of a limb. We prove that for $`0<t<1`$ any nonpath with $H_T(t)\ge0$ has $M>2$.

Set $\lambda=qa>0$. The chord inequality for each single exponential between $0$ and $1$ gives
```math
uw=(4/3)^t<1+t/3,\quad w<1-t/3,\quad v<1-t/2.
```
Thus $`qw=uw-w<2a`$, and also $`qw<a+t/3<5b/3`$. Since $`b<1/2`$ this yields
```math
A-\lambda=qw-3a+ab<0,\qquad
B-2\lambda=2qw-4b+b^2<0.\qquad\text{(5)}
```
For a limb with parent weight $`p\in\{1,w,v\}`$, induction in (1) now gives
```math
X(p)\le (M-1)\lambda,\quad\text{strictly if branched}.\qquad\text{(6)}
```
For a leaf and $p=1$, $M=1$ and $X=0$. For the other two parent weights $M=0$ and $X\le-aq$. A two passes on the inequality with $M$ unchanged. For a three or four the incoming edge adds nothing to $M$, so the children contribute at most $(M-2)\lambda$ or $(M-3)\lambda$. Add at most $A$ or $B$, respectively, and use (5).

For the full nonpath the parent is the root leaf. If the next vertex is a two, that edge adds one to $M$ and the child is branched, giving $`H_T<(M-2)\lambda`$. If the next vertex is a three or four, the same child estimates as above apply and the subtraction in (1) is now at least $(u-1)a=\lambda$. Again $`H_T<(M-2)\lambda`$, proving the assertion.

In particular any nonpath tying at $s_n$ has $M>2$. For that tree
```math
H_T(t)=(M-2)2^t+\sum_{ij:\ d_i d_j\ne2}(4/(d_i d_j))^t-(n-3),
```
where the sum runs over edges. This function is strictly convex because the first coefficient is positive and all remaining exponential terms are convex. It vanishes at $0$ and at $s_n$, so is strictly positive for every $t>s_n$. This proves the asserted classification with $\tilde\alpha(n)=-s_n$.

Finally, subdividing a leaf edge of a tying nonpath by one new two cannot lower its excess. In (1) this replaces $X(u)$ by $X(1)$ at the old first vertex, which has degree at least two. It preserves branching. Thus $s_{n+1}\le s_n$. By §3 and §4, for each $t>r$ we have $`r<s_n\le t`$ for all sufficiently large $n$. Hence $s_n\to r$, and $\beta=-r$ as claimed. $\square$

## 6. Independent numerical enclosures

The rational endpoints below are exact, with strict inequalities.
```math
\begin{aligned}
-0.792629739681396491&<\beta<-0.792629739681396490,\\
-0.747061901846804972&<\alpha_1<-0.747061901846804971.
\end{aligned}
```
These refinements play no role in the limiting proof. To verify them, [check.py](check.py) takes each decimal $t=m/n$ and six integers from [powers.txt](certificates/powers.txt) in the column order of §1. For base $c=i/j$, an integer $y$ certifies $`y/S<c^t<(y+1)/S`$ with $S=10^{27}$. Here is why the test stays small even for $n=10^{18}$.

For either candidate endpoint $z/S$, process the bits of $n$ from the left. With prefix $k$, enclose
```math
Q_k=(z/S)^k/c^{\lfloor km/n\rfloor}
```
between integer multiples of $1/P$ with $P=10^{85}$. Start with $Q_0=1$. Appending bit $d$ gives
```math
Q_{2k+d}=Q_k^2(z/S)^d(j/i)^e,\qquad
e=\lfloor(2k+d)m/n\rfloor-2\lfloor km/n\rfloor .
```
All factors are nonnegative. Rounding the lower bound down and the upper bound up after each step preserves inclusion by induction. At the final prefix $n$, an upper bound below one for $z=y$ and a lower bound above one for $z=y+1$ prove the two comparisons by monotonicity of the $`n`$th power. The checker then evaluates linear forms with outward bounds, using upper endpoints for negative coefficients in lower estimates. The two consecutive positive endpoints for each of $F,A$ have signs $-,+$ in increasing $t$ order. The chord inequalities in §1 prove uniqueness, and the original signs of the exponents reverse the endpoints. The generator's decimal arithmetic is never trusted.
