# Effective sharp constants for independent offers in fixed order

## 1. Statement and conventions

Fix an integer $k\ge1$. A list consists of finitely many independent, nonnegative, integrable real rewards $X_i$, in chronological order. The ordered laws are known. On observing $X_i$ the player may take it irrevocably if a place remains. Let $V$ denote the optimum expected sum for $k$ places and $P$ the expected sum of the largest $k$ realizations padded with zeros. Restrict ratios to $P>0$. Write $r_k$ for the infimum of $V/P$ over lists, $r_{k,h}$ when the length is at most $h$, and $r_{k,h,s}$ with at most $s$ support points per law as well. Taking the worst fixed permutation of each multiset of laws gives the same infima. The player knows that permutation. We do not consider an order chosen in response to the draws.

**Theorem.** For rational $0<\epsilon\le1$ define
\[
 m=\min\{d\in\mathbb N:2^{-d}\le\epsilon/8\},\quad
 R=2(k+m),\quad \delta=\epsilon/4,\quad
 B=\lfloor 2R/\delta\rfloor+1,\quad s_* = \max(k,2).
\]
Then
\[
 r_{k,h,s_*}=r_{k,h}\quad(h\ge1),\qquad
 0\le r_{k,B,s_*}-r_k\le 3\epsilon/8.                       \tag{1}
\]
In particular, for the natural logarithm, $L=\lceil8(k+\log(8/\epsilon))\rceil$ and $H=\lceil32L/\epsilon\rceil+2$ as in [the target](TARGET.md),
\[
                 0\le r_{k,H,k+2}-r_k\le\epsilon .
\]
There is a terminating algorithm using rational arithmetic alone for an enclosure of width at most $\epsilon$ with a finite rational list realizing its upper endpoint. The list has at most $B$ offers with at most $s_*$ values each. No complexity guarantee is intended.

Two ingredients are independent. Section 2 shortens every list, controlling losses to the realized prophet. Sections 3–4 give a compact formula at **each** fixed horizon. Excess above the one-place continuation values becomes a single rare terminal prize. The remaining offers randomize among current marginal values. Section 5 rounds only their probabilities. The last rare prize is familiar from [Jiang, Ma and Zhang, Proposition 1](https://arxiv.org/abs/2107.02058) and the supplied [Bernoulli formula, §4](base/proof.md). The key identity here is (6), which applies before any restriction on the laws.

For any suffix let $v_j$ be the optimum for $j$ places, $v_0=0$, with $a_j=v_j-v_{j-1}$ for $1\le j\le k$. Prepending an independent $X$ gives
\[
 v'_j=\mathbb E\max\{v_j,X+v_{j-1}\}=v_j+\mathbb E(X-a_j)^+,
 \quad
 a'_j=\mathbb E\min\{a_{j-1},\max(a_j,X)\},\quad a_0=+\infty. \tag{2}
\]
Indeed, after any past and present observation the suffix remains independent, and induction bounds either action and attains the better one by a measurable threshold decision. Independent private randomization cannot improve the bound. The marginal formula follows by subtraction, starting with zero marginals at the empty suffix. The clamp preserves weakly decreasing nonnegative marginals (each new marginal is between the corresponding old one and its predecessor). All expectations are finite by the bound by the sum of all rewards. The max formula is monotone in both continuation values and the observation. Always $0\le V\le P$. Both functionals scale linearly under common positive rescaling.

## 2. A uniform reduction of length

### Cutting the low values

If $\sum_i\Pr(X_i>0)\le R$, use $Y_i=X_i$. Otherwise take the finite measure $\nu$ on $(0,\infty)$ given by summing the laws there. There exists $t>0$ with
\[
                \nu((t,\infty))\le R\le\nu([t,\infty)).
\]
Indeed take the infimum of the positive $u$ with $\nu((u,\infty))\le R$. The tail tends to zero at infinity and to a number greater than $R$ at zero. Right continuity and the left limit give the two inequalities. Keep every value above $t$, discard every value below, and on equality keep with probability $(R-\nu((t,\infty)))/\nu(\{t\})$ using independent coins (take zero for a zero denominator). Replace discards by zero. The $Y_i$ remain independent, $0\le Y_i\le X_i$, and in this case $N=\#\{i:Y_i>0\}$ has mean $R$. In both cases the new online value $V_Y\le V$ by (2).

In either case write $p_i=\Pr(Y_i>0)$. When cutting, put $q=\Pr(N<k)$. Independence and $1-x\le e^{-x}$ give
\[
 q\le 2^{k-1}\mathbb E 2^{-N}
 =2^{k-1}\prod_i(1-p_i/2)
 \le 2^{k-1}e^{-R/2}\le2^{-m-1}\le\epsilon/16.
\]
On $N\ge k$ the prophet loses nothing, even if some discarded observations equal $t$. On $N<k$ the loss is at most $kt$, from at most $k$ discarded values. As $P\ge kt(1-q)$, the relative loss is at most $q/(1-q)\le \epsilon/8$. Including the case without cutting, we have
\[
 \sum_i p_i\le R,\qquad P_Y\ge(1-\epsilon/8)P.             \tag{3}
\]

### Keeping only the first positive per block

Each $p_i>\delta$ forms a singleton. Within every remaining consecutive run greedily take maximal consecutive blocks from the left of total mass at most $\delta$ each, including any zeros possible. Neighboring blocks have combined mass greater than $\delta$, either by maximality or by a heavy singleton. If there are $b\ge2$ blocks, sum this inequality over the $b-1$ adjacent pairs to get $(b-1)\delta<2R$. Thus $b\le B$, also clear for one block.

Let $Z$ be the list giving the first strictly positive value from each block, or zero if none. Its entries are independent by disjointness and integrable. A policy for $Z$ can be played on $Y$. Act at the first positive as the policy would on the corresponding entry, ignore the remainder of that block, and on an all-zero block process the zero at its last position. Decisions do not require knowing at a positive observation whether further positives will occur. This gives $V_Z\le V_Y$.

Break ties by earlier index and let $C_i$ be $Y_i$ times the indicator that $i$ is among the first $k$ in this ranking. Thus $\sum_i C_i$ is the realized prophet sum. For an earlier $j$ in the same block fix **all** values other than $Y_j$. As a function of $Y_j\ge0$, $C_i$ is nonnegative and nonincreasing. Writing $C_i(0)$ for its value with that competitor zeroed, independence gives
\[
 \mathbb E[C_i\mathbf1_{Y_j=0}]=(1-p_j)\mathbb E[C_i(0)]
 \ge(1-p_j)\mathbb E C_i .
\]
Consequently the expected contribution lost from $i$ due to any earlier positive is at most $\sum_{j<i\text{ in block}}p_j\mathbb E C_i\le\delta\mathbb E C_i$ by a union bound. Indeed $\mathbb E[C_i\mathbf1_{Y_j>0}]\le p_j\mathbb E C_i$ by subtraction. The sum is empty for heavy singletons. All surviving positive selected entries belong to different blocks and remain feasible for the new prophet. Thus $P_Z\ge(1-\delta)P_Y$.

In particular $P_Z>0$. Since $V_Z\le P_Z$ and the coupled realized sum for $Z$ never exceeds the original one,
\[
 \frac{V_Z}{P_Z}-\frac VP
 = \frac{V_Z}{P_Z}\frac{P-P_Z}{P}+\frac{V_Z-V}{P}
 \le\frac{P-P_Z}{P}\le\epsilon/8+\delta=3\epsilon/8 .        \tag{4}
\]
The compressed list is admissible for $r_{k,B}$, so $r_{k,B}-3\epsilon/8$ lower bounds every original ratio. The other direction follows by inclusion. Since $\log 2\ge1/2$ (integrate $1/x$ on $[1,2]$), $m\le 1+2\log(8/\epsilon)$, so $R\le L$ and $B\le H$. The integer construction never needs a decision about rounding a real logarithm.

## 3. Moving all excess to one final offer

Fix $h\ge1$. Pad a shorter list with zeros to length $h$. Use $v_{i,j}$ for the value with $j$ places starting at $i$ and $v_{h+1,j}=0$. Divide all offers by $v_{1,1}>0$ and henceforth use normalized values. Positivity follows since some $X_i$ has positive mean and can be taken alone. Put
\[
 u_i=v_{i,1},\qquad e_i=\mathbb E(X_i-u_{i+1})^+=u_i-u_{i+1},
 \qquad W_i=\min(X_i,u_{i+1}).
\]
Here $1=u_1\ge\dots\ge u_{h+1}=0$, $\sum e_i=1$, $W_h=0$ and all the $W_i$ lie in $[0,1]$. For any list $U$ write $P_j(U)$ for its prophet expectation with $j$ places, $P_0(U)=0$. Dropping $W_h$, write $W=(W_1,\ldots,W_{h-1})$. Evaluate the capped list, including its last zero, on the indices selected by the original prophet on each outcome. This shows that the original top sum exceeds the capped one by at most the sum of the excesses. Hence
\[
                     P\le1+P_k(W).                           \tag{5}
\]

Replace the last position by an independent offer $T_J$ paying $J$ with probability $1/J$, zero otherwise, $J\ge1$. The one-place and all higher positive-capacity values for $T_J$ alone equal 1. In the list $(W,T_J)$, for $1\le i\le h$ and $1\le j\le k$,
\[
             \widetilde v_{i,j}=v_{i,j}+1-u_i.               \tag{6}
\]
At $i=h$ this says $1=\mathbb E X_h+1-u_h$. In a backwards step, the one-place value stays 1 since $W_i\le1$. For $j\ge2$ both continuation values in the max receive the common shift $1-u_{i+1}$. The original threshold $v_{i+1,j}-v_{i+1,j-1}$ is at most $u_{i+1}$ by (2). Capping at $u_{i+1}$ therefore decreases the expected max by **exactly** $e_i$. The net shift is $1-u_i$, proving (6). In particular all initial values agree exactly. This computation handles unbounded tails with finite first moments. Merely truncating at a fixed finite amount without compensating the excess would lack a uniform relative bound.

For any list $U$ of independent ordinary offers in $[0,1]$ independent of $T_J$,
\[
 P_k(U,T_J)=1+P_k(U)-\frac{P_k(U)-P_{k-1}(U)}J,
 \qquad 0\le P_k(U)-P_{k-1}(U)\le1 .                       \tag{7}
\]
On success the terminal offer may always be included. Call $D(U)=1+P_k(U)$ the limiting benchmark. The online value is independent of $J$ and at most $P_k(U,T_J)$. In particular $P_k(W,T_J)\ge P-1/J$ with exactly the original online optimum.

## 4. An exact compact formula at fixed horizon

Let $n=h-1$. Process the $n$ ordinary positions **backwards**, starting with marginals $a=(1,0,\ldots,0)$ from $T_J$. At each step choose a row
\[
 0=q_0\le q_1\le\cdots\le q_{k-1}\le q_k=1.
\]
The ordinary offer takes the **old** value $a_\ell$ with probability $q_\ell-q_{\ell-1}$ for $1\le\ell\le k$. All draws are independent. Keep labels even if values coincide. Simultaneously update
\[
 a'_1=1,\qquad a'_j=(1-q_{j-1})a_j+q_{j-1}a_{j-1}
                 \quad(2\le j\le k).                         \tag{8}
\]
This is (2), since on labels less than $j$ the clamp returns $a_{j-1}$ and otherwise it returns $a_j$. The row and the continuation vector are deterministic, with no dependence on realized future draws. Write $U(q)$ for the ordinary list in chronological order, $A(q)$ for the sum of the final marginals, and $D(q)=D(U(q))$. Then
\[
 \boxed{\displaystyle r_{k,h}=r_{k,h,s_*}=\min_q A(q)/D(q).} \tag{9}
\]
The empty array is allowed when $h=1$. The row at $k=1$ has no free parameter.

To obtain this form from §3, hold the current suffix fixed and replace the next ordinary offer as follows. Its continuation thresholds have $a_1=1$. First raise all values below $a_k$ to $a_k$. No Bellman increment changes. Next, on each interval between consecutive distinct thresholds, round to its two endpoints with probabilities giving the original value as conditional mean. For endpoints $l<x<u$, use $u$ with probability $(x-l)/(u-l)$ and $l$ otherwise. Fix exact endpoints. For each $j$, $(x-a_j)^+$ is affine on that interval, so this also preserves every increment. The rule covers a single distinct threshold by the first operation alone. For fixed other ordinary observations the top sum as a function of this offer is convex and nondecreasing, being a maximum of affine functions of slopes zero or one. Thus the two operations weakly increase $P_k$ on the ordinary list in expectation. Independence permits those fixed-observation comparisons, with a fresh independent coin at each position. The resulting law has the indicated row representation by assigning masses to labels.

Process all positions this way. Equation (2) keeps all continuation values seen by earlier positions unchanged at each replacement. Thus from any original ratio we obtain $A(q)=V$ and $D(q)\ge P$ in normalized units. Conversely every array gives a list with support at most $s_*$ including the terminal offer, online value $A(q)$ and prophet value tending to $D(q)$ by (7). Thus $\inf_q A(q)/D(q)\le r_{k,h}\le r_{k,h,s_*}\le \inf_q A(q)/D(q)$. The domain is a finite product of closed bounded simplices. Formula (8) is continuous, and $P_k(U(q))$ is a finite sum over labels of products of probabilities times continuous top sums. Since $D(q)\ge1$, the minimum exists. This proves (9) and completes (1). The requested estimate follows from
\[
 r_k\le r_{k,H,k+2}\le r_{k,B,s_*}\le r_k+3\epsilon/8.
\]

### Attainment and boundary cases

There is a distinction between attainment in (9) and attainment by actual lists. For $h\le k$ every ratio equals one. For $h=k+1$ denote by $S$ the sum of the means of the $k$ ordinary offers in (9), so $0\le S\le k$ and $D=1+S$. The player can skip the ordinary position of smallest mean and take all other offers including the terminal one. Thus
\[
 \frac AD\ge\frac{1+(1-1/k)S}{1+S}
          =1-\frac{S}{k(1+S)}\ge\frac{k}{k+1}.
\]
Taking all ordinary offers equal to one gives $A=k$ (at most $k$ ordinary units without a terminal place, or at most $k-1$ plus conditional mean one with a terminal place). Hence $r_{k,k+1}=k/(k+1)$ and $r_{k,h}<1$ whenever $h>k$.

**No finite list attains the infimum for $h>k$ or for unrestricted length.** Remove offers that are almost surely zero. The player can always skip them, and by (2) they do not change any online value. With at most $k$ remaining the ratio is one. With more than $k$, normalize as in §3 and use the actual last remaining index $h'$ as the terminal position. With positive probability the last offer and at least $k$ earlier offers are simultaneously positive by independence. In replacing just the last offer by zero, the loss to the prophet on this event is strictly less than that last offer. Indeed, the earlier $k$th largest value is positive, so the gain from the last offer was only its excess over that value, if any. All other cappings together cost at most their summed excesses. Consequently (5) is strict in expectation. The projected array has the same positive numerator and strictly larger limiting denominator. By (7) a sufficiently large finite $J$ gives a strictly smaller ratio without increasing length. This argument also gives nonattainment for the support restriction $s_*$ whenever $h>k$.

### Comparison with the special cases

The clamp and rounding are related to [the three-choice proof, §§2 and 9](base/base/proof.md). Here the excess is moved for the whole list by (6), and coexisting prices are alternatives within one draw. For $k\le3$ a row can also be implemented for the comparison by independent Bernoullis. At $k=3$ write the old vector as $(1,a,b)$. Use chronological trials at $b,a,1$ with probabilities $1,p,q_1$, where $p=(q_2-q_1)/(1-q_1)$ if $q_1<1$ and zero otherwise. Their maximum has the row law. The prophet can take that maximum. Backwards the 1 trial changes the second entry to $a+q_1(1-a)$ and the third to $b+q_1(a-b)$. The $a$ trial leaves the second fixed and mixes the third toward $a$, giving $b+q_2(a-b)$. The $b$ trial is inert. This verifies (8) for the replacement. With two places only the sure low value and the 1 trial are needed, and with one place only the sure value. Thus the infima over all lengths agree with the weighted Bernoulli infima in those cases. This is consistent with the [supplied three-choice value](base/base/README.md).

At $k=4$ take the reachable continuation $(1,1/2,1/4,0)$ (two backwards rows with $q_1=1/2$, then $q_1=0,q_2=1/2$, with remaining free entries equal to $1/2$). A row choosing $1$ or $1/2$ equiprobably gives fourth entry $1/4$. Splitting it into a sure $1/2$ followed by a fair 1 trial gives fourth entry $3/8$, since the third entry has already increased to $3/8$ before the sure trial. This rules out that general splitting argument. It decides no strict separation of the infima.

## 5. A terminating algorithm with rational witnesses

Round every free $q_\ell$ upwards to a multiple of $1/M$ for an integer $M\ge1$, preserving the inequalities within each row. Write $\bar q$ for this array. After $d$ steps every rounded marginal exceeds the corresponding original one by between zero and $d/M$. Indeed the map in (8) is nondecreasing in both input coordinates for fixed probability. At the original vector increasing the probability adds between zero and $1/M$, since the gap is in $[0,1]$. At the new probability convex averaging propagates at most the old maximum error. This proves the assertion by induction from zero error.

Couple label draws by independent uniforms, one at each position, using the first label whose cumulative mass reaches the uniform. The rounded label is weakly smaller, and the old prices used to construct that offer are coordinatewise higher and weakly decreasing in label. Thus the rounded offers are weakly higher pathwise, so $D(\bar q)\ge D(q)$. Also $A(\bar q)\le A(q)+kn/M$. Applying the rounding to a minimizer of (9) gives $g\le(A(q)+kn/M)/D(q)$ for the finite grid minimum $g$. Conversely grid arrays are admissible in (9). Thus
\[
        g-kn/M\le r_{k,h}\le g .                               \tag{10}
\]
Only $D(q)\ge1$ is needed for the error bound. A grid minimizer with finite terminal prize $J$ has actual ratio $w$ satisfying
\[
         0\le w-g=\frac{A}{P_k(U,T_J)}\frac{D-P_k(U,T_J)}{D}
                     \le 1/J                                  \tag{11}
\]
by (7) and feasibility.

Use $h=B$, $n=B-1$, $M=\max(1,\lceil4kn/\epsilon\rceil)$ and $J=\lceil4/\epsilon\rceil$. Enumerate every array of $n$ rows of weakly increasing integers from 0 through $M$ in the $k-1$ free entries, dividing by $M$. Evaluate (8) and compute the prophet by summing over independent label tuples, or by §6 below. Retain a minimizer, reverse the generated ordinary offers into chronological order, and append $T_J$. Return this rational list and
\[
   \boxed{\left[\max(0,g-kn/M-3\epsilon/8),\ w\right]}.         \tag{12}
\]
Equations (1), (10) and (11) prove coverage and width at most $7\epsilon/8$. The lower endpoint is valid for the unrestricted infimum. All loops are finite, all probabilities and values rational, and the denominator is positive. A requested tolerance greater than one can be replaced by one. In particular this is an effective procedure with no oracle for exact real coefficients or for the original laws.

## 6. Rational evaluation

For a finite list of rational laws, enumerate the distinct positive support values $0<x_1<\cdots<x_d$ and set $x_0=0$. At level $x_l$ count the number $N_l$ of offers at least $x_l$. For each outcome the sum of the top $j$ equals
\[
               \sum_{l=1}^d(x_l-x_{l-1})\min(j,N_l).
\]
Indeed each selected value contributes exactly its own layers, and the selected entries reaching level $x_l$ number $\min(j,N_l)$. At each level the independent indicators have probabilities obtained by summing the corresponding atom weights. Start with all count mass at zero. For each offer of level probability $p$ keep fraction $1-p$ of each mass where it is, and move fraction $p$ one step up, capping at $k$. Independence proves this recursion by conditioning on that indicator. The resulting masses give the expectations needed at $j=k,k-1$. This evaluates (7) or the full witness directly with rationals, including ties and $k=1$. The online calculation on an arbitrary witness uses (2).

### Optional short computation

The implementation also uses $1/2$ to raise the lower endpoint in (12) whenever that helps. It can stop before the grid when an explicit trial list already gives width at most $7\epsilon/8$. A universal lower endpoint is $1/2$. Indeed for the original list use threshold $t=P/(2k)$ and accept the first $k$ offers strictly above it. If the chance to fill is $x$, the threshold parts earn at least $ktx$. Each offer is reached with space with probability at least $1-x$, independently of that offer. The excesses thus earn at least $(1-x)\sum_i\mathbb E(X_i-t)^+\ge(1-x)(P-kt)$ by the pointwise top-sum bound. Together these give $P/2$.

Try $k$ sure ones followed by $T_J$. The ratio is $k/(k+1-1/J)$ since the online player obtains $k$ and the prophet loses one unit of ordinary payoff on terminal success. This suffices for every tolerance at $k=1$ with the prescribed $J$. Another trial uses $2k$ independent fair unit offers and $T_J$, preceded by $k$ sure offers at the smallest marginal of that continuation. All these lists fit the support and length bounds. Each upper endpoint is checked by exact evaluation. Failure to reach the requested width simply triggers the general algorithm.
