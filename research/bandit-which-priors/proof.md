# The proofs: for which starting knowledge is the likeliest good arm the best one?

> AI-generated, read by two AI referees, no human review, not in Lean. Theorem E is computer-assisted. Not advice on clinical trials.

An *arm* is a slot machine. This page builds on the proof of the [earlier page](../feldman-bandit-many-arms/proof.md) and does not repeat it. Where a step from there is used, the section is linked.

* [1. Set-up and results for one play at a time](#1-set-up-and-results-for-one-play-at-a-time)
* [2. Reduction to a card game](#2-reduction-to-a-card-game)
* [3. Three arms: the induction](#3-three-arms-the-induction)
* [4. General laws and zero weights](#4-general-laws-and-zero-weights)
* [5. Three arms: the condition is necessary](#5-three-arms-the-condition-is-necessary)
* [6. More arms: a necessary condition](#6-more-arms-a-necessary-condition)
* [7. Several plays per round](#7-several-plays-per-round)
* [8. More than two kinds of arms](#8-more-than-two-kinds-of-arms)
* [9. Optional stopping](#9-optional-stopping)
* [10. Weakest steps, and what the programs do](#10-weakest-steps-and-what-the-programs-do)

## 1. Set-up and results for one play at a time

The set-up is that of [section 1 of the earlier proof](../feldman-bandit-many-arms/proof.md#1-statement), except for the prior. There are $`m`$ arms. Each is good (pay-offs with law $`F`$) or bad (law $`G`$). There are $`n`$ plays. A strategy earns $`E\,\phi(u+\text{sum of the pay-offs})`$, under the integrability condition stated there. The condition on the laws is

```math
c(u):=E\,\phi(u+X^F)-E\,\phi(u+X^G)\ge0\qquad\text{for every }u.\qquad\text{(C)}
```

The prior is now any weight $`W(K)\ge0`$ for "the good arms are exactly those in $`K`$", not all zero. It need not sum to 1.

*The rule* always plays an arm that is most likely to be good, with any choice in ties. *Win/lose goals* are "at least $`k`$ wins": pay-offs 0 and 1, win chances $`a>b`$ for a good and a bad arm, $`\phi(t)=1`$ for $`t\ge k`$ and 0 below. They satisfy (C).

A *tilt* of $`W`$ is $`W^l(K)=W(K)\prod_{j\in K}l_j`$ with all $`l_j\gt0`$. Results change $`W`$ by tilts, up to a common factor. A factor 0 or "infinite" occurs if a result is impossible under one of the laws.

For three arms $`\{i,j,k\}=\{1,2,3\}`$ put

```math
\alpha_i=W(\{i\})\,W(\{j,k\}).
```

```math
\text{The minimum of }\alpha_1,\alpha_2,\alpha_3\text{ is attained at least twice.}\qquad\text{(M)}
```

A tilt multiplies all three $`\alpha_i`$ by the same factor. So (M) does not change under tilts. The priors (P) of the earlier page are $`W(K)=c_{|K|}\prod_{j\in K}w_j`$, up to a factor. For $`W\gt0`$ and three arms, (P) means $`\alpha_1=\alpha_2=\alpha_3`$: if the three are equal, take $`w_i=W(\{i\})`$, $`c_1=1`$ and $`c_2=\alpha_1/(w_1w_2w_3)`$.

**Theorem A (three arms).**

1. *Sufficient.* Let $`W\ge0`$ satisfy (M); zero weights are allowed. Then the rule is optimal for all $`F,G,n,u,\phi`$ with (C).
2. *Necessary, over tilts.* Let $`W\ge0`$ violate (M). Then for every pair $`0\le b\lt a\le1`$ there is a tilt of $`W`$ with a unique likeliest arm which is not an optimal first play for two plays and the goal "at least one win".
3. *Necessary, for $`W`$ itself.* Let $`W\ge0`$ violate (M), and let $`W(\{1\}),W(\{2\}),W(\{3\})\gt0`$. Take $`0\lt b\lt a\lt1`$ with $`\log(a/b)/\log((1-b)/(1-a))`$ irrational, for example $`a=1/2`$, $`b=1/3`$. Fix any way of breaking ties (it may depend on the history, but not on $`n`$ and $`k`$). Then there are $`n`$ and $`k`$ such that the rule with this way of breaking ties, started from $`W`$, is not optimal for "at least $`k`$ wins in $`n`$ plays". The numbers $`n`$ and $`k`$ may depend on the way of breaking ties.

So for strictly positive $`W`$ the rule is optimal for all laws and all goals **if and only if** (M) holds. Win/lose goals with the one pair of chances $`1/2`$, $`1/3`$ already decide it.

*Type (P) is not necessary.* Let $`W=1`$ for all eight sets, except $`W(\{1,2\})=2`$. The three products are $`1,1,2`$. So (M) holds and (P) does not.

*In words.* Remove what each arm says alone. Then two arms, the "twins", relate to the third in the same way, and the twins are at least as positively related to each other as to the third arm.

**Theorem B ($`m\ge3`$ arms, necessary).** Let $`W\gt0`$. For a triple $`\{i,j,k\}`$ and numbers $`v_l\gt0`$ for the other arms let $`W_v`$ be the marginal weight on the subsets of the triple,

```math
W_v(K)=\sum_{L}W(K\cup L)\prod_{l\in L}v_l,\qquad L\text{ runs over the sets of other arms.}
```

If the rule is optimal for two plays and "at least one win" at every tilt of $`W`$, for one pair $`0\le b\lt a\lt1`$, then

```math
W_v\text{ satisfies (M) for every triple and every }v\gt0.\qquad\text{(HTP)}
```

We do not know whether (HTP) is sufficient for $`m\ge4`$. The literature on exchange conditions was not searched for this question; see [PRIOR_WORK.md](PRIOR_WORK.md).

**The worked example of the README.** Weights: $`\varnothing`$ 1, $`\{1\}`$ 1, $`\{2\}`$ 2, $`\{3\}`$ 2, $`\{1,2\}`$ 3, $`\{1,3\}`$ 3, $`\{2,3\}`$ 1, $`\{1,2,3\}`$ 1, sum 14. The products are 1, 6, 6, so (M) fails. Good arms always win, bad arms never; two plays, one win wanted. Arm 1 is the only likeliest arm (8/14 against 7/14 and 7/14). After a loss of arm 1 the weights 1, 2, 2, 1 of $`\varnothing,\{2\},\{3\},\{2,3\}`$ are left, and arm 2 or arm 3 wins with weight 3. So the rule reaches 11/14. Arm 2 wins with weight 7. After a loss the weights 1, 1, 2, 3 of $`\varnothing,\{1\},\{3\},\{1,3\}`$ are left, and arm 3 wins with weight 5. So arm 2 and then arm 3 reaches 12/14, and this is optimal: a plan is a pair of arms, and the best pair covers weight 12.

This is the smallest failure our program found among strictly positive weights: least total weight, whole-number entries at most 5, $`W(\varnothing)=W(\{1,2,3\})=1`$, $`n\le3`$, four pairs of win chances (1, 0), (1/2, 0), (1, 1/2), (2/3, 1/3), and a failure for every choice in ties ([checks/three_arm_examples.py](checks/three_arm_examples.py)).

## 2. Reduction to a card game

Let $`g\gt0`$ almost everywhere, and $`\rho(x)=f(x)/g(x)`$. Let $`w`$ be the current weights. Write $`p_i(w)`$ for the sum of $`w(K)`$ over the sets $`K`$ that contain $`i`$ (not normalised), and $`|w|`$ for the sum of all $`w(K)`$. Give all plays the reference law $`G`$. Then $`X_1,\dots,X_n`$ are independent with law $`G`$, whatever is played. Playing $`i`$ at time $`t+1`$ multiplies $`w(K)`$ by $`\rho(X_{t+1})`$ for every $`K`$ that contains $`i`$.

**Lemma 1.** The value of a strategy, multiplied by $`|w_0|`$, is

```math
|w_0|\,E\,\phi(u+n\text{ plays of }G)+E_{\mathrm{ref}}\Bigl[c(u+X_1+\dots+X_{n-1})\sum_{t=0}^{n-1}p_{i_t}(w_t)\Bigr],
```

where $`i_t`$ is the arm of play $`t+1`$ and $`w_t`$ are the weights before it.

*Proof.* Let $`\Phi_t(u)=E\,\phi(u+\text{sum of }n-t\text{ plays of }G)`$, and let $`u_t`$ be the fund after $`t`$ plays. The scaled value is $`E_{\mathrm{ref}}[|w_n|\Phi_n(u_n)]`$. Given the past, with $`i=i_t`$,

```math
E_{\mathrm{ref}}[|w_{t+1}|\,\Phi_{t+1}(u_{t+1})]=|w_t|\,\Phi_t(u_t)+p_i(w_t)\int(f-g)(x)\,\Phi_{t+1}(u_t+x)\,\mu(dx).
```

The last integral is $`E_{\mathrm{ref}}[c(u+X_1+\dots+X_{n-1})\mid X_1,\dots,X_t]`$. Sum over $`t`$. Note that $`i_t`$ and $`w_t`$ depend on $`X_1,\dots,X_t`$ only. ∎

Condition on the multiset of the values $`X_1,\dots,X_{n-1}`$. Then the factor $`c(\dots)\ge0`$ is fixed, and the order is uniformly random. So the rule is optimal if it is optimal in the following game, for every deck.

**Card game.** A deck $`D`$ of $`N=n-1`$ known numbers $`\ge0`$ is in random order. There are $`N+1`$ moves. At each move choose an arm $`i`$ and gain $`p_i(w)`$. Then (except after the last move) the next card $`\rho`$ multiplies $`w(K)`$ for all $`K`$ that contain $`i`$.

Here the player even knows the deck. The rule does not use it. Write $`U^i(w;D)`$ for the best value if the first move is $`i`$, further $`V=\max_iU^i`$, and $`R^i=V-U^i\ge0`$ for the *regret*. "avg" is the average over the first card $`\rho`$ in $`D`$; the rest of the deck stays.

**Interchange.** For a deck of $`N+1`$ cards, with regrets for $`N`$ cards on the right,

```math
U^k(w;D)-U^i(w;D)=\mathrm{avg}\bigl[R^i(w\text{ with }k\cdot\rho)-R^k(w\text{ with }i\cdot\rho)\bigr].\qquad\text{(1)}
```

Here "$`w`$ with $`k\cdot\rho`$" are the weights after arm $`k`$ got the card $`\rho`$.

*Proof.* Let $`A_i`$, $`A_k`$, $`B`$ be the weights of "$`i`$, not $`k`$", "$`k`$, not $`i`$" and "both". The moves $`k`$, then $`i`$ gain $`A_k+B+A_i+\rho B`$. This is symmetric in $`i`$ and $`k`$. So are the weights after both cards, on average over the ordered pair of cards. Hence "$`k`$, then $`i`$, then best" and "$`i`$, then $`k`$, then best" have the same value $`C(i,k)`$. And $`U^k-C(i,k)=\mathrm{avg}\,R^i(w\text{ with }k\cdot\rho)`$. ∎

## 3. Three arms: the induction

$`w(\varnothing)`$ enters no $`p_i`$. The weight $`w(\{1,2,3\})`$ adds the same number to every $`p_i`$, and it is multiplied by the next card whatever is played. So both are irrelevant for regrets, and we set them to 0. Let the six other weights be $`\gt0`$, and let (M) hold with $`\alpha_S\ge\alpha_a=\alpha_b`$. Call the arms $`S`$ (single), $`a`$ and $`b`$ (twins). Use $`s,a,b`$ for the current weights of $`\{S\},\{a\},\{b\}`$. Then the pairs have the weights

```math
\{S,a\}:\ x\,sa,\qquad\{S,b\}:\ x\,sb,\qquad\{a,b\}:\ y\,ab,\qquad\text{with constants }y\ge x\gt0,
```

because $`\alpha_S=y\,sab`$ and $`\alpha_a=\alpha_b=x\,sab`$. A card multiplies one of $`s,a,b`$. From here on $`x,y`$ with $`0\le x\le y`$ are fixed, and $`s,a,b\ge0`$. Put

```math
\psi(t)=\frac{1+yt}{1+xt}\qquad(\text{nondecreasing, and }x\,\psi(t)\le y).
```

```math
p_S-p_a=s(1+xb)-a(1+yb),\qquad p_a-p_b=(a-b)(1+xs).\qquad\text{(2)}
```

The difference $`a\psi(b)-b\psi(a)`$ has the sign of $`(a-b)(1+x(a+b)+xy\,ab)`$. Hence, if $`a\ge b`$:

```math
S\text{ leads (is a likeliest arm)}\iff s\ge a\,\psi(b);\qquad a\text{ leads}\iff s\le a\,\psi(b).\qquad\text{(L)}
```

**Regrets.** $`R_S(s;a,b)`$ is the regret of $`S`$, symmetric in $`a,b`$. $`R_T(o;t;s)`$ is the regret of a twin with own weight $`o`$, while the other twin has $`t`$.

**Claims.** For each $`N`$, each deck of $`N`$ cards and all values $`\ge0`$:

* **Rule.** A leader has regret 0.
* **T.** If $`a\ge b`$ and $`s=a\psi(b)`$, then $`R_T(a;b;rs)=R_S(s;ra,b)`$ for every $`r\ge0`$.
* **S1.** $`R_S`$ is nonincreasing in $`s`$.
* **S2.** $`R_S`$ is nondecreasing in each twin.
* For $`t\le o`$ only: **A1.** $`R_T(o;t;s)`$ is nondecreasing in $`s`$. **A2.** It is nonincreasing in $`o`$. **A3.** $`R_T(oe;t/e;s)\le R_T(o;t;s)`$ for $`e\ge1`$.
* **C1.** $`R_S(B';A',t)-R_T(A;t;B)`$ is nondecreasing in $`t`$, on the set where $`t\le A`$, $`A\psi(t)\ge B'`$ and $`A'\psi(t)\ge B`$.
* **C2.** $`R_T(A;t;B)-R_S(B';A',t)`$ is nondecreasing along the path $`(A,A',t)\to(A/e,A'/e,te)`$, $`e\ge1`$, $`te\le A/e`$, if $`B'\ge A\psi(t)`$ and $`B\ge A'\psi(t)`$ at the start.
* **Sp.** If $`0\lt b\le m\le M`$ and $`s\ge m\psi(b)`$, then $`R_S(s;Mm/b,b)\ge R_S(s;M,m)`$.
* **W.** If $`a\ge b`$, then $`U^a\ge U^b`$, for every $`s`$.
* **J.** If $`a\ge b`$ and $`a\psi(b)\ge s`$, then $`R_T(b;ra;s)\ge R_T(a;rb;s)`$ for every $`r\ge0`$.

*Remarks.* The conditions in C1 persist when $`t`$ grows. Those in C2 persist along the path: $`A\psi(t)=(A+yAt)/(1+xt)`$, where $`At`$ is constant, $`A`$ falls and $`t`$ grows. $`R_T`$ is **not** monotone for the smaller twin, and J fails if $`S`$ leads. This is why the claims are restricted. The factors $`r`$ are arbitrary, not cards of the deck.

### 3.1 Base N = 0

Now $`R^i=\max_jp_j-p_i`$. By (2) and (L), with $`M\ge m`$ and $`t\le o`$,

```math
R_S(s;M,m)=[M(1+ym)-s(1+xm)]^+,\qquad R_T(o;t;s)=[s(1+xt)-o(1+yt)]^+.\qquad\text{(3)}
```

* **Rule, W, S1, A1, A2, A3, and S2 in the larger twin:** clear. **S2 in $`m`$:** where the bracket is $`\ge0`$ we have $`xs\le xM\psi(m)\le yM`$, so its slope $`yM-xs`$ is $`\ge0`$.
* **T.** For $`r\ge1`$ both sides are $`(r-1)\,a(1+yb)`$. For $`r\le1`$ the left side is 0. The right side is 0 too, since $`S`$ leads $`(s;ra,b)`$: if $`ra\ge b`$, then $`ra\,\psi(b)\le s`$; if $`ra\lt b`$, then

```math
b\,\psi(ra)\le b\,\psi(a)\le a\,\psi(b)=s.\qquad\text{(4)}
```

* **C1.** Where $`A\psi(t)\ge B`$, we have $`R_T=0`$, and this persists; use S2. Where $`A\psi(t)\lt B`$, we have $`A'\psi(t)\ge B\gt A\psi(t)\ge B'`$. So $`A'\gt A\ge t`$, and $`A'`$ leads $`(B';A',t)`$. The difference is $`(A+A')(1+yt)-(B+B')(1+xt)`$, with slope $`y(A+A')-x(B+B')\ge(A+A')(y-x\psi(t))\ge0`$.
* **C2.** If $`A'\psi(t)\le B'`$, then

```math
S\text{ leads }(B';A',t):\quad\text{for }A'\ge t\text{ by (L); for }A'\lt t\text{ because }B'\ge A\psi(t)\ge t\,\psi(A').\qquad\text{(5)}
```

  So $`R_S=0`$, which persists; use A3. If $`A'\psi(t)\gt B'`$ (an initial part of the path), then $`A'\gt A\ge t`$, and the difference is $`(B+B')(1+xt)-(A+A')(1+yt)`$. Along the path $`t`$ grows, $`A+A'`$ falls, and $`(A+A')t`$ is constant.
* **Sp.** $`M(1+ym)-s(1+xm)\le Mm/b+yMm-s(1+xb)`$.
* **J, $`r\le1`$.** $`R_T(a;rb;s)=[s(1+xrb)-a(1+yrb)]^+`$, and $`R_T(b;ra;s)\ge p_S-p_b=s(1+xra)-b(1+yra)`$. The latter is larger than the bracket by $`(a-b)(1+xrs)`$.
* **J, $`r\ge1`$.** If $`a\ge rb`$, then $`a\psi(rb)\ge s`$, so $`a`$ leads $`(s;a,rb)`$ and the right side is 0. If $`rb\gt a`$, then $`rb\,\psi(a)\ge a\psi(rb)\ge s`$, so $`b`$ leads there, and $`R_T(a;rb;s)=(rb-a)(1+xs)`$. In $`(s;ra,b)`$ arm $`a`$ leads, and $`R_T(b;ra;s)=(ra-b)(1+xs)`$. The difference is $`(r+1)(a-b)(1+xs)\ge0`$.

### 3.2 Step from N to N+1

All claims hold for $`N`$ cards. Take a deck of $`N+1`$ cards. Regrets inside "avg" are those with $`N`$ cards. The claims for $`N+1`$ cards are proved in the order W, Rule, T, A1 to A3, S1 and S2, C1, C2, Sp, J.

**W.** Let $`a\ge b`$.

*$`a`$ leads.* By (1), $`U^a-U^b=\mathrm{avg}[R_T(b;\rho a;s)-R_T(a;\rho b;s)]\ge0`$ by J.

*$`S`$ leads,* so $`s\ge a\psi(b)`$. We have $`U^a=C(a,S)+\mathrm{avg}\,R_S(s;\rho a,b)`$, and $`C(a,S)=p_S+\mathrm{avg}\,U^a(\rho s;a,b)`$ with $`N`$ cards. So

```math
U^a-U^b=\mathrm{avg}\,[U^a-U^b](\rho s;a,b)+\mathrm{avg}\,[R_S(s;\rho a,b)-R_S(s;a,\rho b)].
```

The first part is $`\ge0`$ by W. In the second part let first $`\rho\le1`$. Both regrets are 0, by (4) (with $`s\ge a\psi(b)`$) and since $`a\psi(\rho b)\le s`$ [and, if $`\rho b`$ and $`a`$ are compared, $`\rho b\le a`$]. Now let $`\rho\ge1`$. If $`b=0`$, use S2. If $`b\gt0`$, put $`m=\min(a,\rho b)`$ and $`M=\max(a,\rho b)`$. Then $`b\le m\le M`$, $`Mm/b=\rho a`$ and $`s\ge a\psi(b)\ge m\psi(b)`$, so Sp applies.

**Rule.** Let $`a\ge b`$ and $`s^*=a\psi(b)`$. By (1), $`U^S-U^a=\mathrm{avg}[R_T(a;b;\rho s)-R_S(s;\rho a,b)]`$. For $`s=s^*`$ this is 0 by T. By A1 and S1 it is $`\ge0`$ for $`s\ge s^*`$ and $`\le0`$ for $`s\le s^*`$. Together with W: if $`S`$ leads, then $`U^S\ge U^a\ge U^b`$; if $`a`$ leads, then $`U^a`$ is the largest. (If $`b`$ is a likeliest arm, then $`a=b`$ by (2).)

**T.** For $`r\le1`$ both sides are 0 by Rule and (4). For $`r\ge1`$, $`S`$ leads $`(rs;a,b)`$ and $`a`$ leads $`(s;ra,b)`$. By (1) the difference of the two sides is

```math
\mathrm{avg}\bigl\{[R_T(a;b;r\rho s)-R_S(s;r\rho a,b)]+[R_T(ra;b;\rho s)-R_S(rs;\rho a,b)]\bigr\}.
```

The first bracket is 0 by T at $`(s;a,b)`$ with factor $`r\rho`$. The second is 0 by T at the tie $`(rs;ra,b)`$ with factor $`\rho/r`$.

**A1, A2, A3.** Let $`t\le o`$. If $`o\psi(t)\ge s`$, the own arm leads and $`R_T=0`$. Otherwise $`S`$ leads and $`R_T=\mathrm{avg}[R_T(o;t;\rho s)-R_S(s;\rho o,t)]`$. The part where $`S`$ leads is closed upwards in $`s`$, closed downwards in $`o`$, and a final part of the path in A3 from $`(oe,t/e)`$ to $`(o,t)`$. On it, A1 follows from A1 and S1, and A2 from A2 and S2. A3 follows from C2 with $`A=o`$, $`A'=\rho o`$, $`B'=s`$, $`B=\rho s`$.

**S1, S2.** Let $`M\ge m`$ be the twins. If $`s\ge M\psi(m)`$, then $`R_S=0`$. Otherwise $`M`$ leads and $`R_S=\mathrm{avg}[R_S(s;\rho M,m)-R_T(M;m;\rho s)]`$. S1 follows from S1 and A1. S2 in $`M`$ follows from S2 and A2. S2 in $`m`$ follows from C1 with $`t=m`$, $`A=M`$, $`A'=\rho M`$, $`B'=s`$, $`B=\rho s`$. The part where $`M`$ leads is closed upwards in $`M`$ and in $`m`$. When the smaller twin passes the larger one, exchange the names.

**C1.** Where $`A\psi(t)\ge B`$, we have $`R_T=0`$, and this persists; use S2 with $`N+1`$ cards. Where $`A\psi(t)\lt B`$: as in the base $`A'\gt A\ge t`$, $`A'`$ leads $`(B';A',t)`$, and $`S`$ leads $`(B;A,t)`$. The difference is

```math
\mathrm{avg}\bigl\{[R_S(B';\rho A',t)-R_T(A;t;\rho B)]+[R_S(B;\rho A,t)-R_T(A';t;\rho B')]\bigr\}.
```

Both brackets are of type C1. First: $`A\psi\ge B'`$, $`\rho A'\psi\ge\rho B`$, $`t\le A`$. Second: $`A'\psi\ge B`$, $`\rho A\psi\ge\rho B'`$, $`t\le A'`$.

**C2.** Where $`A'\psi(t)\le B'`$, we have $`R_S=0`$ by (5) and Rule, and this persists; use A3 with $`N+1`$ cards. Otherwise (an initial part of the path) $`A'\gt A\ge t`$, $`S`$ leads $`(B;A,t)`$, $`A'`$ leads $`(B';A',t)`$, and the difference is

```math
\mathrm{avg}\bigl\{[R_T(A;t;\rho B)-R_S(B';\rho A',t)]+[R_T(A';t;\rho B')-R_S(B;\rho A,t)]\bigr\}.
```

Both are of type C2: $`B'\ge A\psi`$ and $`\rho B\ge\rho A'\psi`$; and $`B\ge A'\psi`$, $`\rho B'\ge\rho A\psi`$, $`t\le A'`$.

**Sp.** If $`S`$ leads $`(s;M,m)`$, the right side is 0. Otherwise $`M\psi(m)\gt s`$. As $`(Mm/b)\psi(b)=M(m/b+ym)/(1+xb)\ge M\psi(m)`$, the arm with $`Mm/b`$ leads $`(s;Mm/b,b)`$. The difference is

```math
\mathrm{avg}\bigl\{[R_S(s;\rho Mm/b,b)-R_S(s;\rho M,m)]+[R_T(M;m;\rho s)-R_T(Mm/b;b;\rho s)]\bigr\}.
```

The second bracket is $`\ge0`$ by A3 with $`e=m/b`$. For the first let $`c=\rho M`$. If $`c\ge m`$: Sp for $`b,m,c`$. If $`b\le c\lt m`$: Sp for $`b,c,m`$, as $`s\ge m\psi(b)\ge c\psi(b)`$. If $`c\lt b`$: $`m\psi(c)\le m\psi(b)\le s`$, so $`S`$ leads $`(s;c,m)`$, and the second term of the bracket is 0.

**J, $`r\le1`$.** ($`N+1`$ cards throughout; the condition $`a\psi(b)\ge s`$ is not used.) If $`b=0`$: $`R_T(0;ra;s)\ge R_T(a;0;s)`$, for $`ra\gt0`$ by W and A3 as below, for $`ra=0`$ by A2. Let $`b\gt0`$. If $`ra\le b`$: A3 with $`o=b`$, $`t=ra`$, $`e=a/b`$. If $`ra\gt b`$: by W, $`R_T(b;ra;s)\ge R_T(ra;b;s)`$, and this is $`\ge R_T(a;rb;s)`$ by A3 with $`o=ra`$, $`t=b`$, $`e=1/r`$.

**J, $`r\ge1`$.** Arm $`a`$ leads $`(s;ra,b)`$. If $`a\ge rb`$, then $`a`$ leads $`(s;a,rb)`$ and the right side is 0. If $`rb\gt a`$, then $`b`$ leads $`(s;a,rb)`$, as in the base. The difference is

```math
\mathrm{avg}\bigl\{[R_T(b;r\rho a;s)-R_T(a;r\rho b;s)]+[R_T(rb;\rho a;s)-R_T(ra;\rho b;s)]\bigr\}.
```

First bracket: J at $`(s;a,b)`$ with factor $`r\rho`$. Second: J at $`(s;ra,rb)`$ with factor $`\rho/r`$; its condition $`ra\,\psi(rb)\ge s`$ holds.

This completes the induction. **For $`g\gt0`$, six positive weights and (M), every leader has regret 0**, in the card game and so in the bandit. ∎

## 4. General laws and zero weights

This section completes Theorem A.1. Let $`Q`$ be the set of all $`W\ge0`$ on the subsets of three arms with (M). A play of an arm with result $`x`$ multiplies each $`\alpha_i`$ by $`f(x)g(x)`$. So $`Q`$ is closed under all Bayes updates, also when $`f(x)`$ or $`g(x)`$ is 0. It is enough to show: *for $`W`$ in $`Q`$ every likeliest arm $`i`$ is an optimal first play.* Then the rule is optimal by induction on $`n`$, as at the end of [section 3 of the earlier proof](../feldman-bandit-many-arms/proof.md#3-removing-the-two-restrictions).

**Laws.** Let the six weights be $`\gt0`$. For general $`F,G`$ use the mixtures $`f_e,g_e`$ of the same section. (C) holds for them, the prior and its leader $`i`$ do not change, and the values converge uniformly over strategies. So $`i`$ is an optimal first play for $`F,G`$.

**Weights.** For fixed laws the value of each strategy is linear in $`W`$, with coefficients that are bounded uniformly over strategies. So $`V`$ and $`U^i`$ are continuous in $`W`$. It is enough to find positive $`W_e`$ in $`Q`$ with $`W_e\to W`$ for which $`i`$ is a likeliest arm. Let $`j,k`$ be the other arms, and write $`W(i)`$, $`W(ij)`$ for $`W(\{i\})`$, $`W(\{i,j\})`$.

* *The six weights are all 0.* Then only "all bad" and "all good" remain, and all plays have the same value.
* *$`W(i)+W(ik)\gt0`$ and $`W(i)+W(ij)\gt0`$.* The six weights split into three disjoint pairs, whose products are the $`\alpha`$'s. Replace zeros by small positive numbers so that (M) stays true: if the two smallest $`\alpha`$'s are 0, set the zeros in those pairs so that both products equal the same small $`e`$; if the third $`\alpha`$ is 0 too, make it $`e`$ as well. (If the minimum is $`\gt0`$, there are no zeros.) Then tilt arm $`i`$ by $`1+d`$. We have $`p_i-p_j=[W(i)+W(ik)]-[W(j)+W(jk)]`$, and the first bracket is positive in the limit. So $`i`$ is strictly ahead of $`j`$, and in the same way of $`k`$, for fixed $`d`$ and small $`e`$. Let $`e\to0`$, then $`d\to0`$.
* *$`W(i)=W(ik)=0`$* (the other case is the same with $`j,k`$ exchanged). As $`i`$ leads, $`W(j)=W(jk)=0`$. If also $`W(ij)=0`$, then $`W(k)=0`$, since $`i`$ leads $`k`$, and all six are 0. So $`W(ij)\gt0`$. Put $`W_e(i)=W_e(ik)=2e`$ and $`W_e(j)=W_e(jk)=e`$; if $`W(k)=0`$, put $`W_e(k)=e`$. Then $`\alpha_i=\alpha_j=2e^2\le\alpha_k`$ for small $`e`$. Tilt $`i`$ by $`1+d`$ as before. Then $`i`$ is ahead of $`j`$ ($`4e`$ against $`2e`$) and of $`k`$, since $`p_i-p_k\to(1+d)W(ij)-W(k)\gt0`$. ∎

## 5. Three arms: the condition is necessary

Let (M) fail, and let $`\alpha_3`$ be the unique minimum. So $`W(1),W(2),W(13),W(23)\gt0`$. For a state $`w`$ put $`A_i=w(\{i\})`$ and $`B_{ij}=w(\{i,j\})`$. Write $`p_{ij}`$ for the weight of "both $`i`$ and $`j`$ are good".

**Lemma 2.** At a state with $`p_1=p_2=p_3`$ we have $`B_{12}\lt B_{13}`$ and $`B_{12}\lt B_{23}`$.

*Proof.* $`p_2=p_3`$ reads $`A_2+B_{12}=A_3+B_{13}`$. If $`B_{12}\ge B_{13}`$, then $`A_3\ge A_2`$, so $`\alpha_3=A_3B_{12}\ge A_2B_{13}=\alpha_2`$, a contradiction. The other one is the same. ∎

**Lemma 3.** Two plays, goal one win, win chances $`a>b`$, $`d=a-b`$. At a state with $`p_1=p_2=p_3`$ (weights normalised to sum 1) arm 3 has regret at least $`d^2\min(B_{13}-B_{12},\,B_{23}-B_{12})\gt0`$.

*Proof.* After a win nothing matters. The chance that plays of $`i`$ and $`j\ne i`$ both fail is $`(1-b)^2-(1-b)d(p_i+p_j)+d^2p_{ij}`$. For $`i=j`$ replace $`p_{ij}`$ by $`p_i`$. With equal $`p_i`$ the best plan has the smallest $`p_{ij}`$. By Lemma 2, $`p_{12}`$ is smaller than $`p_{13}`$ and $`p_{23}`$, and these are at most $`p_3`$. ∎

**Proof of A.2.** First, some tilt has $`p_1=p_2=p_3`$. The weights $`W(\varnothing)`$ and $`W(\{1,2,3\})`$ do not matter for the claim, as long as differences of values are not normalised. So let them be $`\gt0`$. The marginals $`(p_1,p_2,p_3)`$ of the tilts fill the interior of the convex hull of the support (this is the mean map of an exponential family).

* If $`W(3)\gt0`$, this interior contains $`(t,t,t)`$ for small $`t\gt0`$.
* If $`W(3)=0`$, the convex hull of $`\varnothing,1,2,13,23,123`$ contains $`(t,t,t)`$ in its interior for $`0\lt t\lt1`$. Indeed this point is a positive combination of $`(\tfrac12,\tfrac12,1)`$ [from 13, 23], $`(\tfrac12,\tfrac12,0)`$ [from 1, 2], $`0`$ and $`(1,1,1)`$.

Now raise the tilt of arm 3 slightly. It becomes the unique likeliest arm, and by continuity its regret is still $`\gt0`$. ∎

**Proof of A.3.** Scale so that $`W(\{i\})=1`$ and $`W(\{i,j\})=w_{ij}`$, with $`w_{12}\lt\min(w_{13},w_{23})`$. A state is $`o`$ in $`(0,\infty)^3`$ with $`A_i=o_i`$ and $`B_{ij}=w_{ij}o_io_j`$. Put $`h=\log o`$. A win of the played arm raises its $`h_i`$ by $`\log(a/b)`$. A loss lowers it by $`\beta=\log((1-b)/(1-a))`$. For a pair, with $`k`$ the third arm, put

```math
q_{ij}=\log\frac{A_i+B_{ik}}{A_j+B_{jk}}.
```

Arm $`i`$ is ahead of $`j`$ if and only if $`q_{ij}\ge0`$, and $`q_{ij}`$ has slope 1 in $`h_i`$.

*A move.* Let the rule play $`i`$ now. Let $`H`$ be the value of $`h_i`$ at which $`i`$ stops being a leader while the others are fixed. Let $`i`$ win $`s\ge1`$ times and then lose until $`h_i\lt H`$. All this has positive probability, and $`i`$ is the unique leader in between. The final value is $`H-v`$, with $`v`$ in $`(0,\beta]`$ fixed modulo $`\beta`$ by $`s`$. By irrationality the possible $`v`$ are dense. So for small $`e`$ we may choose $`v`$ in $`[e,2e]`$. Since $`v\lt\beta`$, the last value before it lies strictly above $`H`$. After a move of $`i`$:

* (a) another arm $`l`$ is played, and $`-2e\le q_{il}\le0`$;
* (b) $`h_i`$ has dropped by at least $`e`$ in total;
* (c) by (a), every move after the first one drops its $`h`$ by at most $`4e`$.

*All three arms lead at some time.* Suppose that only $`i`$ and $`j`$ are ever played. They alternate, $`h_i+h_j\to-\infty`$, and $`o_k`$ is fixed. By (a), $`o_i/o_j`$ stays between positive constants, so $`o_i,o_j\to0`$. Then $`p_k`$ is of order $`o_k\gt0`$, and $`p_i,p_j\to0`$. So $`k`$ leads, a contradiction.

*Then all are nearly tied.* Let $`k`$ be the last arm to be played for the first time, after a move of $`l`$. Let $`i`$ be the other arm, which moved just before $`l`$. Then $`|q_{lk}|\le2e`$ and $`|q_{il}|\le4e`$. Every move lowers the $`h`$ of the moved arm in total, so after each move every $`o`$ is at most its starting value. Here $`o_k`$ still has its starting value, so $`p_k`$ is bounded below; as the arms are nearly tied, $`p_i`$ and $`p_l`$, and hence $`o_i`$ and $`o_l`$, are bounded below too. So $`o_i,o_l`$ lie in a compact subset of $`(0,\infty)`$ that does not depend on $`e`$. As $`p_i-p_k=(p_i-p_l)+(p_l-p_k)`$, also $`|q_{ik}|\le Ce`$. The constants $`C,C',C''`$ depend only on $`W`$.

*Arm 3 leads soon.* From here on count the moves until arm 3 is played. Let 1 and 2 move $`J`$ times without arm 3 being played. A move of $`i\in\{1,2\}`$ by $`-d`$, with $`e\le d\le C'e`$, raises $`q_{3i}`$ by exactly $`d`$. With $`j`$ the other of the two, $`q_{3j}`$ changes by at least $`-Kd`$, where $`K=\max w_{3i}o_i/(1+w_{3i}o_i)\lt1`$ over the compact set, enlarged a little. So $`q_{31}+q_{32}`$ grows by at least $`(1-K)e`$ per move, from at least $`-2Ce`$. While arm 3 is not played, $`\min(q_{31},q_{32})\le0`$, say $`q_{31}\le0`$, so $`p_3\le p_1`$. As $`|p_1-p_2|\le C'e`$ after a move, $`p_3-p_2\le C'e`$ and $`q_{32}\le C''e`$. So $`q_{31}+q_{32}\le C''e`$. Hence $`J\le(2C+C'')/(1-K)`$, which does not depend on $`e`$. So arm 3 is played at a state whose distance from the states with $`p_1=p_2=p_3`$ in a fixed compact set is $`O(e)`$.

*End.* The regret of arm 3 in Lemma 3 is continuous, and it is positive on the compact set of exact ties. So it is positive at the state found, if $`e`$ is small. Let this state come after $`T`$ plays with $`s_0`$ wins. Take $`n=T+2`$ and $`k=s_0+1`$. The rule reaches the state with positive probability and then plays arm 3, which is not optimal. ∎

*If $`W(\{3\})=0`$,* A.3 can fail to apply. If $`o_3`$ is small, arm 3 may never lead, and the rule may never visit a near tie. So for such $`W`$ only A.2 is claimed.

## 6. More arms: a necessary condition

**Proof of Theorem B.** Let $`W\gt0`$, and let $`W_v`$ violate (M) for the triple $`\{1,2,3\}`$ and some $`v`$. Take tilts with the fixed factors $`v`$ for the other arms and with $`p_1=p_2=p_3=t`$. For these the marginal on the triple is a tilt of $`W_v`$. So such states exist for every $`t`$ in $`(0,1)`$, by the exponential family argument, and Lemma 2 applies, with $`\alpha_3`$ (say) the unique minimum.

Let $`t\to1`$. Then all weight goes to the sets $`\{1,2,3\}\cup L`$, and $`p_l`$ for $`l\gt3`$ converges to a limit $`p_l^*\lt1`$. Two plays, one win wanted. Consider the chance that both plays fail, without the common term $`(1-b)^2`$. The plays 3 and $`l`$ give $`-(1-b)d(t+p_l)+d^2p_{3l}`$. The plan (1, 2) gives $`-2(1-b)dt+d^2p_{12}`$. As $`t\to1`$ the difference tends to

```math
d(1-b)(1-p_l^*)-d^2(1-p_l^*)=d(1-a)(1-p_l^*)\gt0.
```

So for $`t`$ near 1 a plan with 3 and $`l\gt3`$ is worse than (1, 2). So are (3, 1), (3, 2) and (3, 3), by Lemma 3. Hence arm 3 has positive regret at this state, where 1, 2, 3 are the likeliest arms. Raise the tilt of arm 3 slightly to make it the unique one. ∎

**What (HTP) says about pairs.** Let $`v\to0`$. The numbers $`w_{ij}=W(\{i,j\})/(W(\{i\})W(\{j\}))`$ satisfy $`w_{ij}\ge\min(w_{ik},w_{jk})`$ for all $`i,j,k`$. So they come from a tree (an ultrametric), with "closer" arms more positively related.

## 7. Several plays per round

Now a play is a *round*: $`r`$ different arms are played, and their results are seen together at the end of the round. The goal still depends only on the total pay-off of all plays. The prior is of type (P) with odds $`w_j`$. *The rule* plays $`r`$ arms with the largest current odds. (For Theorem D these are also the arms most likely to be good, see [section 1 of the earlier proof](../feldman-bandit-many-arms/proof.md#1-statement), "Largest $`p_j`$ and most likely to be good".)

### 7.1 Four rounds of two arms: the rule can fail

**Theorem C.** Three arms, exactly one of them bad: arm 1, 2, 3 is the bad one with chance 1/8, 3/8, 1/2. A good arm wins with chance 5/6, a bad one with chance 1/3. Two arms are played in each of four rounds, and at least 3 wins (of 8 plays) are wanted. The two arms most likely to be good are 1 and 2, without a tie. But with the best continuation

| First round | Chance of at least 3 wins |
|---|---|
| arms 1 and 2 (the rule) | 1114026/1119744 = 185671/186624 |
| arms 1 and 3 | **1114033/1119744** |
| arms 2 and 3 | 1113014/1119744 |

*Proof.* A finite computation with exact fractions, done twice from the definition: [checks/batch_examples.py](checks/batch_examples.py) (dynamic programming) and [checks/rounds_tree.cpp](checks/rounds_tree.cpp) (the plain game tree with integers). ∎

The gap is only 7/1119744. A larger one: chances 1/9, 3/9, 5/9 to be the bad arm, good 6/7, bad 2/7, same goal. Then the start with arms 1 and 2 gives 51716544/51883209, and arms 1 and 3 give 51717184/51883209.

### 7.2 Two rounds: the rule is optimal

**Theorem D.** Let the prior have type (P), and let (C) hold. Let there be two rounds, with $`r_1`$ plays in the first and $`r_2`$ in the second ($`1\le r_1,r_2\le m`$, not necessarily equal). Then the rule is optimal, for all $`m,F,G,u`$.

*Proof.* As in [section 3 of the earlier proof](../feldman-bandit-many-arms/proof.md#3-removing-the-two-restrictions) we may assume that $`g\gt0`$ and that all odds are finite. (The approximation there changes neither the order of the odds nor the kind of prior, and there are finitely many first rounds.) All integrals are against $`\mu`$, and $`f,g`$ are the densities. Let $`W(K)=c_{|K|}\prod_{j\in K}w_j`$.

*One round.* If $`S`$ is played, the value is $`\sum_KW(K)\Phi(|K\cap S|)`$, where $`\Phi(j)`$ is $`E\,\phi`$ of $`u`$ plus $`j`$ pay-offs of law $`F`$ and $`r-j`$ of law $`G`$. By (C), $`\Phi`$ is nondecreasing. Let $`S=T\cup\{a\}`$ and $`S'=T\cup\{b\}`$, and write $`a\ge b`$ also for the odds. The sets $`K`$ with $`a,b`$ both in $`K`$ or both not in $`K`$ give the same for $`S`$ and $`S'`$. Pair the others; the sum is over $`K'`$ without $`a,b`$:

```math
\mathrm{value}(S)-\mathrm{value}(S')=\sum_{K'}[W(K'\cup a)-W(K'\cup b)]\,[\Phi(|K'\cap T|+1)-\Phi(|K'\cap T|)]\ge0,
```

as $`W(K'\cup a)-W(K'\cup b)=c_{|K'|+1}(a-b)\prod_{j\in K'}w_j\ge0`$. Such exchanges lead from any set to a set of $`r`$ likeliest arms. Sets that differ by arms of equal odds have the same value.

*Two rounds.* Again it is enough to compare the first rounds $`S=T\cup\{a\}`$ and $`S'=T\cup\{b\}`$ with $`a\ge b`$, $`|T|=r_1-1`$. After $`S'`$, with results $`X_T`$ for $`T`$ and $`x`$ for $`b`$, let $`R=R(X_T,x)`$ be a set of $`r_2`$ likeliest arms; this is optimal by the first part. Its odds are $`a`$, $`b\rho(x)`$ and those of the other $`m-2`$ arms, updated by $`X_T`$ only. Let $`\tau`$ exchange the names $`a`$ and $`b`$.

Strategy $`s'`$: play $`S'`$, then $`R(X_T,x)`$. Strategy $`s`$: play $`S`$, then $`\tau R(X_T,x)`$, where $`x`$ is now the result of $`a`$. Let $`V_K`$ be the value when $`K`$ is the true set of good arms. By symmetry $`V_K(s')=V_{\tau K}(s)`$. So

```math
\mathrm{value}(s)-\mathrm{value}(s')=\sum_{K'}[W(K'\cup a)-W(K'\cup b)]\,D(K'),\qquad D(K')=V_{K'\cup a}(s)-V_{K'\cup b}(s).
```

The first factor is $`\ge0`$ as before. **Claim:** $`D(K')\ge0`$ for every $`K'`$. Then $`\mathrm{value}(S)\ge\mathrm{value}(s)\ge\mathrm{value}(s')=\mathrm{value}(S')`$.

Fix $`K'`$ and $`X_T`$. The law of $`X_T`$ is the same for $`K'\cup a`$ and $`K'\cup b`$. Order the other $`m-2`$ arms by their updated odds, $`o_1\ge o_2\ge\dots`$. Let $`Q`$ be the first $`r_2-1`$ of them, $`z`$ the last arm of $`Q`$, $`Q^-`$ the set $`Q`$ without $`z`$, and $`z'`$ the arm after $`Q`$ (if they exist). In ties we may choose $`R`$ as we like, since the value of $`s'`$ does not depend on it. Write $`\psi(v)`$ for $`\phi(u+\text{results of }T+\text{results in round 2 of the fixed common arms}+v)`$, averaged over the latter with their laws under $`K'`$. By (C), averaged,

```math
\int(f-g)(y)\,\psi(v+y)\ge0\qquad\text{for every }v.\qquad\text{(C')}
```

*Case $`r_2=m`$.* All arms are played in round 2, and $`D=\int(f-g)(x)\,[\text{mean of }\psi(x+y+y')]`$ with $`y`$ of law $`F`$ and $`y'`$ of law $`G`$. This is $`\ge0`$ by (C').

*Case A: $`z'`$ exists, and the odds of $`a`$ are smaller than those of $`z'`$.* Let $`H`$ be the set of $`x`$ for which $`b\rho(x)`$ is at least the odds of $`z'`$. For $`x`$ in $`H`$ take $`R=Q\cup\{b\}`$, otherwise $`R=Q\cup\{z'\}`$. So under $`s`$ arm $`a`$ is played again if $`x`$ is in $`H`$, and otherwise $`z'`$ is played. Let $`\varepsilon`$ be the density of $`z'`$ ($`f`$ or $`g`$, depending on $`K'`$). Then

```math
D=\int_H\!\int[f(x)f(y)-g(x)g(y)]\,\psi(x+y)+\int_{H^c}\!\int[f(x)-g(x)]\,\varepsilon(y)\,\psi(x+y)
```
```math
=\int\!\int[f(x)-g(x)]\,\varepsilon(y)\,\psi(x+y)+\int_H\!\int\bigl\{f(x)[f(y)-\varepsilon(y)]+g(x)[\varepsilon(y)-g(y)]\bigr\}\,\psi(x+y).
```

For $`\varepsilon=f`$ the braces are $`g(x)[f-g](y)`$, and for $`\varepsilon=g`$ they are $`f(x)[f-g](y)`$. So $`D\ge0`$ by (C').

*Case B: $`a`$ is at least $`z'`$ (or $`z'`$ does not exist), and either $`z`$ exists and has larger odds than $`a`$, or $`r_2=1`$.* Let $`H`$ be the set of $`x`$ with $`b\rho(x)\ge a`$. For $`x`$ in $`H`$ take $`R=Q\cup\{b\}`$, otherwise $`R=Q\cup\{a\}`$. Under $`s`$: $`a`$ again if $`x`$ is in $`H`$, otherwise $`b`$. So

```math
D=\int_H\!\int[f(x)f(y)-g(x)g(y)]\,\psi(x+y)+\int_{H^c}\!\int[f(x)g(y)-g(x)f(y)]\,\psi(x+y).
```

The integral of $`[f(x)g(y)-g(x)f(y)]\psi(x+y)`$ over all $`x,y`$ is 0, since $`\psi(x+y)`$ is symmetric. So the second term is minus the same integral over $`x`$ in $`H`$, and

```math
D=\int_H\!\int[f(x)+g(x)]\,[f(y)-g(y)]\,\psi(x+y)\ge0.
```

*Case C: $`z`$ exists, $`r_2\lt m`$, and $`a`$ is at least $`z`$.* Let $`H`$ be the set of $`x`$ for which $`b\rho(x)`$ is at least the odds of $`z`$. For $`x`$ in $`H`$ take $`R=Q^-\cup\{a,b\}`$, otherwise $`R=Q\cup\{a\}`$. (Here $`z'`$ is never needed.) Let $`\varepsilon`$ be the density of $`z`$, and let $`\psi`$ belong to $`Q^-`$. Under $`s`$: both $`a`$ and $`b`$ if $`x`$ is in $`H`$, otherwise $`b`$ and $`z`$. So

```math
D=\int_H\!\iint[f(x)-g(x)]\,f(y)\,g(y')\,\psi(x+y+y')+\int_{H^c}\!\iint[f(x)g(y)-g(x)f(y)]\,\varepsilon(y')\,\psi(x+y+y').
```

As in case B, the second term equals the integral over $`x`$ in $`H`$ of $`[g(x)f(y)-f(x)g(y)]\,\varepsilon(y')\,\psi`$. If $`\varepsilon=f`$, exchange $`y`$ and $`y'`$ in the term $`f(x)f(y)g(y')`$ of the first integral. It cancels $`-f(x)g(y)f(y')`$, and

```math
D=\int_H\!\iint g(x)\,f(y)\,[f(y')-g(y')]\,\psi(x+y+y')\ge0.
```

If $`\varepsilon=g`$, then $`-g(x)f(y)g(y')`$ cancels, and $`D=\int_H\!\iint f(x)\,g(y')\,[f(y)-g(y)]\,\psi(x+y+y')\ge0`$.

The cases cover everything: if $`r_2\lt m`$, then $`a`$ is below $`z'`$, or between $`z'`$ and $`z`$, or at least $`z`$. ($`z'`$ exists if $`r_2\le m-2`$, and $`z`$ exists if $`r_2\ge2`$.) ∎

*Remark.* For three rounds the inequality $`D(K')\ge0`$ is false for single $`K'`$, already for $`r=1`$: after a bad start with $`b`$ the rule stays with $`a`$, and then "$`a`$ is good" is the better case. So a proof for three rounds needs the weights.

### 7.3 Three rounds of two of three arms: the rule is optimal (computer-assisted)

**Theorem E.** Let $`m=3`$, let the prior have type (P), and let (C) hold. With three rounds of two plays each the rule is optimal, for all $`F,G,u`$.

So Theorem C is a smallest case. With equal rounds of $`r`$ plays, $`m=2`$ and $`r=1`$ are covered by the [theorem of the earlier page](../feldman-bandit-many-arms/proof.md#1-statement), and $`r=m`$ is trivial. So $`m=3`$, $`r=2`$ is the smallest pair $`(m,r)`$ that can fail. There two or three rounds never fail (Theorems D and E), but four can. We do not know whether three equal rounds can fail for $`m\ge4`$.

*Proof.* As before we may take $`f,g\gt0`$ and all odds in $`(0,\infty)`$, by approximation. After the first round the rule is optimal by Theorem D. The first round is decided by which arm rests. Let $`a\ge b`$ be the odds of two arms, $`t`$ those of the third. It is enough to show: "$`a`$ and $`t`$, then the rule" is at least as good as "$`b`$ and $`t`$, then the rule".

*Splitting.* The two strategies do not depend on the constants $`c_0,\dots,c_3`$ of the prior, and their values are linear in the prior. So it is enough to treat each $`c_j`$ alone. For $`c_0`$ and $`c_3`$ all strategies have the same value.

*One good arm ($`c_1`$).* The weights are the odds. Lemma 1 holds with rounds too: a strategy with rounds is a special strategy, and the plays of a round may be put in any order. Its factor $`c(\dots)`$ is $`\ge0`$ and depends on the 5 cards belonging to $`X_1,\dots,X_5`$ only through the sum of the $`X_t`$. So it is enough to show, for every deck of five cards $`\gt0`$ in random order, that the expected total gain is at least as large for the first strategy. Here a play of arm $`i`$ gains the current weight of $`i`$ and then multiplies it by the next card (no card after the last play), and the rule rests an arm of smallest weight in each round.

*One bad arm ($`c_2`$).* Exchange the names "good" and "bad", $`F`$ and $`G`$, and $`\phi`$ and $`-\phi`$. (C) stays true. Now exactly one arm is "good", with odds $`v_i=1/w_i`$, and the value is to be minimised. By Lemma 1 we need: for every deck of 5 cards $`\gt0`$ the expected total *cost* of the first strategy is at most that of the second. Here a play costs the current weight $`v_i`$ of its arm, and the rule rests an arm of largest weight. Now $`a\le b`$ for the weights.

*Three cards are enough.* Serve the common arm first. Its gain and its card are the same in both strategies. Let $`T`$ be its new weight. Then $`a`$ (or $`b`$) gains and gets a card $`u`$. In the second round the rested arm gets nothing, and the played arms $`i,j`$ gain and get cards $`x`$ and $`y`$. In the third round two of three weights are gained; the cards of this round do not matter, as the first gain comes before its card, and that card does not touch the other arm. So for fixed $`T`$ the difference of the totals depends on $`u,x,y`$ only, and the average is over the ordered triples of the four cards that are left. It is enough to average over the six orders of three given cards. Let $`\mathrm{lo}=\min`$ for gains and $`\mathrm{lo}=\max`$ for costs. Put $`m_1=\mathrm{lo}(au,b,T)`$ and $`G_1=\mathrm{lo}(ix,jy,m_1)`$, where $`i,j`$ are the two other weights, and $`m_2,G_2`$ in the same way for $`(a,bu,T)`$. After exchanging $`x`$ and $`y`$ in half of the terms the difference is

```math
D(u,x,y)=(a-b)u+x\,[(a-b)(u-1)-m_1+m_2]-G_1+G_2.
```

```math
\mathrm{lo}=\min,\ a\ge b:\quad\text{the sum of }D\text{ over the six orders is}\ge0.\qquad\text{(I1)}
```
```math
\mathrm{lo}=\max,\ a\le b:\quad\text{the sum is}\le0.\qquad\text{(I2)}
```

*The two inequalities.* By scaling $`T=1`$, and let $`u_1\le u_2\le u_3`$ be the cards. In the logarithms of $`(a,b,u_1,u_2,u_3)`$ every comparison of two weights is a linear inequality. The program [checks/three_rounds.py](checks/three_rounds.py) cuts the space (four starting cones, by the signs of $`\log u_2`$ and $`\log a`$) by such hyperplanes until every $`\mathrm{lo}`$ is decided. The sum is then a polynomial with integer coefficients. It is written explicitly as a sum with positive coefficients of terms of three kinds:

* a monomial;
* $`p-q`$ with $`p\ge q`$ on the cone;
* $`p+s-q-r`$ with $`ps=qr`$, $`p\ge q`$ and $`p\ge r`$ on the cone, which is $`(p-q)(p-r)/p`$.

This gives 2525 cones for (I1) and 2525 for (I2). The certificates are [checks/three_rounds_cert_1.json](checks/three_rounds_cert_1.json) and [checks/three_rounds_cert_2.json](checks/three_rounds_cert_2.json). The program [checks/check_three_rounds.py](checks/check_three_rounds.py), written separately, plays the last two rounds symbolically on every cone and verifies the identities with fractions. It accepts $`p\ge q`$ only with exact nonnegative multipliers for the inequalities on the path (79,091 and 79,177 of them). ∎

### 7.4 Rounds of unequal size

With rounds of different sizes, fixed in advance, the rule can fail in the card game of Lemma 1 ([checks/unequal_examples.py](checks/unequal_examples.py), exact, two programs):

* $`m=3`$, rounds of 2, 2, 1, 2 plays, independent arms with odds 8, 1/10, 1/20, cards 1/9 (three times), 2/9 (twice), 4: the start with arms 1 and 2 gives 6872734507/354294000, the start with arms 1 and 3 gives 6872993311/354294000.
* $`m=4`$, rounds of 1, 3, 1 plays, exactly two good arms, odds 9, 6, 5, 1, cards 1/3 (twice), 1/9 (twice): arm 1 gives 15213/81, arm 2 gives 15215/81.

These are statements about the card game. They are not translated into laws $`F,G`$ and a goal $`\phi`$.

## 8. More than two kinds of arms

Now arms win or lose. Arm $`i`$ wins with an unknown chance $`p_i`$. The vector $`(p_1,\dots,p_m)`$ has any known joint law, and given it all plays are independent. The rule plays an arm with the largest chance to win now. "Exchangeable" means that the joint law does not change under permutations of the arms. This covers known chances in random order, and independent arms with a common prior.

**Theorem F.** Let the arms be exchangeable, $`m\ge2`$.

* (a) For $`n\le3`$ plays the rule (any choice in ties) maximises $`P(\text{at least }k\text{ wins})`$ for every $`k`$. Hence it maximises $`E\,\phi(\text{number of wins})`$ for every nondecreasing $`\phi`$.
* (b) For every $`n`$ it maximises $`P(\text{at least one win})`$ and $`P(\text{all }n\text{ plays win})`$.
* (c) For $`n=4`$ it can fail for $`k=2`$ and $`k=3`$: three arms with the chances 1, 2/3, 0 in random order. For $`k=2`$ the optimum is 1 and the rule reaches 241/243. For $`k=3`$ the optimum is 188/243 and the rule reaches 187/243.

Part (b) is a short corollary of Muirhead's inequality ([Proc. Edinburgh Math. Soc. 21 (1902), 144–162](https://doi.org/10.1017/s001309150003460x)). We print the two lines of it that are needed.

**Muirhead's step.** Let $`z=(z_1,\dots,z_m)\ge0`$ be exchangeable and bounded, and let $`n_i\gt n_j`$. Moving one play from $`i`$ to $`j`$ does not raise $`E\prod_lz_l^{n_l}`$.

*Proof.* Put $`\delta=n_i-n_j\ge1`$. Average over the exchange of $`z_i`$ and $`z_j`$. The old average minus the new one is

```math
\tfrac12\,E\Bigl[(z_iz_j)^{n_j}\,(z_i^{\delta-1}-z_j^{\delta-1})(z_i-z_j)\prod_{l\ne i,j}z_l^{n_l}\Bigr]\ge0.\qquad\text{(6)}
```

Both differences have the same sign. ∎

*Proof of (b).* Write $`q_i=1-p_i`$. For "all plays win" only the history without a loss counts. So a strategy is a list of play numbers $`n_1+\dots+n_m=n`$, with value $`E\prod p_i^{n_i}`$. By (6) this is largest for $`(n,0,\dots,0)`$, and after wins only the most-played arm is likeliest to win. So staying with it is what the rule does, and it is optimal. For "at least one win" only the history without a win counts, and we minimise $`E\prod q_i^{n_i}`$. By (6) the least-played arm is likeliest to win. Always playing it makes the numbers as equal as possible, and this gives the smallest value.

*Ties.* Suppose another arm ties with this choice and leads to exponents that are not a permutation of the same list. After $`t\ge1`$ wins the lists are $`(t+1,0,\dots,0)`$ and $`(t,1,0,\dots,0)`$. The difference of the averages is half the average of $`(p_i^t-p_j^t)(p_i-p_j)`$, so all entries are equal for almost every vector. After losses only, the levels are $`c`$ and $`c+1`$, and the difference is half an average of $`q_i^cq_j^c(q_i-q_j)^2`$ times the powers of the other arms. If it is 0 for a vector whose entries are not all equal, then some entry is 0 ($`c\ge1`$), or fewer entries are nonzero than either list has positive exponents ($`c=0`$), so all monomials of both lists vanish. So for almost every vector either all entries are equal, or both averages are 0. In the first case only the total number of plays matters from then on. In the second case all later values are 0 for both choices. So the tied choice has the same value. ∎

*Proof of (a).* $`n=1`$ is clear, and $`n=2`$ is (b). Let $`n=3`$; $`k=1`$ and $`k=3`$ are (b). Let $`k=2`$. The last play is right for the rule by definition. All first plays are equal; let it be arm 1.

*After a win of arm 1* we want one more win in two plays, so we minimise $`E\,p_1q_iq_j`$. The rule plays arm 1, as $`E\,p_1p_1\ge E\,p_1p_2`$, and then the best $`j`$. So it reaches the minimum over all $`E\,p_1q_1q_j`$. The other pairs $`\{i,j\}`$ do not contain 1. For them

```math
E\,p_1q_2q_3-E\,p_1q_1q_2=E\,q_1^2q_2-E\,q_1q_2q_3\ge0,\qquad E\,p_1q_2^2-E\,p_1q_1q_2=E\,q_2^2-E\,q_1q_2\ge0.
```

(In the second formula $`E\,q_1q_2^2=E\,q_1^2q_2`$ cancels.) If arms 1 and 2 tie, then $`E(p_1-p_2)^2=0`$, all chances are equal, and nothing depends on the choice.

*After a loss of arm 1* we want two wins, so we maximise $`E\,q_1p_ip_j`$. The rule plays an arm other than 1, say 2, as $`E\,q_1p_2-E\,q_1p_1=E\,p_1^2-E\,p_1p_2\ge0`$, and then the best $`j`$. So it reaches the maximum over all $`E\,q_1p_2p_j`$. Only $`i=j=1`$ is left out, and

```math
E\,q_1p_2^2-E\,q_1p_1^2=E\,p_1^3-E\,p_1p_2^2\ge0.
```

Ties are treated as before. "At least $`k`$ wins" for every $`k`$ gives every nondecreasing $`\phi`$, since the rule does not depend on $`k`$. ∎

*Proof of (c).* A finite computation, by two programs: [checks/many_laws.py](checks/many_laws.py). ∎

We scanned the 70 cases $`(x/d,y/d,z/d)`$ with $`d\ge x\gt y\gt z\ge0`$ and $`d\le6`$ (64 different triples), with the luckiest choice in ties. There is no failure for $`n=4`$ with $`k=1,4`$, as proved. 8 cases (7 different triples) fail for $`k=2`$, and 3 cases (2 different triples) for $`k=3`$.

**One arm is different, its law unknown.** If the special arm is not better (or worse) for sure, the rule can fail at once. Two arms; arm 1 is the special one with chance 1/3, arm 2 with chance 2/3. The special arm always wins or never wins, with chance 1/2 each. The other wins with chance 3/5. Two plays, two wins wanted. Arm 1 is likelier to win now (17/30 against 16/30). The rule reaches 61/150, and playing arm 2 twice reaches 68/150.

If all possible laws of the special arm are better than the common law, the rule can still fail: common chance 0, special chance 4/5 or 1/5 with weights 1:5, arm 1 special with chance 1/3, three plays, two wins wanted. The optimum is 43/250, and the rule reaches 59/375.

## 9. Optional stopping

The player may stop before any play and then gets $`\phi(\text{current fund})`$. "The rule" now means: in every state either stop or play an arm most likely to be good, whichever is better.

**Simple cases, all priors (P).** If $`E\,\phi(u+X^G)\ge\phi(u)`$ and $`E\,\phi(u+X^F)\ge\phi(u)`$ at all funds that can occur, one more play never hurts. So stopping can be dropped, and the [theorem of the earlier page](../feldman-bandit-many-arms/proof.md#1-statement) applies. If both are $`\le\phi(u)`$ at all funds that can occur, stopping at once is optimal. The interesting case is $`E\,\phi(u+X^F)\gt\phi(u)\gt E\,\phi(u+X^G)`$.

**Theorem G (independent arms, constant attitude to risk).** Let the arms be independent, arm $`i`$ good with chance $`p_i`$. Let $`\phi(u)=u`$, or $`\phi(u)=\exp(lu)`$, or $`\phi(u)=-\exp(-lu)`$, with $`l\gt0`$. Let $`|X|`$, $`\exp(lX)`$ or $`\exp(-lX)`$ respectively have finite expectation for $`X=X^F`$ and $`X=X^G`$, and let (C) hold for this $`\phi`$. Then with optional stopping and at most $`n`$ plays the rule is optimal, for all $`m,n,p`$.

More exactly, if $`E\,\phi(u+X^F)\gt\phi(u)\gt E\,\phi(u+X^G)`$, there are thresholds $`\infty=\theta_0\gt\theta_1\ge\theta_2\ge\dots\gt0`$ for the odds $`w=p/(1-p)`$, such that with $`n`$ plays left it is best to stop if all odds are $`\le\theta_n`$, and otherwise to play an arm with the largest odds. $`\theta_n`$ does not depend on $`m`$.

(For these three $`\phi`$ the condition does not depend on $`u`$. In the other cases no finite positive threshold is needed: by (C) either one more play never hurts, or stopping at once is optimal.)

We make no claim that Theorem G is new; see [PRIOR_WORK.md](PRIOR_WORK.md).

### 9.1 Outside the theorem the rule can fail

These are exact examples, each by two programs ([checks/stop_examples.py](checks/stop_examples.py)).

* *Other $`\phi`$,* independent arms, pay-offs $`+1`$ and $`-1`$, five plays, start at fund 0. Convex: $`\phi(u)=\max(u+2,0)`$, win chances 2/3 (good) and 1/3 (bad), $`p=(2/9,1/3)`$: the optimum is 1489/729 = 4467/2187, the rule reaches 4466/2187. Concave: $`\phi(u)=\min(u,1)`$, win chances 4/5 and 2/5, $`p=(1/3,1/2)`$: the optimum is 2837/9375, the rule reaches 2804/9375. So neither concave nor convex $`\phi`$ is enough for pay-offs $`\pm1`$.
* *Other priors,* $`\phi(u)=-\exp(-u)`$, exactly one good arm of three, with chances 1/2, 1/4, 1/4, and three plays. The good arm always gains $`\log20`$. A bad arm gains $`\log20`$ or loses $`\log6`$, with chance 1/2 each. The smallest expected cost $`E\exp(-\text{fund})`$ is 1307/6400, and the rule reaches 33/160 = 1320/6400.

For $`\phi(u)=u`$ and $`\phi(u)=\exp(lu)`$ and all priors (P) we found no failure; see [CONJECTURES.md](CONJECTURES.md).

### 9.2 Proof of Theorem G

**Setting.** In all three cases $`\phi(u+x)-\phi(u)`$ is a positive factor, depending on $`u`$ only, times a function of $`x`$. So we may use values relative to the fund. Put $`\sigma=0,1,-1`$ and $`M(x)=1,\exp(lx),\exp(-lx)`$ in the three cases. As in [section 2 of the earlier proof](../feldman-bandit-many-arms/proof.md#2-proof-if-g--0-almost-everywhere-and-all-p_j--1) let $`g\gt0`$, all $`p_j\lt1`$ and $`\rho=f/g`$. Let $`\hat g=gM`$, a positive measure. Let $`E(w)=\prod_j(1+w_j)`$. The unnormalised value with $`n`$ plays left is $`V_n`$, with $`V_0=\sigma E`$ and $`V_{n+1}=\max(\sigma E,\max_iU^i_n)`$, where

```math
U^i_n(w)=I_i(w)+\int V_n(w\text{ with }w_i\rho)\,d\hat g.
```

Here $`I_i`$ is the unnormalised expected pay-off of the play if $`\phi`$ is linear, and $`I_i=0`$ otherwise. Subtract $`\sigma E`$: put $`v_n=V_n-\sigma E\ge0`$ and $`q^i_n=U^i_n-\sigma E`$. Then $`v_0=0`$, $`v_{n+1}=\max(0,\max_iq^i_n)`$, and

```math
q^i_n(w)=(\gamma w_i-\kappa)\prod_{j\ne i}(1+w_j)+\int v_n(w\text{ with }w_i\rho)\,d\hat g,\qquad\text{(9.1)}
```

where $`\gamma`$ is the relative expected gain of one play of a good arm and $`-\kappa`$ that of a bad arm. (C) says $`\gamma\ge-\kappa`$. By the simple cases let $`\gamma\gt0`$ and $`\kappa\gt0`$.

**One arm.** Let $`h_n(a)=\gamma a-\kappa+\int v_n(a\rho)\,d\hat g`$ for the game with one arm of odds $`a`$. By induction $`v_n`$ (one arm) is continuous, nondecreasing in $`a`$ and in $`n`$, and $`v_n(0)=0`$. So $`h_n`$ is continuous and strictly increasing, $`h_n(0)=-\kappa\lt0`$, and $`h_n(a)\ge\gamma a-\kappa`$. Let $`\theta_{n+1}`$ be its zero, and $`\theta_0=\infty`$. In particular $`\theta_1=\kappa/\gamma`$. As $`h_n`$ is nondecreasing in $`n`$, $`\theta_n`$ is nonincreasing. With one arm, $`v_n(a)=0`$ if and only if $`a\le\theta_n`$.

**(Fac)** *If $`w_j=t\le\theta_n`$, arm $`j`$ can be left out: $`v_n(w)=(1+t)\,v_n(w\text{ without }j)`$, and for $`i\ne j`$, $`q^i_{n-1}(w)=(1+t)\,q^i_{n-1}(w\text{ without }j)`$.*

First a bound, for one arm with odds $`a`$ next to any other arms $`y`$:

* linear: $`v_n(a,y)\le(1+a)\,v_n(y)+v_n(a)\,E(y)`$;
* $`\sigma=1`$: $`V_n(a,y)\le V_n(a)\,V_n(y)`$;
* $`\sigma=-1`$: $`|V_n(a,y)|\ge|V_n(a)|\,|V_n(y)|`$.

We use induction on $`n`$. For stopping it is clear, as $`E(a,y)=(1+a)E(y)`$. If the first play is arm $`a`$, insert the bound for $`n-1`$ with $`a\rho`$ in place of $`a`$. The factors that belong to $`y`$ do not change, and $`v_{n-1}(y)\le v_n(y)`$. In the linear case use also $`\int(1+a\rho)\,g=1+a`$. A first play in $`y`$ is the same with exchanged roles.

If $`a=t\le\theta_n`$, then $`v_n(t)=0`$, that is, $`V_n(t)=\sigma(1+t)`$, and the bound says $`v_n(t,y)\le(1+t)\,v_n(y)`$. The other direction is clear, since arm $`j`$ can be ignored. This is the first claim. The second follows from (9.1), as $`t\le\theta_n\le\theta_{n-1}`$. ∎

**Consequences.** $`v_n(w)=0`$ if and only if all $`w_j\le\theta_n`$ (if $`w_j\gt\theta_n`$, playing arm $`j`$ alone gives a positive value). If all odds other than the own ones are $`\le\theta_{n+1}`$, then

```math
q^{\mathrm{own}}_n(w)=h_n(\mathrm{own})\prod_{\mathrm{others}}(1+w_j).\qquad\text{(9.2)}
```

**Regrets.** Let $`R_n(\mathrm{own};\mathrm{others})=v_{n+1}-q^{\mathrm{own}}_n\ge0`$, and $`P_n=\max_iq^i_n-q^{\mathrm{own}}_n`$. If some odds are $`\gt\theta_{n+1}`$, then $`R_n=P_n`$. If not, $`R_n=-q^{\mathrm{own}}_n`$. The claims for every $`n`$, with the notation of the earlier proof (own odds, one rival, other odds $`T`$), are:

* **($`\mathrm{Rule}_n`$)** $`\max_iq^i_n`$ is attained by an arm with the largest odds.
* **($`\mathrm{Mono}_n`$)** $`R_n`$ is nonincreasing in the own odds and nondecreasing in each of the other odds.
* **($`\mathrm{Cross}_n`$)** If $`A\le B'`$ and $`A'\le B`$, then $`T\mapsto R_n(A;B,T)-R_n(B';A',T)`$ is nondecreasing in each entry, as long as all entries are $`\le B'`$.

The interchange identity holds with stopping: "$`k`$, then $`i`$, then optimal" and "$`i`$, then $`k`$, then optimal" have the same value, and the loss from fixing the second play is the regret $`R_n`$, in which $`v_{n+1}`$ contains the option to stop. So, with $`a=w_i`$ and $`b=w_k`$,

```math
q^k_{n+1}-q^i_{n+1}=\int[R_n(a;b\rho,T)-R_n(b;a\rho,T)]\,d\hat g.\qquad\text{(9.3)}
```

**$`\mathrm{Rule}`$.** For $`n=0`$, $`q^k_0-q^i_0=(\gamma+\kappa)(b-a)\prod_T(1+t)`$ by (9.1). For $`n+1`$ use (9.3) and $`\mathrm{Mono}_n`$: if $`b\ge a`$, the integrand is $`\ge0`$, because going from $`R_n(b;a\rho,T)`$ to $`R_n(a;b\rho,T)`$ lowers the own odds and raises those of the rival.

**$`\mathrm{Mono}_n`$,** given $`\mathrm{Rule}_n`$, and for $`n\ge1`$ $`\mathrm{Mono}_{n-1}`$ and $`\mathrm{Cross}_{n-1}`$. $`P_n`$ is monotone in this sense: for $`n=0`$ by the formula just given, and for $`n\ge1`$ by (9.3) and the argument for $`\mathrm{Mono}_{n+1}`$ in the [step of the earlier proof](../feldman-bandit-many-arms/proof.md#step-from-n-to-n1), word for word. (That argument uses only who leads, the identity, and $`\mathrm{Mono}`$ and $`\mathrm{Cross}`$ with one play less.) In the region where all odds are $`\le\theta_{n+1}`$, (9.2) gives $`R_n=-h_n(\mathrm{own})\prod_{\mathrm{others}}(1+w_j)`$, where $`-h_n(\mathrm{own})\ge0`$ is nonincreasing in the own odds. This is monotone too. $`R_n`$ is continuous. If one coordinate moves, the line consists of at most two intervals, one in the region and one outside. So $`R_n`$ is monotone along the whole line.

**$`\mathrm{Cross}_n`$,** given $`\mathrm{Rule}_n`$, $`\mathrm{Mono}_n`$, and for $`n\ge1`$ $`\mathrm{Cross}_{n-1}`$. Write $`\theta=\theta_{n+1}`$, $`R_1=R_n(A;B,T)`$ and $`R_2=R_n(B';A',T)`$.

1. *$`\max(A',B')\le\theta`$.* Then $`T\le B'\le\theta`$. By (Fac) both regrets are $`\prod_T(1+t)`$ times the regrets $`R_n(A;B)`$ and $`R_n(B';A')`$ of the game without $`T`$. Their difference $`R_n(A;B)-R_n(B';A')`$ is $`\ge0`$ by $`\mathrm{Mono}_n`$, as $`A\le B'`$ and $`B\ge A'`$. (The game with two arms is the case $`T=0`$, by (Fac).) So the claim holds.
2. *$`A'\le B'`$ and $`B'\gt\theta`$.* The own arm leads in $`R_2`$, and stopping is not best, so $`R_2=0`$, and the claim is $`\mathrm{Mono}_n`$.
3. *$`B'\lt A'`$ and $`A'\gt\theta`$.* Then $`A\le B'\lt A'\le B`$ and $`T\le B'`$. Arm $`B`$ leads in $`R_1`$ and $`A'`$ leads in $`R_2`$, and both are $`\gt\theta`$. So $`R_1=q^B_n-q^A_n`$ and $`R_2=q^{A'}_n-q^{B'}_n`$. For $`n=0`$ the difference is $`(\gamma+\kappa)\,[(B-A)-(A'-B')]\prod_T(1+t)`$, and the bracket is $`\ge0`$. For $`n\ge1`$ insert (9.3) with $`n-1`$ and use $`\mathrm{Cross}_{n-1}`$ for the two brackets, as for $`\mathrm{Cross}_{n+1}`$ in the [step of the earlier proof](../feldman-bandit-many-arms/proof.md#step-from-n-to-n1).

This completes the induction. The rule for stopping is the first consequence of (Fac).

**Zero densities, $`p_j=1`$.** Replace $`G`$ by $`(1-e)G+eF`$ and $`p_j`$ by values $`\lt1`$ that keep the chosen leader a leader, and let $`e\to0`$. The values of all strategies converge uniformly: the pay-off is at most a constant plus $`\sum|x_t|`$, or $`\prod(1+M(x_t))`$, which are integrable, and the laws of the at most $`n`$ results converge in total variation with this weight. So "an arm with the largest $`p`$ has the best play value" passes to the limit. The thresholds are taken in the limit as well; $`\theta_n\gt0`$ stays true because $`h_n(0)=-\kappa\lt0`$. ∎

## 10. Weakest steps, and what the programs do

* **The simultaneous induction with 12 claims in section 3** is the weakest step of Theorem A, above all C1, C2 and Sp. Two AI referees have read it and found no error. [checks/check_claims.py](checks/check_claims.py) tests every claim with exact fractions for decks of up to 3 cards.
* **In Theorem G** it is case 1 of $`\mathrm{Cross}_n`$ and the factor lemma (Fac). They are not in the earlier proof. [checks/stop_claims.cpp](checks/stop_claims.cpp) tests the claims in floating point.
* **Theorem E** depends on a computer check: exact, two programs by one AI agent, and a third by the referee.
* **Finite computations that belong to a proof:** Theorem C, Theorem E, Theorem F (c), and the examples in 7.4, 8 and 9.1. All other runs only test statements that are proved on paper. They do not replace the proofs.
