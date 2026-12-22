# Unbounded multiplicity of minimum voting weights at fixed type count

## Problem and conventions

Josep Freixas and Sascha Kurz, [*On minimum integer representations of weighted games*](https://doi.org/10.1016/j.mathsocsci.2013.10.005), Mathematical Social Sciences 67 (2014), 9–22, [author version v2, p. 14, Conjecture 3.8](https://arxiv.org/pdf/1103.0868#page=14), state

> Each weighted game with $`t`$ equivalence classes of voters can have at most $`t-2`$ different minimum sum representations preserving types.

We use their Definitions 2.1, 2.3, 2.7, 2.10 and 2.12. A coalition wins when its weight is at least the quota. We use nonnegative integer weights and a positive integer quota. Two voters have the same type if substituting either into every coalition containing neither gives the same outcome. A type-preserving representation gives equal weights to same-type voters. The minimum is over all such integer representations of the same game, allowing the quota to change and minimizing the total weight of all voters with multiplicity. A loser has weight at most quota minus one. Testing all coalitions is equivalent to system (4) in the paper, since every winner contains a minimal winner and every loser is contained in a maximal loser and weights are nonnegative.

Propositions 3.6–3.7 of Freixas and Kurz already use unit changes on distinguished voters with fixed blocks. Their Lemmas 3.2–3.3 give the closely related two-block lower bound. The 45-voter example, ten of its optima and the three-block inequality were found in a preliminary search for this project. We first classify all optima of that example. Before that comes a smaller example, found by the AI referee, that can be checked by hand. After it we give a separate construction with arbitrarily many choices for each fixed $`t\ge5`$.

## A 20-voter example with exactly five optima

This example and its proof are due to the AI referee ([report, section 3](audit-opus/AUDIT.md)). The proof is written out here in a little more detail.

**Proposition.** Use quota 210, three blocks of respective sizes $`7,6,5`$ and per-voter weights $`30,35,42`$, and two individual voters of weights $`u`$ and $`210-u`$. For $`u=85,86,87,88,89`$ this is one and the same game. It has 20 voters and five types. The minimum total is 840, and these five are the only type-preserving representations that attain it.

**Proof.** *Same game.* A coalition with neither or both individuals has a weight that does not depend on $`u`$. With one individual, the outcome depends on whether the block voters in it weigh at least $`210-u\in\{121,\ldots,125\}`$ or at least $`u\in\{85,\ldots,89\}`$. The block sums $`30x+35y+42z`$ take no value from 121 to 124 and none from 85 to 89. So the outcome is the same for all five values.

*Types.* Take the backgrounds in the following table. They consist of block voters only, and each leaves a spare voter in every block.

| Pair | Background | Background weight |
|---|---|---:|
|30, 35|five of weight 35|175|
|35, 42|one of weight 30, four of weight 35|170|
|42, $`u`$|five of weight 30|150|
|$`u`$, $`210-u`$|three of weight 30|90|

Adding the lighter voter of the pair loses and adding the heavier wins. The same background separates every pair on the two sides of that cut. Voters in the same block have equal weights. So there are exactly five types.

*Lower bound.* Take any type-preserving integer representation, with quota $`q`$ and block weights $`X,Y,Z`$. Each block wins alone and the two individuals together win. Hence $`7X,6Y,5Z\ge q`$, and the individuals have total at least $`q`$. The block counts $`(3,1,2)`$ have weight 209 in the reference game and lose, so

```math
q-1\ \ge\ 3X+Y+2Z\ \ge\ q\left(\frac37+\frac16+\frac25\right)=\frac{209}{210}q .
```

Therefore $`q\ge210`$. The four winning groups are disjoint and contain every voter, so the total is at least $`4q\ge840`$.

*Exactly five.* A total of 840 forces $`q=210`$ and a total of 210 in each of the four groups. This gives the block weights 30, 35, 42 and individual weights $`u`$ and $`210-u`$, where $`u`$ belongs to the individual that is lighter in the reference game. That individual wins with three voters of weight 30 and one of weight 35, which weigh 125, and loses with four voters of weight 30, which weigh 120. So $`85\le u\le89`$. $`\square`$

The program `check20.py` verifies each step. It also lists every representation of the game with total at most 840 by direct enumeration, without using the lower bound, and finds these five. The referee also added 1, 2, 3 and 10 voters to the first block and again found exactly five optima each time, by integer programming. We do not claim that 20 voters is the smallest possible.

## 1. Exactly 32 optima on 45 voters

**Theorem 1.** Use quota $`Q=1292`$, five individual voters of weights
$`(93,161,313,320,405)`$, and three blocks of respective sizes $`4,17,19`$ and per-voter weights $`323,76,68`$. There are eight types. The minimum total is 5168. Exactly 32 type-preserving representations attain it. Each has quota $`Q`$ and the stated block weights.

### Finite test for the game and its types

A profile $`s=(s_1,\ldots,s_5,x,y,z)`$ has binary first coordinates and
$`0\le x\le4,\ 0\le y\le17,\ 0\le z\le19`$, all integers. Every profile is realized by choosing the specified numbers from the disjoint groups. The outcome is constant on the corresponding coalitions. The empty coalition loses, the grand coalition wins, and inclusion cannot lower weight.

Here is a short swap certificate. In increasing weight order the groups have weights
$`68,76,93,161,313,320,323,405`$.
For each consecutive pair take a background containing only block voters, as follows.

| Pair | $`(x,y,z)`$ | Background weight |
|---|---|---:|
|68,76|(0,8,9)|1220|
|76,93|(0,6,11)|1204|
|93,161|(0,0,17)|1156|
|161,313|(0,0,15)|1020|
|313,320|(0,3,11)|976|
|320,323|(3,0,0)|969|
|323,405|(0,0,14)|952|

Every background leaves a spare voter in **every** block. Adding the lighter voter loses and adding the heavier wins. The same background separates any pair straddling that cut. It can avoid any prescribed two voters in distinct groups. Within each block swaps preserve weight. This proves the type assertion.

Write $`u=(u_1,\ldots,u_5)`$ for alternative individual weights. Consider the following finite list specified by inequalities.

```math
\begin{gathered}
(92,160,312,320,404)\le u\le(93,161,315,322,407),\\
\sum_i u_i=1292,\qquad u_1+u_3\le407,\qquad u_2+u_3\le475 . \qquad(1)
\end{gathered}
```

Here is reproducible pseudocode for the entire outcome comparison. The indicator has value 1 for true. All endpoints are inclusive.

~~~text
L = all integer u in the box in (1) satisfying its sum and pair tests
for s in {0,1}^5:
    lo = min(dot(s,u) for u in L)
    hi = max(dot(s,u) for u in L)
    for x in 0..4, y in 0..17, z in 0..19:
        r = 1292 - 323*x - 76*y - 68*z
        check (lo >= r) == (hi >= r)
~~~

The box has 192 rows before filtering. The sum test leaves 34 and the pair tests leave 32. All $`32\cdot5\cdot18\cdot20=57{,}600`$ profile checks pass. The reference vector belongs to (1), so the endpoint test proves equality with its game. The accompanying checker instead computes every row's outcome directly. The Lean proof checks the endpoints by comparing the minimum required $`z`$ for each $`s,x,y`$, with negative requirements truncated to zero. For a partial weight $`v`$ before adding $`z`$, this cut is $`\lfloor\max(1359-v,0)/68\rfloor`$. Its comparison to $`z`$ is equivalent to $`v+68z\ge1292`$.

In particular, starting at $`(92,160,313,320,405)`$ and adding one at any two distinct coordinates satisfies (1), giving ten distinct rows. All rows have total $`4Q`$.

### Lower bound independent of the enumeration

Take **any** type-preserving integer representation of the reference game. Let the quota be $`q`$ and the per-voter block weights $`X,Y,Z`$. Each block alone wins, and the five individuals together win. Thus

```math
4X,\ 17Y,\ 19Z,\ \sum_i u_i\ \ge q .
```

The coalition with block counts $`(1,2,12)`$ and no individuals has reference weight $`323+152+816=1291`$. Consequently

```math
q-1\ \ge X+2Y+12Z\ \ge
q\left(\frac14+\frac2{17}+\frac{12}{19}\right)
=\frac{1291}{1292}q.
```

Hence $`q\ge1292`$. The four disjoint winners partition the electorate, so the total is at least $`4q\ge5168`$. Equality forces $`q=1292`$ and each of the four totals to equal 1292. This fixes the block weights and the sum of the individual weights.

### Exhaustion at equality

With those block weights, adding individual $`i`$ to the left background wins and adding that individual to the right background loses.

| $`i`$ | Winning background | Losing background | Forced interval |
|---:|---|---|---|
|1|(0,14,2)|(2,1,7)|92–93|
|2|(0,14,1)|(2,1,6)|160–161|
|3|(0,12,1)|(0,3,11)|312–315|
|4|(0,11,2)|(3,0,0)|320–322|
|5|(0,9,3)|(0,0,13)|404–407|

Here each background lists only the three block counts. Individuals 1 and 3 with 13 members of the last block lose, and individuals 2 and 3 with 12 members of the last block lose. These give the remaining pair inequalities of (1). Thus (1) is necessary, and the finite test proved sufficiency. This proves Theorem 1. In particular $`32>8-2`$.

## 2. Multiplicity grows at least polynomially for every fixed $`t\ge5`$

**Theorem 2.** For every fixed $`t\ge5`$ there are constants $`C_t>0`$ and $`N_t`$ such that for every $`n\ge N_t`$ some $`n`$-voter weighted game with exactly $`t`$ types has at least $`C_t n^{t-4}`$ distinct minimum-sum type-preserving integer weight vectors, all at a common quota.

**Proof.** Write $`m=t-3\ge2`$. We first construct games with three blocks and $`m`$ individuals. Let

```math
(c,a,b)=(F_{2r},F_{2r+1},F_{2r+2}),\qquad F_0=0,\quad F_1=1,\quad F_{j+2}=F_{j+1}+F_j .
```

Take $`r`$ sufficiently large in terms of $`m`$. These numbers are pairwise coprime by the Euclidean algorithm and $`b=a+c`$. Put

```math
Q=abc,\qquad A=bc,\quad B=ac,\quad D=ab.
```

We have

```math
D-A-B=a^2-ac-c^2=1 . \qquad(2)
```

Indeed $`a^2-ac-c^2`$ changes sign under $`(c,a)\mapsto(a,c+a)`$ and starts at 1 for $`(0,1)`$. Use quota $`Q`$ and blocks of sizes $`a,b,c`$ with respective per-voter weights $`A,B,D`$. Each block has total $`Q`$ and the counts $`(1,1,c-1)`$ give $`Q-1`$.

**A gap in attainable block sums.** If $`0\le x<a,\ 0\le y<b,\ 0\le z<c`$ and

```math
T+Q=xA+yB+zD,
```

then $`T`$ cannot equal any nonnegative integer combination of $`A,B,D`$. Indeed reduction modulo $`a`$ forces the first coefficient of such a combination to be $`x\bmod a`$ because $`A`$ is invertible modulo $`a`$ and $`a`$ divides $`B,D,Q`$. Likewise the other two coefficients must be $`y\bmod b,z\bmod c`$. They would be at least $`x,y,z`$ respectively, making the value at least $`T+Q`$. By (2), replacing the three coefficients by $`x-h,y-h,z+h`$ adds exactly $`h`$ to the sum. As long as these coefficients stay in the same ranges we obtain a whole interval of missing block sums.

**Allocating the individual weights.** Put $`p_i=2i/(m(m+1))`$ for $`1\le i\le m`$. These distinct positive fractions sum to 1. Choose integers $`x_i,y_i,z_i`$ within 1 of

```math
a/m,\qquad b(1-1/m),\qquad cp_i
```

respectively, with column sums $`a,(m-1)b,c`$. This is possible by taking floors and distributing the deficit of each column as unit increases on distinct entries with positive fractional parts. Set

```math
s_i=x_i A+y_i B+z_i D-Q.
```

Then $`\sum_i s_i=Q`$ and $`|s_i/Q-p_i|\le1/a+1/b+1/c\le3/c`$. For large $`r`$, the $`s_i`$ are positive, strictly increasing, each exceeds the largest block weight $`D=Q/c`$, and consecutive differences exceed $`D`$. These assertions follow since $`p_1=p_{i+1}-p_i>0`$ is fixed.

For any nonempty proper set $`S`$ of individuals write $`k=|S|`$, and use a subscript $`S`$ for a sum over $`S`$. Then

```math
s_S+Q=x_S A+\big(y_S-(k-1)b\big)B+z_S D .
```

The three coefficients differ by at most $`m`$ from

```math
ak/m,\qquad b(1-k/m),\qquad c p_S.
```

Let $`\rho=\min(1/m,p_1)>0`$. These three values are at distance at least $`\rho c`$ from both ends of their respective intervals $`[0,a],[0,b],[0,c]`$, since $`p_1\le p_S\le1-p_1`$. For $`\rho c>2m`$, all shifts of integer size

```math
|h|\le H=\lfloor\rho c/2\rfloor
```

leave the modified coefficients strictly between the endpoints. The gap argument therefore excludes **every** $`s_S+h`$ in this range from the nonnegative block sums. It also applies to the complement, with sum $`Q-s_S`$.

**Independent changes.** Choose $`d_1,\ldots,d_{m-1}`$ independently from $`0,\ldots,K`$, where $`K=\lfloor H/(m-1)\rfloor`$, and put $`d_m=-\sum_{i<m}d_i`$. Give individual $`i`$ weight $`s_i+d_i`$. These weights stay positive for large $`r`$, since $`s_i`$ grows proportionally to $`Q`$ and $`|d_i|\le H\le c`$. Every subset shift $`d_S`$ has absolute value at most $`H`$, by bounding the total positive and the total negative changes separately. An empty or full set of individuals has unchanged sum. For every other $`S`$ the threshold required of the blocks moves from $`Q-s_S`$ to $`Q-s_S-d_S`$. The entire closed interval between them is free of attainable block sums by the complement argument. Therefore all choices give the same game, even if extra copies of a block voter are allowed.

**Types.** Check the unshifted weights. Two members of the same block are interchangeable. Two different blocks are distinguished by taking a whole heavier-per-voter block and replacing one voter by a lighter one. An individual and a block voter are distinguished by replacing the individual in the winning set of all individuals with that voter. Finally for $`s_i<s_j`$ take $`\lceil(Q-s_j)/D\rceil`$ voters from the third block. This number is between 0 and $`c`$, and their weight lies in $`[Q-s_j,Q-s_j+D)`$, strictly below $`Q-s_i`$. Adding $`j`$ wins and adding $`i`$ loses. Thus exactly $`m+3`$ types occur.

**Optimality and padding.** Allow any $`P\ge0`$ extra voters in the first block. The witnesses just used can select the original block sizes and include any specified member of a block in the swap. All $`a`$-subsets of the first block win. In any competing type-preserving representation of quota $`q`$ the three block weights are at least $`q/a,q/b,q/c`$, and the individuals total at least $`q`$. The losing profile $`(1,1,c-1)`$ yields

```math
q-1\ge q(1/a+1/b+(c-1)/c)=q(Q-1)/Q
```

by (2). Hence $`q\ge Q`$, and the total is at least $`(4+P/a)q\ge4Q+PA`$, attained by every displayed choice.

For any sufficiently large $`n`$, take the largest $`r`$ for which $`m+a+b+c\le n`$ and set $`P=n-m-a-b-c`$. The next triple has sum less than or equal to four times the present sum, since advancing two Fibonacci steps multiplies each positive term here by at most four. Also $`a+b+c\le6c`$. Thus $`n<m+24c`$, so $`c`$ grows at least linearly in $`n`$ for fixed $`m`$. The first $`m-1`$ weights recover the independent choices. Their number $`(K+1)^{m-1}`$ is bounded below by a positive constant depending only on $`m`$ times $`n^{m-1}`$. This proves the theorem. $`\square`$

## Supplementary finite instances

The following small instances use exactly the change rule above, with the last individual absorbing all decreases. Direct checks supply the outcome and type tests without needing the asymptotic size conditions. Equation (2) and the same lower bound with $`P=0`$ prove optimality.

| Block sizes $`(a,b,c)`$ | Quota | Individual weights before changes | $`K`$ | Optima found by the rule |
|---|---:|---|---:|---:|
|13,21,8|2184|787,1397|4|5|
|34,55,21|39270|5568,6724,11619,15359|2|27|

For each row, use $`Q/a,Q/b,Q/c`$ per block voter. Sort all block sums with repetitions. For each individual subset and each change, the index of the first block sum meeting the threshold (or the length if none does) agrees with the unshifted index. This proves equality for every coalition. The supplementary checker also verifies distinguishing swaps and the arithmetic of the four winners and the loser. This checker does not show that the lists are complete, and they are not. The referee's programs find exactly 9 optima for the first game and exactly 1399 for the second. The value 9 equals the upper bound of section 4.

## 3. Why two blocks behave differently

The next observation limits the same method with two blocks. It does not bound arbitrary games with four types.

**Proposition.** Let $`a,b`$ be coprime positive integers. Fix quota $`Q=ab`$ and two blocks of $`a,b`$ voters of weights $`b,a`$ respectively. Suppose $`m\ge1`$ other individual voters have nonnegative integer weights of fixed sum $`Q-E`$, where $`E\ge0`$ is a sum attainable by the blocks. Among all such representations of any one game, there are at most $`m`$ different individual vectors. This includes $`E=0`$.

**Proof.** Every nonnegative combination of $`a,b`$ of value at most $`Q`$ is attainable within the two capacities. For any integer $`0<h<Q`$, at least one of $`h,Q-h`$ is attainable. Indeed choose $`0\le x<a`$ with $`xb\equiv h\bmod a`$. If $`xb\le h`$, then $`h=xb+(h-xb)`$ is a nonnegative combination. Otherwise $`Q-h=(a-x)b+(xb-h)`$ is one.

Suppose some subset of the individuals has sums $`u<v`$ in two representations, with $`v-u\ge2`$. Choose an integer $`u<h<v`$. If $`Q-h`$ is attainable, adding a block coalition of that weight to the subset loses at $`u`$ and wins at $`v`$. Otherwise $`h`$ is attainable and so is $`E+h`$, since $`E+h\le Q`$. Adding that weight to the complementary subset of individuals wins at $`u`$ and loses at $`v`$. Both contradict equivalence.

Consequently every subset sum varies by at most one. Subtract the coordinatewise minima from all vectors. The resulting binary vectors have common sum $`k`$. Their supports differ by at most one deletion and one insertion, by applying the subset bound to the coordinates where one vector exceeds the other. If there is at most one support we are done. Otherwise take two supports $`R\cup\{i\}`$ and $`R\cup\{j\}`$, with $`|R|=k-1`$ and $`i,j\notin R`$. Any support missing an element of $`R`$ must contain both $`i,j`$ and all but one element of $`R`$ to meet both supports in at least $`k-1`$ places. If no such support exists, all contain $`R`$, giving at most $`m-k+1`$ choices. If one exists, no support containing $`R`$ can use an extra element outside $`R\cup\{i,j\}`$, since it would meet that support in only $`k-2`$ places. All supports are then contained in this $`(k+1)`$-set, giving at most $`k+1\le m`$ choices. $`\square`$

This bound concerns fixed blocks, quota and total with the stated attainability condition. It explains a limitation of the two-block unit changes in the setting of Freixas–Kurz §3.2. The three-block construction in Theorem 2 allows long intervals where both a sum and its complement are missing.

## 4. Matching upper bound within the three-block construction

**Corollary.** In the setting of Theorem 2, even after padding, the number of type-preserving minima is at most $`(1+\min(a,b,c))^{m-1}`$. In particular the order $`n^{t-4}`$ is sharp within this family.

**Proof.** Equality in the lower bound fixes $`q=Q`$, all three block weights and the individual sum $`Q`$, also when $`P>0`$. Write $`c=\min(a,b,c)`$ as in that construction. If two possible weights of one individual differ by more than $`c`$, a multiple $`h`$ of $`c`$ lies strictly between them. Applying the two-block attainability argument to $`h/c`$ and $`ab-h/c`$, then multiplying by $`c`$, realizes at least one of $`h,Q-h`$ by the first two blocks. As in the proposition with $`E=0`$, this distinguishes the representations using the individual or the complementary individuals. Thus each individual ranges over at most $`c+1`$ consecutive integers. The sum fixes the last coordinate once the first $`m-1`$ are chosen. $`\square`$
