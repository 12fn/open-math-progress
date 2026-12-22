# Optimizing the four rules

This supplement improves the leading weight slightly and shows exactly how far the local certificate in [proof.md](proof.md) can go. The rational proof there stands alone.

**Theorem.** There is a constant $`c_*`$ with
```math
2.74621001900<c_*<2.74621001901
```
such that every system of order $`n\ge4`$ satisfies
```math
Z(n)\le C+(c_*-4.09/n)U .
```
The constant $`c_*`$ is the least possible leading coefficient in the family of five-set inequalities defined below. The lower bound is on this method only.

## 1. The family

Use rules 0 through 3 in the proof, with arbitrary constant probabilities $`p_i`$. On a five-set let $`u=U_Y`$. Let $`v_i`$ be twice the sum over roots of expected cost under rule $`i`$ on the other four vertices, minus twice $`C_Y`$. Thus $`v_i=V_i-2C_Y`$ in the notation of the proof.

For each unordered pair of odd four-sets let $`T`$ be the common triple and $`x,y`$ the outsiders. Write $`q`$ for the number of the two minority vertices that are outsiders in their respective sets, and $`l=\alpha_x(T)\alpha_y(T)`$. Define
```math
d=( [q=0],[q=1],[q=2],[q=0] (3[j_x=j_y]-1)).
```
The eight-vector $`D`$ is the sum of $`(d,ld)`$ over these pairs, with entries numbered from 0.

We seek a local bound on every five-set of the form
```math
p\cdot v + H(D)\le 2cu.\qquad\text{(7)}
```
Here $`H`$ may be any sum of nonnegative multiples of the following linear forms, for arbitrary real $`s,t`$ and $`i=0,4`$,
```math
s^2D_i+st D_{i+1}+t^2D_{i+2},\qquad D_{i+3}.
```
Each corresponds to a square in the global argument. The first uses the extension value $`s`$ for minority inside the triple and $`t`$ otherwise. The second uses the vector $`h_x`$ in the proof. Multiply these features by $`\alpha_x(T)`$ for $`i=4`$, and set them to zero for even extensions.

Equivalently these forms allow any Gram matrix on the eight odd extension types (minority position and outsider sign), averaged over relabelling the triple and global reversal. To see this, write the vector assigned to position $`j`$ and sign $`b`$ as $`u_j+b v_j`$. Reversal kills the cross terms. For either vector family, decompose the three core vectors into their mean and three residuals of sum zero. Averaging over the six permutations kills the products between residuals and either the mean or the outsider vector. The averaged residual Gram matrix has constant diagonal and constant off-diagonal with zero row sums, hence is a nonnegative multiple of $`3I-J`$. The Gram matrix of mean and outsider is a sum of scalar products of their corresponding coordinates, giving the first forms.

## 2. Parameters and seven equalities

Let $`x`$ lie between 0.083405145662684 and 0.083405145662685. Set
```math
A=15-33x,\quad B=7+47x,\quad E=11+7x,\quad F=7-5x.
```
Choose $`x`$ solving
```math
\sqrt{AB}-\sqrt{EF}-4+14x=0.
```
The signs at the two endpoints are negative and positive, respectively, as checked by [optimize.py](optimize.py). The function is continuous and strictly increasing there since $`(AB)'=474-3102x>0`$ and $`(EF)'=-6-70x<0`$. Define
```math
a=\sqrt{B/A},\qquad b=\sqrt{F/E},\qquad y=(\sqrt{AB}-2+7x)/13.
```
Use
```math
H(D)=\lambda(a^2D_0-aD_1+D_2)+
\mu(b^2D_4+bD_5+D_6)+\nu D_3 .
```
Define $`(p_0,p_1,p_2,p_3,\lambda,\mu,\nu,c_*)`$ by $`\sum p_i=1`$ and equality in (7) on the seven rows of the following table, all with $`u=2`$. The last column is for the optimality argument.

|$`v`$|$`D`$|Mass|
|---|---|---:|
|10,4,10,8|1,0,0,2,1,0,0,2|$`5-11x`$|
|10,8,4,10|0,0,1,0,0,0,1,0|$`7+21x`$|
|10,16,15,11|1,0,0,−1,1,0,0,−1|$`8-2x`$|
|10,10,12,12|0,1,0,0,0,1,0,0|$`4-14x`$|
|12,10,16,10|0,0,1,0,0,0,−1,0|$`26x`$|
|12,12,12,12|0,1,0,0,0,−1,0,0|$`26y`$|
|12,10,9,9|1,0,0,−1,−1,0,0,1|$`2-20x`$|

**Verification.** Enumerating the same 7776 assignments as in the proof yields 40 distinct $`(u,v,D)`$, including these seven and the all-zero profile. The determinant of the eight equations is between −3892 and −3891. All solution coordinates are strictly positive. Every other nonzero profile has slack greater than $`1/10`$ in (7). In particular (7) holds for all profiles.

These computations are certified by [optimize.py](optimize.py) using [certify.py](certify.py) for the enumeration. The script brackets the root by 24 further bisections with certified endpoint signs. All operations apply interval arithmetic on rationals. Addition uses endpoint sums, multiplication takes the least and greatest of the four products, and inversion reverses endpoints of intervals avoiding zero. For $`z\ge0`$, integer square root of $`\lfloor10^{56} z\rfloor`$, divided by $`10^{28}`$, gives a lower estimate of $`\sqrt z`$ within $`10^{-28}`$. Cramer's rule with Laplace expansion bounds the solution. The seven equality rows are exact by definition. All remaining inequalities are checked by the sign of an interval endpoint. Rounded output is for display only.

For the finite correction, the sum of the diagonal entries per odd four-set is
```math
J=\lambda(3a^2+1)+\mu(3b^2+1)+6\nu.
```
Sum (7), use the bound $`-JU/2`$ on the sum of $`H`$ from the squares, divide by two, and include roots in their four-set as in (5). This gives the coefficient $`c_*-\eta/n`$ on $`U`$, where
```math
\eta=4c_* - J/4-(12p_0+6p_2+9p_3)/2 .
```
The script verifies the claimed interval for $`c_*`$ and $`\eta>4.09`$.

## 3. Why this is optimal for (7)

Weight the seven rows by the positive masses in the table. Their sum is $`M=26(1+y)`$. Each column of $`v`$ has the same weighted sum $`10M+2(6x+26y+2)`$. The weighted sum of $`D`$ is
```math
(A,2\sqrt{AB},B,0, E,-2\sqrt{EF},F,4-40x).
```
Indeed its second and sixth entries are $`4-14x+26y`$ and $`4-14x-26y`$, giving the indicated values by the two defining identities. The last entry is positive. Thus every allowed $`H`$ has nonnegative weighted sum, since the two quadratic forms evaluate to $`(s\sqrt A+t\sqrt B)^2`$ and $`(s\sqrt E-t\sqrt F)^2`$. Our choice gives exactly zero. Summing (7) after weighting now forces
```math
c\ge \frac{10M+2(6x+26y+2)}{4M}=c_* ,
```
where equality follows from the defining seven tight rows. These masses are a certificate for local inequalities. No realization of their distribution on a large system is asserted. $`\square`$
