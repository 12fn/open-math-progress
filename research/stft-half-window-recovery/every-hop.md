# Every hop from 3 on

> **Status: AI-generated. Written by the AI session that built this page and checked by one more AI session** (both Anthropic Claude). That session read the argument and checked the examples with its own exact program. **A second AI referee, on our other machine, has read it** and checked the argument by hand and the examples with its own exact program. No human has read it. The examples are checked in exact arithmetic by [`checks/exact_examples.py`](checks/exact_examples.py). The argument below repeats steps of [proof.md](proof.md), which both referees read.

[Theorem 2](proof.md#statement) covers all multiples of 4 and all hops $`L\ge40`$, but not, for example, $`L=3`$ or $`L=7`$. With four more examples the gaps close.

**Theorem 3.** Let $`L\ge3`$, $`N=M=4L`$ and $`W=2L`$.

* For the all-ones window there is a nonempty open set of non-vanishing complex signals for which program (4) has at least two solutions, one of them positive definite.
* Arbitrarily close to the all-ones window there are open sets of windows, and for them open sets of signals, for which the true matrix is not a solution.

For $`L=1`$ the opposite is true: Theorem IV.2 of the paper proves recovery of almost all signals at hop one. For $`L=2`$ it depends on $`N`$: with the all-ones window almost all signals are recovered for even $`N`$, but not for $`N=9`$, see [below](#hop-two-the-answer-depends-on-whether-n-is-even-or-odd).

## The examples

The file [`more_examples.json`](checks/more_examples.json) lists an integer signal $`x`$ and a symmetric integer matrix $`P`$ for hops 3, 5, 7 and 11, and $`N=4L`$. As before, $`H=P/100`$. In each case all lag sums of $`H`$ vanish, $`xx^*+H`$ is positive definite, and $`\sum_i iP_{ii}\ne0`$. For hop 4 we use the example of Theorem 1.

The smallest one has $`N=M=12`$, $`L=3`$, $`W=6`$ and

```math
x=(4,-7,-6,-2,-2,9,-9,3,8,5,-9,2).
```

It has far more room than the example of Theorem 1. Here $`xx^*+H-4.4\,I`$ is positive definite and $`\|x\|^2=454<21.4^2`$. Since $`2\cdot21.4\cdot0.1+0.01<4.4`$, the argument in [§3](proof.md#3-a-full-dimensional-ball) shows that **every complex signal within distance $`1/10`$ of $`x`$ has a second solution.**

## From these hops to all others

Let $`L_0`$ be one of 3, 4, 5, 7, 11, and let $`L=kL_0+r`$ with $`k\ge1`$, $`r\ge0`$ and $`3r<k`$. Place entry $`j`$ of the example at position $`kj`$, for $`0\le j<4L_0`$, and zeros elsewhere. Do the same with the rows and columns of $`H`$. Then

```math
\left\lceil\frac{kj}{L}\right\rceil=\left\lceil\frac{j}{L_0}\right\rceil .
```

Indeed, let $`aL_0<j\le(a+1)L_0`$ with $`a\in\{0,1,2,3\}`$. Then $`kj\le(a+1)kL_0\le(a+1)L`$, and $`kj\ge akL_0+k>akL_0+ar=aL`$. For $`j=0`$ both sides are 0. Also $`kj\le4kL_0-k<4L`$.

So the window positions see the old entries exactly as before, and all distances are multiplied by $`k`$. The rest of [§4](proof.md#4-extension-to-more-hops) applies word for word: fill the unused diagonal entries with a small $`\epsilon`$, taken from a used entry in the same group, and move the zero entries of the signal slightly away from zero.

All hops are reached:

* $`L\ge21`$: from 3. Here $`r\le2`$ and $`k\ge7`$.
* 3, 6, 9, 12, 13, 15, 16, 18, 19: from 3.
* 4, 8, 17, 20: from 4.
* 5 and 10: from 5. 7 and 14: from 7. 11: from 11.

This proves the first part.

## Nearby windows

For the second part we repeat [§5](proof.md#5-breaking-the-tie-with-nearby-windows). It uses $`L\ge4`$ only to find a nonconstant $`b`$ that solves one linear equation. The solutions form a space of dimension at least $`L-1`$, and for $`L=3`$ this is still more than 1.

It also uses $`\sum_i s_ih_i>0`$. Since the diagonal of $`H`$ sums to zero in each group, this sum is $`-k\sum_i iH_{ii}`$ before the $`\epsilon`$ is moved, where $`H`$ is the matrix of the small example, so it is not zero, and it stays so for small $`\epsilon`$. If it is negative, tilt the window the other way:

```math
|w_t[s]|^2=1+t(-s+b_s),\qquad |w_t[L+s]|^2=1+t(-s-b_s).
```

Then $`\mathrm{tr}\,K(t)=t\sum_i s_ih_i(t)`$, which is again negative. Nothing else changes.

## Longer signals and fewer frequencies

The conjecture also allows $`N>4L`$ and $`M<N`$. The same file has an example with $`N=32`$, $`L=4`$, $`W=8`$. Its lag sums vanish too, so no frequency can see the change. **For every $`M`$ from 16 to 32 there is therefore an open set of signals for which the true matrix is not the only solution.** Both matrices fit the data. Since $`M\ge16`$ exceeds the number 15 of lags, the data fix all lag sums, and since every index lies in exactly two sections, they fix the trace. So both matrices are solutions.

An exact example with $`N=32`$, $`L=8`$ and a complex signal is on the page about [random signals](random-signals.md#an-exact-example-at-the-size-plotted-in-the-paper).

We have no general statement for $`N>4L`$ or $`W>2L`$.

## Hop two: the answer depends on whether N is even or odd

*Found and proved by the second AI referee, on our other machine, then read line by line by one more AI session. No human has read it.* The example for $`N=9`$ is checked in exact arithmetic by [`checks/hop_two.py`](checks/hop_two.py). The authors proved uniqueness at this hop for almost all signals when $`x_0`$ and $`x_1`$ are known in advance (their Theorem IV.1). That the signal itself is unique for almost all signals is their Theorem III.1. We found no earlier result about the program at hop two without known entries, and no report of the difference between odd and even $`N`$. Here $`L=2`$, $`W=4`$, the window is all ones, and $`8\le M\le N`$.

**N = 9 fails.** Take $`x=(9,6,-7,8,7,-9,8,8,3)`$ and $`H=K/10`$ with the symmetric matrix $`K`$ whose upper triangle is, row by row from the diagonal,

```
0 -163 0 -150 -205 175 -64 -171 -67
-22 163 -210 0 121 -168 -127 -2
22 116 210 -162 47 154 71
-73 -279 234 0 -226 -141
73 116 -234 -129 29
-118 163 143 0
118 -163 -143
-109 0
109
```

All lag sums over the sections $`\{0\},\{0,1,2\},\{1,\dots,4\},\{3,\dots,6\},\{5,\dots,8\},\{7,8\}`$ vanish, $`xx^*+H-0.7\,I`$ is positive definite, and $`\|x\|^2=497<22.4^2`$. As in [§3](proof.md#3-a-full-dimensional-ball), every complex signal within distance $`1/65`$ of $`x`$ has a second solution. So the almost-every-signal reading fails at hop two as well.

**Every even N ≥ 8 works.** Let $`x`$ be non-vanishing with $`|x_0|\ne|x_2|`$. Then $`xx^*`$ is the only positive semidefinite matrix that fits the data. These are almost all signals.

*Proof.* Let $`B\succeq0`$ fit the data and $`h_i=B_{ii}-|x_i|^2`$. Since $`M\ge8>7`$, all lag sums of $`B`$ and $`xx^*`$ agree. The sections are $`\{0\}`$, $`\{0,1,2\}`$, $`\{2r-3,\dots,2r\}`$ for $`2\le r\le N/2-1`$, $`\{N-3,N-2,N-1\}`$ and $`\{N-1\}`$. The lag-0 sums give $`h_0=h_{N-1}=0`$ and $`h_{2q-1}+h_{2q}=0`$ for $`1\le q\le N/2-1`$. The largest lag in a section has one pair, so $`B_{ij}=x_i\overline{x_j}`$ for $`(i,j)=(0,2)`$, $`(2r-3,2r)`$ and $`(N-3,N-1)`$. For such a pair $`B_{ii}B_{jj}\ge|x_i|^2|x_j|^2`$, so $`h_i\le0`$ implies $`h_j\ge0`$, and the same with $`i`$ and $`j`$ exchanged.

Going up from $`h_0=0`$ we get $`h_2\ge0`$, $`h_1\le0`$, $`h_4\ge0`$, $`h_3\le0`$, and so on, up to $`h_{N-3}\le0`$. Going down from $`h_{N-1}=0`$ we get $`h_{N-3}\ge0`$. So $`h_{N-3}=h_{N-2}=0`$, then $`h_{N-5}\ge0`$, hence $`h_{N-5}=h_{N-4}=0`$, and so on. All $`h_i`$ vanish.

So $`B_{ij}=x_i\overline{x_j}\langle u_i,u_j\rangle`$ with unit vectors $`u_i`$, and $`u_i=u_j`$ for the pairs above. Put $`g_{ij}=1-\langle u_i,u_j\rangle`$, which is zero only if $`u_i=u_j`$. Lag 1 in $`\{0,1,2\}`$ with $`u_0=u_2`$ gives $`x_0\overline{x_1}g_{01}+x_1\overline{x_2}\,\overline{g_{01}}=0`$. As $`|x_0|\ne|x_2|`$, $`g_{01}=0`$ and $`u_0=u_1=u_2`$. If $`u_{2r-3}=u_{2r-2}=u`$, then $`u_{2r}=u`$, and lag 2 in $`\{2r-3,\dots,2r\}`$ leaves $`x_{2r-3}\overline{x_{2r-1}}\,g_{2r-3,2r-1}=0`$, so $`u_{2r-1}=u`$. At the end $`u_{N-1}=u_{N-3}=u`$. Hence $`B=xx^*`$. ∎
