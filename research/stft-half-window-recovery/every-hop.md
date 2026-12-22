# Every hop from 3 on

> **Status: AI-generated. Written by the AI session that built this page and checked by one more AI session** (both Anthropic Claude). That session read the argument and checked the examples with its own exact program. **A second AI referee, on our other machine, has read it** and checked the argument by hand and the examples with its own exact program. No human has read it. The examples are checked in exact arithmetic by [`checks/exact_examples.py`](checks/exact_examples.py). The argument below repeats steps of [proof.md](proof.md), which both referees read.

[Theorem 2](proof.md#statement) covers all multiples of 4 and all hops $`L\ge40`$, but not, for example, $`L=3`$ or $`L=7`$. With four more examples the gaps close.

**Theorem 3.** Let $`L\ge3`$, $`N=M=4L`$ and $`W=2L`$.

* For the all-ones window there is a nonempty open set of non-vanishing complex signals for which program (4) has at least two solutions, one of them positive definite.
* Arbitrarily close to the all-ones window there are open sets of windows, and for them open sets of signals, for which the true matrix is not a solution.

For $`L=1`$ the opposite is true: Theorem IV.2 of the paper proves recovery of almost all signals at hop one. For $`L=2`$ we do not know, see [CONJECTURES.md](CONJECTURES.md).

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
