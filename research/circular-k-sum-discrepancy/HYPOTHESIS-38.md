# Sums of eight neighbours: a proof of Stefanović's Hypothesis 38

**Theorem (hand proof).** Let $`n=8m+3`$ or $`n=8m+5`$ with $`m\ge1`$. Then $`\operatorname{disc}(n,8)=2`$.

In words: the numbers 1 to n can be placed on a circle so that every sum of eight neighbours differs from the mean $`4(n+1)`$ by at most 2, and no arrangement does better.

## The source

Milan Stefanović, *Permutacije sa malom varijacijom suma k uzastopnih članova* (Permutations with small variation of the sums of k consecutive terms), master's thesis, Faculty of Mathematics, University of Belgrade, 2010 ([record and PDF](http://elibrary.matf.bg.ac.rs/handle/123456789/421)), **p. 43**:

> **Hipoteza 38.** Neka je $`n=8m+3`$ ili $`n=8m+5`$, $`n>16`$. Tada važi da je $`disc(n,8)=2`$.

In English: "Let $`n=8m+3`$ or $`n=8m+5`$, $`n>16`$. Then $`disc(n,8)=2`$ holds." The definition of disc on p. 4 is the one used here: the smallest possible value, over all circular arrangements, of the largest distance between a sum and the mean. On p. 36 the thesis explains that the hypothesis comes from a computer search up to $`n=33`$, and that the value 2 is the lower bound of Anstee, Ferguson and Griggs. So the lower bound was known, and the arrangement for every n is what was missing. We found no earlier proof.

The hypothesis is the case $`k=8`$, $`s=3`$ of the folded family in [PROOF.md, Section 3](PROOF.md#3-a-family-with-unbounded-inverse-step-hand): there $`K=8`$ and $`h=4`$. Since $`3n\equiv\pm1\pmod8`$ and $`n\not\equiv\pm1`$, the least inverse is $`s=3`$. Finally $`4=1\cdot3+1`$, so $`r=1`$ and the value is $`\lceil4/3\rceil=2`$. The proof below does not use that section. It was written later and was checked by a second AI referee, by hand and with a separate program. It also covers $`n=11`$ and $`n=13`$, which the hypothesis leaves out.

## No arrangement does better

Let $`t=(3n-1)/8=3m+1`$ if $`n=8m+3`$, and $`t=(3n+1)/8=3m+2`$ if $`n=8m+5`$. Take $`t`$ blocks of eight neighbours, one directly after the other. They have $`3n\mp1`$ entries together, so they go around the circle three times, except that one entry is missing in the first case, and one entry comes once too often in the second. We may choose where to start, so let this entry be the number 1 in the first case and the number $`n`$ in the second. The $`t`$ sums together differ from $`t`$ times the mean by

```math
\frac{3n(n+1)}2-1-\frac{(3n-1)(n+1)}2=\frac{n-1}2,\qquad
\frac{3n(n+1)}2+n-\frac{(3n+1)(n+1)}2=\frac{n-1}2 .
```

This is $`4m+1`$, respectively $`4m+2`$, and is larger than $`t`$ for $`m\ge1`$. So one of the sums is more than 1 above the mean. The mean $`4(n+1)`$ is an integer, so this sum is at least 2 above it.

## An arrangement that reaches 2

Put $`M=(n-1)/2`$. Write the odd numbers upwards and then the even numbers downwards, with positions $`0,1,\dots,n-1`$:

```math
F=(1,3,5,\dots,n,\;n-1,n-3,\dots,4,2),\qquad
F(x)=\begin{cases}2x+1,&0\le x\le M,\\2(n-x),&M<x<n.\end{cases}
```

Read positions modulo $`n`$. **Two entries at distance M nearly add up to n + 1:**

```math
F(x)+F(x+M)=n+1+f(x),\qquad f(0)=0,\quad f(x)=1\ (1\le x\le M),\quad f(x)=-1\ (M<x<n).
```

Indeed for $`x=0`$ the sum is $`1+n`$. For $`1\le x\le M`$ it is $`2x+1+2(n-x-M)=2n+1-2M=n+2`$. For $`M<x<n`$ it is $`2(n-x)+2(x+M-n)+1=2M+1=n`$.

Let $`u=3m+1`$ if $`n=8m+3`$, and $`u=5m+3`$ if $`n=8m+5`$. Then $`8u=3n-1`$, respectively $`8u=5n-1`$, so $`8u\equiv-1`$ and $`u`$ is prime to $`n`$. From $`2\cdot4u\equiv-1\equiv2M`$ we get $`4u\equiv M\pmod n`$. The arrangement is

```math
\pi_i=F(iu\bmod n),\qquad i=0,1,\dots,n-1 .
```

A block of eight neighbours reads $`F`$ at $`x,x+u,\dots,x+7u`$ for some $`x`$. Pair the j-th with the (j+4)-th. Their positions differ by $`4u\equiv M`$. So the block has the sum

```math
4(n+1)+f(x)+f(x+u)+f(x+2u)+f(x+3u).
```

**Claim.** Among $`f(x),f(x+u),f(x+2u)`$ both $`+1`$ and $`-1`$ occur.

These three positions cut the circle of $`n`$ positions into three steps. The step lengths are $`3m+1,3m+1,2m+1`$ if $`n=8m+3`$, and $`3m+2,3m+2,2m+1`$ if $`n=8m+5`$, because $`u\equiv-(3m+2)`$ there. The positions with $`f\ge0`$ are $`0,\dots,M`$. If all three positions were among them, there would be a step across the other positions $`M+1,\dots,n-1`$, of length at least $`n-M=M+1`$. The positions with $`f\le0`$ are $`M+1,\dots,n-1,0`$. If all three were among them, there would be a step across $`1,\dots,M`$, again of length at least $`M+1`$. But $`M+1`$ is $`4m+2`$, respectively $`4m+3`$, and this is larger than every step. So one of the three values is negative and one is positive.

These two cancel. The other two of the four values add up to at most 2 in absolute value. So every sum of eight neighbours is within 2 of the mean. This proves the theorem. ∎

## Example and check

For $`n=19`$ we have $`m=2`$, $`u=7`$, and the arrangement is

```math
1,15,10,5,19,6,9,16,2,13,12,3,17,8,7,18,4,11,14 .
```

The sums of eight neighbours are $`81,82,80,82,80,78,80,78,80,82,80,82,80,78,80,78,79,81,79`$, and the mean is 80. The program [hypothesis38.py](hypothesis38.py) adds up all blocks of eight for the 1,000 sizes from 11 to 4005 ([hypothesis38.out](hypothesis38.out)). The proof does not depend on it.
