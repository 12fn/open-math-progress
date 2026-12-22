# The exact optimum at 71 symbols, and why 71 is the first such size

> **Status: weaker than the main proof.** No human has reviewed this file. It was written after the referee's report.
>
> * **Theorem A** and its proof were written by the AI referee (Anthropic Claude) who had just checked [proof.md](proof.md). One other AI agent, the one that built this page (also Claude), went through every line and compared the counting with its own program. It repaired one inequality: (3) below was stated without the condition $`j\ge2`$ and fails for $`j=1`$. The proof used it only for $`j\ge2`$.
> * **Theorem B** was stated by the same referee, who relied on two solvers for 37 to 52 symbols. The proof below needs no solver. It was written by the page builder. A second AI referee has read it, repeated its computations with other programs and found no error.
> * No separate search for prior work was made for these two theorems.

An HHT is a Hamming–Huffman tree. As in [proof.md](proof.md), a code is a set of binary words with $`D(x,y)\ge2`$ for every two of them, where $`D`$ counts differences up to the end of the shorter word. The total is the sum of the word lengths. $`Q_n`$ is the cube of dimension $`n`$, and $`M=2^{h-1}`$.

## Statements

**Theorem A.** Let $`h\ge7`$ and $`1\le q\le h`$. The least total over **all** codes with $`M+q`$ words, with any number of lengths, is

* $`h(M+q)+4q`$ if $`q\le h-1`$, and two lengths reach it,
* $`h(M+h)+4h-1`$ if $`q=h`$. Three lengths reach it, and two do not.

The first line also holds for $`h=6`$.

So **524 is the exact optimum for 71 symbols**, and the three-length codes of the main theorem are optimal for every $`h\ge7`$.

**Theorem B.** For every size from 1 to 70, some optimal code has at most two lengths. By the main theorem, **71 is the smallest size at which two lengths are not enough.**

Known before: Lin, Oliveira, Pinto, Sampaio Jr. and Szwarcfiter report this up to 38 symbols, from a backtracking search. Sampaio Jr.'s dissertation of 2015 reports experiments up to 64 in which the optimal tree always had one or two levels. See [PRIOR_WORK.md](PRIOR_WORK.md) for its scope.

## Tools

**Kraft.** Take a code with at least two words and delete the last bit of every word. $`D`$ drops by at most one, so no remaining word is a prefix of another. Hence the sum of $`2^{-(|x|-1)}`$ is at most 1.

Let $`j`$ words lie strictly below a common prefix $`p`$, and let $`c`$ be the sum of their depths below $`p`$. Then for every $`d\ge0`$

```math
c\ge(d+2)j-2^d.\qquad(1)
```

For $`j=0`$ and $`j=1`$ this is clear. For $`j\ge2`$ the parts below $`p`$ form a code with nonempty words. For every integer $`l`$ we have $`l\ge d+2-2^{d+1-l}`$, because $`1+t\le2^t`$ for every integer $`t`$. Sum over the words and use Kraft. The cases $`d=1,2`$ are

```math
c\ge3j-2,\qquad c\ge4j-4.\qquad(2)
```

If $`j\ge2`$ and all $`j`$ words start with the same bit below $`p`$, delete that bit. No word becomes empty, since it would be a prefix of another one. So

```math
c\ge j+(3j-2)\qquad(j\ge2).\qquad(3)
```

**Balls.** By the counting lemma of the main proof, $`m`$ vertices of $`Q_n`$ have a closed neighbourhood of size at least $`f(n,m)=nm+1-\binom m2`$.

**Set-up.** Let $`s`$ be the least length, $`L`$ the set of words of length $`s`$, and $`a=|L|\ge1`$. Let $`N(L)`$ be the set of neighbours of $`L`$ in $`Q_s`$. Let $`P`$ be the set of vertices of $`Q_s`$ that are neither in $`L`$ nor in $`N(L)`$. Then $`|P|=2^s-a-|N(L)|`$, and every longer word lies strictly below exactly one $`p\in P`$. Let $`j_p`$ be the number of words below $`p`$ and $`c_p`$ the sum of their depths below $`p`$. The slack of $`p`$ is

```math
\sigma_p=c_p-(3j_p-2)\ge0.
```

It is 2 if $`j_p=0`$. Write $`\sigma`$ for the sum of all $`\sigma_p`$.

**Neighbours cost something.** Let $`H=\{p\in P:j_p\ge2\}`$, and let $`\partial`$ be the number of vertices of $`P\setminus H`$ that have a neighbour in $`H`$. Then

```math
\sigma\ge\min(2,\partial).\qquad(4)
```

*Proof.* Let $`p'\notin H`$ have a neighbour $`p\in H`$. If $`j_{p'}=0`$, then $`\sigma_{p'}=2`$. If $`j_{p'}=1`$ and the word is at depth at least 2, then $`\sigma_{p'}\ge1`$. If the word is $`p'b`$ with one bit $`b`$, then no word below $`p`$ can start with $`b`$ there, because it would differ from $`p'b`$ in one place only. So (3) gives $`\sigma_p\ge2`$. With two such vertices $`p'`$, either one of these 2's occurs or both have slack at least 1. ∎

## Proof of Theorem A: lower bound

Let $`N=M+q`$, write the total as $`hN+E`$, and let $`T=4q`$ for $`q\le h-1`$ and $`T=4h-1`$ for $`q=h`$. We show $`E\ge T`$. Here $`h\ge7`$, or $`h=6`$ and $`q\le5`$. Not all words have length $`s\le h`$, because at most $`2^{s-1}\le M<N`$ do.

**First length above $`h`$.** Then $`E\ge N>M\ge4h>T`$.

**First length $`h`$.** Group the words of length $`h`$ in rows $`\{0x,1x\}`$. Let $`k=M-a`$ be the number of rows that contain no word of $`L`$, and $`r`$ the number of rows with both ends in $`P`$. A row that contains a word of $`L`$ does not meet $`P`$, so $`|P|\le k+r`$. There are $`q+k`$ longer words, and $`E`$ is the sum of all $`c_p`$. By (2),

```math
E\ge\max\bigl(q+k,\;3(q+k)-2|P|,\;4(q+k)-4|P|\bigr).
```

As in the main proof, $`k\ge f(h-1,m)`$ for $`1\le m\le r`$.

* $`r=0`$. If $`k\le q`$, the third bound gives $`E\ge4q`$. If $`k>q`$, the second gives $`E\ge3q+k\ge4q+1`$.
* $`r=1`$. Then $`k\ge h`$, and the second bound gives $`E\ge3q+k-2`$. This is at least $`T`$ unless $`k=h`$ and $`q\ge h-1`$, where it is $`T-1`$. In that case, if $`|P|\le h`$ the bound rises by 2. So let $`|P|=h+1`$. The $`h`$ rows without a word of $`L`$ are the double row and its $`h-1`$ neighbouring rows. So $`P`$ consists of both ends of the double row and one end of each neighbouring row. That end is adjacent to one of the first two, so $`P`$ is connected. The numbers $`j_p-1`$ add up to $`q+h-(h+1)=q-1\ge1`$, so $`H`$ is not empty. If some $`j_p=0`$, then $`\sigma\ge2`$. Otherwise $`|H|\le q-1<|P|`$. By connectedness $`\partial\ge1`$, and (4) gives $`\sigma\ge1`$. Hence $`E\ge T`$.
* $`r=2`$. Then $`k\ge2h-2`$ and $`E\ge3q+k-4\ge3q+2h-6\ge T`$.
* $`r=3`$. Then $`k\ge3h-5`$ and $`E\ge3q+k-6\ge3q+3h-11\ge T`$.
* $`r\ge4`$. Then $`k\ge4h-9`$. For $`h\ge8`$ this is at least $`3h-1`$, and $`E\ge q+k\ge T`$. For $`h=7`$ we have $`k\ge19`$. If $`q\le6`$, then $`E\ge q+19\ge4q`$. If $`q=7`$ and $`k\ge20`$, then $`E\ge27=T`$. If $`q=7`$ and $`k=19`$, then $`r=4`$, since $`r\ge5`$ needs $`k\ge21`$, and the second bound gives $`E\ge78-46=32`$. For $`h=6`$ we have $`k\ge15`$ and $`q\le5`$, so $`E\ge q+15\ge4q`$.

**First length $`h-1`$.** Now $`E`$ is the sum of all $`c_p`$ minus $`N`$. With $`|P|=M-a-|N(L)|`$ this becomes

```math
E=2q-a+2|N(L)|+\sigma.
```

* $`a=1`$. Then $`E=2q+2h-3+\sigma`$. For $`q\le h-2`$ this is at least $`4q+1`$. For $`q\ge h-1`$ it is enough to show $`\sigma\ge2`$, since $`2q+2h-1\ge T`$. We may take $`L=\{0\}`$. Then $`P`$ is the set of vertices of weight at least 2 in $`Q_n`$, $`n=h-1\ge5`$. The numbers $`j_p-1`$ add up to $`N-1-|P|=q+h-1>0`$, so $`H`$ is not empty. If some $`j_p=0`$, then $`\sigma\ge2`$. Otherwise $`|H|\le q+h-1\le|P|-2`$. The graph $`P`$ stays connected when any one vertex is removed. Indeed, a vertex of weight $`w\le n-2`$ has $`n-w\ge2`$ increasing paths to the all-ones vertex that share only their ends, and a vertex of weight $`n-1`$ is adjacent to it. If the all-ones vertex itself is removed, every other vertex still reaches weight $`n-1`$, and any two vertices of weight $`n-1`$ have a common neighbour of weight $`n-2`$. So $`\partial\ge2`$, and (4) gives $`\sigma\ge2`$.
* $`a=2`$. Two words of $`L`$ have at most two common neighbours, so $`|N(L)|\ge2h-4`$ and $`E\ge2q+4h-10\ge T`$.
* $`3\le a\le2h-2`$. Three words of $`L`$ alone give $`|N(L)|\ge f(h-1,3)-3=3h-8`$. So $`E\ge2q-(2h-2)+6h-16=2q+4h-14\ge T`$. For $`q=h`$ this uses $`h\ge7`$.
* $`a\ge2h-1`$. Count the edges between $`L`$ and $`N(L)`$. As $`L`$ has no edges inside, $`|N(L)|\ge a`$. So $`E\ge2q+a\ge T`$.

**First length $`h-d`$ with $`d\ge2`$.** Sum (1) with this $`d`$ over all $`p\in P`$. Then $`E`$ is the sum of all $`c_p`$ minus $`dN`$, and

```math
E\ge-da+2(N-a)-2^d|P|=2q+a(2^d-2-d)+2^d|N(L)|\ge2q+2^d(h-d),
```

because $`|N(L)|\ge h-d`$. For $`2\le d\le h-1`$ the number $`2^d(h-d)`$ is smallest at $`d=2`$: one step from $`d`$ to $`d+1`$ multiplies it by $`2(h-d-1)/(h-d)\ge1`$ as long as $`h-d\ge2`$. So $`E\ge2q+4h-8\ge T`$.

**Upper bound.** For $`q\le h-1`$ take the odd words of length $`h`$, remove $`q`$ of them, and put $`v00`$ and $`v11`$ below each removed word $`v`$. This gives $`M+q`$ words and $`E=4q`$. For $`q=h`$ use the three-length code of the main proof. By the main proof, two lengths need $`E\ge4h`$ there. ∎

## Proof of Theorem B

**Least neighbourhoods.** Let $`L`$ be $`a`$ words of length $`n`$ with pairwise distance at least 2. Dropping the first bit gives $`a`$ different vertices of $`Q_{n-1}`$. Every vertex in their closed neighbourhood is the image of some vertex in $`N(L)`$: the partner of a word of $`L`$, or its neighbour with the same first bit. So $`|N(L)|`$ is at least the least size of a closed neighbourhood of $`a`$ vertices in $`Q_{n-1}`$. Harper's theorem ([1966](https://doi.org/10.1016/S0021-9800%2866%2980059-5)) gives that number. The first $`a`$ vertices, sorted by weight and, within one weight, lexicographically with 1 before 0, attain it. This agrees with the formula of Katona and of Körner and Wei used in the paper: we compared the two for all $`n\le11`$. Call it $`\nu(a,n)`$ and put $`\mathrm{free}(a,n)=2^n-a-\nu(a,n)`$.

**Recursion.** Define $`B(1)=1`$, and for $`N\ge2`$

```math
B(N)=\min_{s,a}\Bigl(sN+\min\sum_pB(j_p)\Bigr),
```

where $`p`$ runs over $`\mathrm{free}(a,s)`$ prefixes, $`\sum_pj_p=N-a`$, $`B(0)=0`$, and $`1\le a\le\min(N,2^{s-1})`$. By the set-up above, no code with $`N\ge2`$ words has a total below $`B(N)`$. This allows any number of lengths, and it ignores all conflicts between different prefixes.

[refinements.py](checks/refinements.py) computes this in whole numbers. For each $`N\le70`$ it also builds an explicit code with at most two lengths and tests all pairs. Its total $`t(N)`$ equals $`B(N)`$ for every $`N`$ except 37 to 52 and 70. For these sizes only the following pairs, first length $`s`$ and number $`a`$ of words of that length, can lie below $`t(N)`$.

| s | a | Sizes | Missing |
|---|---|---|---|
| 5 | 1 | 37 to 52 | between 1 and 4 |
| 6 | 16 | 39 | 1 |
| 6 | 26 | 37, 39 | 1 |
| 6 | 1 | 70 | 1 |
| 7 | 57 | 70 | 1 |

Sizes 37 and 70 are cases of Theorem A, with $`h=6,q=5`$ and $`h=7,q=6`$. Three cases are left.

**Case $`s=5`$, $`a=1`$, $`37\le N\le52`$.** We may take $`L=\{0\}`$. Then $`P`$ is the set of the 26 vertices of $`Q_5`$ of weight at least 2, and the total is $`5N+3(N-1)-52+\sigma=8N-55+\sigma`$. Let $`g=t(N)-(8N-55)`$, which is one of 1, 2, 3, 4. Suppose that $`\sigma\le g-1\le3`$.

Let $`Z`$ be the set of $`p`$ with $`\sigma_p\ge1`$, so $`|Z|\le3`$. If $`\sigma_p=0`$, then $`p`$ is *single* (one word, at depth 1) or *double* (two words at depth 2, which differ in both bits). For, equality in $`c\ge3j-2`$ with $`j\ge2`$ forces all depths to be 1 or 2 and the Kraft sum to be 1. A word at depth 1 excludes a second word, and at depth 2 exactly two fit. A single and a double are never adjacent: the double has a word that starts with the bit of the single.

If at most three vertices are removed from $`P`$, the rest is connected, or it is connected apart from one isolated vertex, and then three were removed. The program checks all 2952 choices. So all vertices outside $`Z`$, except possibly one isolated vertex, are of the same kind.

* *All single.* By $`c\ge4j-4`$ we have $`j_p-1\le\sigma_p+1`$ for $`p\in Z`$. The isolated vertex adds at most 1. So $`N-1\le26+3+3+1=33`$, which is false.
* *All double.* For $`p\in Z`$ we have $`2-j_p\le\sigma_p`$. Without an exceptional single vertex this gives $`N-1\ge52-\sigma`$, so $`\sigma\ge53-N`$. With one, it gives $`\sigma\ge52-N`$, and also $`\sigma\ge|Z|=3`$. The program compares both bounds with $`g`$ for each $`N`$: $`53-N\ge g`$ and $`\max(3,52-N)\ge g`$. This contradicts $`\sigma\le g-1`$.

**Case $`s=6`$, $`a=16`$, $`N=39`$.** Here $`t(39)=260=6\cdot39+26`$, and 23 longer words are left. So the $`c_p`$ add up to $`69-2|P|+\sigma`$, and $`|P|\le\mathrm{free}(16,6)=22`$. If $`|P|\le21`$, this is at least 27. If $`|P|=22`$, it is $`25+\sigma`$, and $`\sigma=0`$ has to be excluded. In that case there are one double and 21 singles, so the double $`v`$ has no neighbour in $`P`$. As $`v`$ is not adjacent to $`L`$ either, all its neighbours lie in $`N(L)`$. Then $`L\cup\{v\}`$ consists of 17 words with pairwise distance at least 2, and its neighbourhood is $`N(L)`$, of size $`64-16-22=26`$. But $`\nu(17,6)=28`$.

**Case $`s=6`$, $`a=26`$, $`N=39`$.** There are 13 longer words, and $`|P|\le\mathrm{free}(26,6)=7`$. The $`c_p`$ add up to $`39-2|P|+\sigma`$, and we need 26. If $`|P|\le6`$, the sum is at least 27. If $`|P|=7`$, it is $`25+\sigma`$, and $`\sigma=0`$ has to be excluded. Now six rows contain no word of $`L`$. As $`|P|=7`$, there is a double row. A second one would need $`f(5,2)=10`$ such rows. So $`P`$ is connected, as in the case $`r=1`$ of Theorem A. With $`\sigma=0`$ there are six doubles and one single, and a single would be adjacent to a double. ∎

## What was checked by computer

| Check | By whom | Used in a proof? |
|---|---|---|
| The recursion, the explicit codes with two lengths and the small facts above, in whole numbers ([refinements.py](checks/refinements.py), parts 1 and 2) | page builder | Yes, Theorem B |
| Theorem A for $`6\le h\le12`$: with exact least neighbourhoods, counting alone falls short only at $`a=1,s=h-1`$ and at $`k=h,s=h`$, by the amounts treated above (part 3) | page builder | No |
| Theorem A for $`6\le h\le9`$, tight case $`k=h`$: complete enumeration without a solver gives exactly $`T`$, so 524 at 71 symbols (part 4) | page builder | No |
| The inequalities of Theorem A for $`6\le h\le40`$ ([thm_check.py](audit-opus/thm_check.py)) | referee | No |
| 37 to 52 symbols: no code beats two lengths. CP-SAT, and HiGHS on a second model ([ilp.py](audit-opus/ilp.py), [second_solver.py](audit-opus/second_solver.py)) | referee | No |
| Part of the cells that the recursion leaves open, CP-SAT on a third model ([solver.py](checks/solver.py)) | page builder | No, see below |

In part 4 the set $`P`$ is known exactly. The other rows are connected, so $`L`$ is determined up to symmetry, and $`P`$ is one vertex of $`Q_h`$ with its $`h`$ neighbours.

**Solver runs carry no certificate.** CP-SAT and HiGHS report that no solution exists, and we did not get a proof that a separate program could check. That is why neither theorem relies on them.

What our own runs of [solver.py](checks/solver.py) covered, each with a limit on the word length that the program prints:

* **Finished, no better code exists:** $`s=5,a=1`$ for 37 to 52 symbols, $`s=6,a=1`$ for 70 and 71 symbols, $`s=6,a=26`$ for 37 symbols, and 71 symbols with 59 to 64 words at $`s=7`$.
* **Stopped by us before an answer:** $`s=6,a=16`$ for 39 symbols after about 15 minutes, and 71 symbols with 58 words at $`s=7`$.
* **Not run:** $`s=6,a=26`$ for 39 symbols, and the tight cases with 56 or 57 words at $`s=7`$. The referee's runs covered 39 symbols, and 71 symbols with 57 words at $`s=7`$. Part 4 above treats the tight case of 57 words without a solver.
