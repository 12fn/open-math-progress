# The upper bounds at every mutation rate: two loci, and some fixed populations

> **Added by the AI referee, checked by one further AI session.** Both are Anthropic Claude. No human has reviewed this page. The second session wrote its own programs from the description of the mating model ([checks/two_loci.py](checks/two_loci.py) and [checks/fixed_population.py](checks/fixed_population.py)). They share no code with the referee's programs in [audit-opus/](audit-opus/). Nothing on this page is in Lean.

> **Update, 22 December 2026.** Later results now cover every case in part B. The haplotype bound holds for all $`L`$ and $`N`$ ([all-rates.md](all-rates.md)), and the genotype bound at two loci for all $`N`$ ([genotypes-two-loci.md](genotypes-two-loci.md)). This page stays because its proofs are independent of those, and because it has been checked differently.

The [main page](README.md) explains the terms. Conjectures 1 and 2 of Song and Slatkin contain, besides the limits as $`u\uparrow1`$, the claim that the ratios stay below $`2^{L-1}`$ and $`2^{2L-2}`$ for **every** mutation rate. Here is what we proved first.

Write $`D=2N`$ for the number of gametes, $`q=1-u`$, and $`F=P_M/P_U`$ for the match probability under monogamy divided by the one under random mating. It equals the paper's $`R^M/R^U`$, because the one-locus factors cancel.

## A. Haplotypes at two loci: every population, every rate

**Theorem.** Let $`L=2`$. For every $`N\ge1`$ and every $`0<u<1`$ we have $`F<2`$. At each fixed $`u`$, $`F`$ increases strictly with $`N`$ and tends to 2 as $`N\to\infty`$.

So the inequality of Conjecture 1 is true for two loci, and strict. The constant 2 is the best possible one even at a single mutation rate. The population needed grows as $`u`$ falls: for small $`u`$ and large $`N`$, $`F\approx(3+16c)/(3+8c)`$ with $`c=Nu^2`$.

**The equations.** Follow four ancestral lines back in time: at each locus, one line from each of the two sampled gametes. Two lines at the same locus are *finished* when they meet. The match event is that at each locus the two lines meet before a mutation occurs on either of them. What matters is only which unfinished lines sit in the same gamete. Let

* $`x_2`$ be the probability of a match when two gametes carry one line of each locus. This is the sample, so $`P=x_2`$.
* $`x_3`$ be the same when one gamete carries a line of each locus and the other two lines are in two further gametes.
* $`x_4`$ be the same when the four lines are in four gametes.
* $`e`$ be the same when one locus is finished and the two lines of the other are in two gametes.

Put $`Q=q^2`$ and $`f(n,k)=D(D-1)\cdots(D-k+1)/D^n`$. First suppose that every gamete copies all its lines from a single parental gamete, drawn independently and uniformly. Then the probability of a match one generation further back is, on average, $`R_2`$, $`R_3`$ or $`R_4`$ when we start from the pattern of $`x_2`$, $`x_3`$ or $`x_4`$:

```math
\begin{aligned}
R_2&=f(2,2)\,x_2+f(2,1),\\
R_3&=f(3,3)\,x_3+f(3,2)\,(x_2+2e)+f(3,1),\\
R_4&=f(4,4)\,x_4+f(4,3)\,(4x_3+2e)+f(4,2)\,(2x_2+4e+1)+f(4,1).
\end{aligned}
```

A gamete that carries lines of both loci takes both from one parental gamete with probability $`\frac12`$, and from its two parental gametes with probability $`\frac12`$. This gives

```math
\begin{aligned}
e&=Q\left[\tfrac1D+\left(1-\tfrac1D\right)e\right],\\
x_4&=Q^2R_4,\\
x_3&=Q^2\left[\tfrac12A+\tfrac12R_3\right],\\
x_2&=Q^2\left[\tfrac14B+\tfrac12C+\tfrac14R_2\right].
\end{aligned}
```

Here $`A`$, $`B`$ and $`C`$ belong to the cases where a gamete splits its two lines. Under random mating the two parental gametes are independent, so $`A=B=R_4`$ and $`C=R_3`$. Under monogamy they are the two different members of one couple, and

```math
\begin{aligned}
A&=\frac{(D-2)(D-3)\,x_4+3(D-2)\,x_3+2(D-1)\,e+x_2+1}{D^2},\\
B&=\frac{(D-2)\,x_4+x_2+1}{D},\qquad
C=\frac{(D-2)\,x_3+2e}{D}.
\end{aligned}
```

These should be the paper's Figs. 10 and 11 with recombination fraction $`r=\frac12`$. The referee started from the figures. The second session started from the mating model instead, and its program checks that the equations above follow from it.

**Proof of the theorem.** Solve the two linear systems. This gives $`F`$ as a quotient of two polynomials in $`D`$ and $`Q`$ with integer coefficients. Substitute

```math
D=2+x\quad(x\ge0),\qquad Q=\frac1{1+s}\quad(s>0),
```

and multiply by a power of $`1+s`$. Each of the following then becomes a quotient of polynomials in $`x`$ and $`s`$.

* In $`P_M`$, $`P_U`$, $`2-F`$ and $`\partial F/\partial D`$, all coefficients of the numerator have one sign, and all coefficients of the denominator have the same sign.
* Each of these polynomials has at least one term without $`x`$.

So all four are positive for all real $`x\ge0`$ and $`s>0`$, including $`x=0`$. In particular $`F<2`$, and $`F`$ increases with $`D`$. Finally, at fixed $`Q`$ the numerator and the denominator of $`F`$ have the same degree in $`D`$, and their leading coefficients, which do not vanish for $`0<Q<1`$, have ratio 2. Hence $`F\to2`$ as $`N\to\infty`$. ∎

This is a proof by exact computation: the polynomials have hundreds of coefficients, and a program checks their signs. The two sessions computed $`F`$ in different ways, and the two formulas agreed exactly at the six points where we compared them.

**When does monogamy raise the match probability?** The same method shows $`F<1`$ for $`N=1`$, and $`F>1`$ for every $`N\ge2`$, at every $`0<u<1`$. So for haplotypes at two loci, monogamy raises the match probability exactly when $`N\ge2`$.

## B. Fixed populations, every rate

For more loci, and for genotypes, these are certificates for single population sizes. They are now special cases of the results named at the top, and serve as an independent check of them.

**Lemma.** Let $`p=1`$ for haplotypes and $`p=2`$ for genotypes. For either mating pattern X, the function $`g_X(q)=P_X/q^{2pL}`$ does not decrease when $`q`$ grows.

*Proof.* There are $`2pL`$ sampled copies, and a match is impossible if one of them is a new mutant. So $`g_X(q)`$ is the match probability given that none of them is. Give every copy in the family history its own uniform random number, and let it mutate if that number is below $`u=1-q`$. The family history does not depend on $`q`$. Raising $`q`$ only removes mutations. With infinitely many alleles this can only create matches. ∎

So $`F\le g_M(b)/g_U(a)`$ for all $`q`$ in an interval $`[a,b]`$. Suppose that there is a finite chain $`0=q_0<q_1<\dots<q_r=1`$ with

```math
g_M(q_{i+1})<2^{p(L-1)}\,g_U(q_i)\qquad\text{for all } i.
```

Then $`F<2^{p(L-1)}`$ for every $`0<u<1`$. The programs find such chains. Floating-point numbers are used only to propose the chain and approximate solutions. The inequalities themselves are checked in exact fractions.

**Certified cases.** The strict bound holds for every $`0<u<1`$ in these cases:

| case | bound | population sizes N |
|---|---|---|
| haplotypes, L=3 | 4 | every N from 1 to 200, and 10,000 and 100,000 |
| haplotypes, L=4 | 8 | 2 and 10 |
| genotypes, L=2 | 4 | 2, 3, 4, 5, 10, 100 and 10,000 |

The paper's Tables 2 and 4 use $`N=10\,000`$. Both sets of programs certified every case in the table. These cases depend on programs that build the recursions. As a test, both reproduce values of the paper's Table 2, and both agree with the exact limits on the main page.

As a control, the program is asked to certify 3.998 instead of 4 for haplotypes with $`L=3`$ and $`N=10\,000`$. It fails, as it must, since the limit as $`u\uparrow1`$ is $`3.9982\ldots`$

## C. What remains

The haplotype bound is no longer open. The genotype bound is open for $`L\ge3`$, see [CONJECTURES.md](CONJECTURES.md).

One tempting route to it is closed. The ratio $`F`$ is not always largest as $`u\uparrow1`$. For haplotypes with $`L=3`$ and $`N=2`$ it is about $`1.1109`$ at $`u=0.5`$, and its limit is $`32/29\approx1.1034`$. So the exact limits on the main page do not bound $`F`$ at other mutation rates.
