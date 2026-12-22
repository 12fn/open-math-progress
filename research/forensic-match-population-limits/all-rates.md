# Haplotypes: the bound of Conjecture 1 at every mutation rate and every number of loci

> **Checking status (22 December 2026): AI-generated, read by one AI referee, no human review.** Proof, code and text were produced by an AI agent (OpenAI GPT-6.3 Astra) and refereed by another AI agent (Anthropic Claude Opus). No human expert has checked them. The referee checked every step by hand, tested the finite certificate with separate programs, found no mathematical error and asked for corrections to wording, scope and credit, all applied since ([report](audit-opus/ALL-RATES-AUDIT.md)). The referee has not read the corrected text. The proof is **computer-assisted**: it uses a finite certificate that is checked in Python, outside Lean.

**Yes: monogamy raises the match probability of haplotypes by a factor below $`2^{L-1}`$, always.** This holds for every number $`L\ge2`$ of unlinked loci, every population size $`N\ge1`$ and every mutation probability $`0<u<1`$:

```math
F_h=\frac{P_h^M}{P_h^U}=\frac{R_h^M}{R_h^U}<2^{L-1}.
```

The inequality in Conjecture 1 of [Song and Slatkin (2007), §5.6](https://pmc.ncbi.nlm.nih.gov/articles/PMC2268388/#S31) holds strictly. They state it without strictness, and their model assumes that $`N`$ is large. The constant cannot be improved even at a single mutation rate, because $`F_h`$ tends to it as $`N\to\infty`$ at fixed $`u`$ ([proof.md](proof.md), Section 6).

**Why a finite computation settles every $`L`$.** Fix the family history of the population. Then the loci are independent, and the match probability at $`L`$ loci is the $`L`$th power of the one at a single locus. So one has to compare averages of $`L`$th powers under the two mating patterns.

* One generation back, each pair of gametes has four pairs of parental gametes. Terms that use the same parental pair at every locus give back the unknown average itself, times a known factor. They are moved to the other side.
* Under random mating the remaining products are at least the products of their averages.
* Under monogamy, convexity and a quadratic upper bound leave only averages of products of at most four factors, whatever $`L`$ is.
* These few averages are bounded by a certificate of 120 rational numbers, for all $`N`$ at once.

**What this does not cover.**

* The loci are unlinked and share one mutation probability. The comparison is between perfect monogamy and random mating. Song and Slatkin also suggest that their bounds cover intermediate levels of monogamy, and that is not treated here. At $`u=0`$ both probabilities are one, and at $`u=1`$ the ratio is undefined.
* It does not cover genotypes. For two loci see [genotypes-two-loci.md](genotypes-two-loci.md). For three or more loci the genotype inequality remains unresolved here.
* It does not show that $`F_h`$ increases with $`N`$. That is known here for $`L=2`$ ([two-loci.md](two-loci.md)) and for $`L=3`$ and $`4`$ ([genotypes-two-loci.md](genotypes-two-loci.md), part B), and unresolved for $`L\ge5`$. We assume nothing about how $`F_h`$ changes with $`u`$.

**The certificate and the programs.** They are in [checks/all-rates/](checks/all-rates/). Only `check.py` is needed for the proof. It uses the Python standard library and tests 1,080 strict inequalities between polynomial coefficients.

| File | Use |
|---|---|
| [weights.json](checks/all-rates/weights.json) | the certificate, 120 integers |
| [check.py](checks/all-rates/check.py) | verifies the certificate by the rules of Section 6 |
| [generate.py](checks/all-rates/generate.py), [graphs.py](checks/all-rates/graphs.py) | construct the certificate in a different way and compare |
| [test_certificate.py](checks/all-rates/test_certificate.py) | five damaged certificates must be rejected |
| [test_models.py](checks/all-rates/test_models.py) | compares the two constructions of all 34 equations, and tests 135 exact match probabilities |
| [Algebra.lean](lean/all-rates/Algebra.lean) | Lean proofs of parts of the algebra only, see [the scope](lean/faithfulness.md) |

The proof follows. Its notation is its own.

## 1. Theorem and model

**Theorem.** In the unlinked infinite-alleles model of [Song and Slatkin (2007), §§2 and 5.6](https://pmc.ncbi.nlm.nih.gov/articles/PMC2268388/#S31), for every integer $`N\ge1`$, integer $`L\ge2`$ and common mutation probability $`0<u<1`$,

```math
\frac{R_h^M(L)}{R_h^U(L)}=\frac{P_M(L)}{P_U(L)}<2^{L-1}.
```

Here $`P`$ is the probability that two **distinct** sampled gametes agree at all $`L`$ loci. This proves the inequality clause of Conjecture 1, with strictness. The source assumes large $`N`$. We keep finite population sizes exact. [Section 6 of the main proof](proof.md) separately gives convergence to this constant as $`N\to\infty`$ for each such $`u`$ and fixed $`L`$. Thus even with the mutation rate fixed the constant is sharp. The other clause about $`u\uparrow1`$ at fixed $`N`$ is discussed on the [main page](README.md). [Song's DIMACS talk in 2009, slide 34](https://archive.dimacs.rutgers.edu/Workshops/HumanPopulation/Slides/Song.pdf#page=90) already stated the haplotypic endpoint with an $`O(1/N)`$ error.

The proof separates the terms in a power of a sum that use just one parental comparison. Those terms reproduce the unknown moment of order $`L`$ itself. On the U side we can lower bound the remaining products by products of means. On the M side we first reduce them to products involving just two entries, then bound every power of an entry by a quadratic in its centered value. This leaves moments of degree at most four, regardless of $`L`$. Section 6 gives the finite certificate for these moments.

Put

```math
D=2N,\qquad c=1/D,\qquad r=(1-u)^2.
```

In each generation every offspring gamete draws two parental slots. Under U they are independent uniform draws from the $`D`$ labels, allowing repeats. Under M first partition all labels uniformly into $`N`$ disjoint couples. Each gamete independently chooses a uniform couple, with replacement. The two slots are its members in any order. Draws are independent across offspring conditional on the partition in M, and generations use fresh randomness. Each locus in each offspring independently chooses a slot by a fair bit. Mutation independently gives each copy a fresh type with probability $`u`$. These are the sampling and inheritance rules of [§§2.1–2.2 and §5](https://people.eecs.berkeley.edu/~yss/Pub/matchProb-TPB.pdf#page=7).

Condition on the entire pedigree of slot draws, leaving bits and mutations random. Write $`K_{ij}`$ for the conditional match probability at one locus, $`K_{ii}=1`$. This is well-defined by following paths back to meeting or mutation. The probability of still needing an answer at depth $`t`$ is at most $`r^t`$. A mutation before meeting prevents equality and a meeting before mutation gives equality. This construction gives the equilibrium comparisons, exchangeable in distinct labels and stationary under a shift of generation. Conditional independence of unlinked loci gives

```math
P_X(L)=\mathbb E_X K_{ij}^L,\qquad i\ne j,\quad X\in\{M,U\}.
```

The conditional independence observation is standard in pedigree models, as discussed in [PRIOR_WORK.md](PRIOR_WORK.md). Here it follows directly because bits and mutations are independent across loci. Write $`P_i`$ for the two slots of gamete $`i`$ and use primes for the parental generation. For $`i\ne j`$,

```math
K_{ij}=\frac r4\sum_{a\in P_i,\ b\in P_j}K'_{ab}.\qquad\text{(1)}
```

All sums over slots count multiplicity. The pedigree above these slots is independent of their draw.

At a single locus, even conditional on the M partition, the transmitted labels are independent uniform. Hence the common off-diagonal mean satisfies

```math
h=r[c+(1-c)h],\qquad 0<h<1.
```

This proves positivity and the cancellation of the product-rule denominators $`h^L`$. When $`N=1`$, under M every pair of distinct offspring always uses the sole couple. Equation (1) becomes the deterministic iteration $`K=r(1+K')/2`$, whose bounded solution is $`h`$ by contraction. Under U, $`\mathbb E K^L\ge h^L`$ by convexity. Thus $`F\le1<2^{L-1}`$. Below take $`N\ge2`$, so $`0<c\le1/4`$.

Use the variables

```math
x=\frac h{1-h}=\frac{rc}{1-r},\qquad Z_{ij}=\frac{K_{ij}-h}{1-h},\qquad W_{ij}=x+Z_{ij}=\frac{K_{ij}}{1-h}.
```

Then $`-x\le Z\le1`$, $`Z_{ii}=1`$, and off diagonal $`\mathbb E Z=0`$. Equation (1) implies

```math
Z_{ij}=r\left(\frac14\sum_{a\in P_i,\ b\in P_j} Z'_{ab}-c\right) \quad(i\ne j).\qquad\text{(2)}
```

## 2. Removing the terms that repeat one comparison

Fix $`L`$ and set

```math
U= \mathbb E_U(4W_{ij}/r)^L,\qquad M=2\mathbb E_M(2W_{ij}/r)^L,\qquad b=4^{1-L}r^L.
```

Then $`M/U=F/2^{L-1}`$. For four numbers $`w_1,\ldots,w_4`$ let

```math
\Delta(w)=\left(\sum_i w_i\right)^L-\sum_i w_i^L.
```

Its monomials all have nonnegative coefficients and use at least two positions.

Use $`w`$ for the four parental entries $`W'_{ab}`$ from (1). In U, $`U=\mathbb E_U(\sum w_i)^L`$. Each position separately is diagonal with probability $`c`$. In M the two draws choose the same couple with probability $`2c`$. In that case $`(\sum w_i)/2=1+2x+Z'`$ with $`Z'`$ an off-diagonal entry. Otherwise the four labels are distinct. Let $`\mathbb E_d`$ denote the expectation for that latter case in M. Extracting the four pure powers in U and in the distinct case of M gives exactly

```math
\begin{aligned}
[1-(1-c)b]U &= 4c(1+x)^L+\mathbb E_U\Delta(w),\\
[1-(1-2c)b]M &= 4c\,\mathbb E_M(1+2x+Z)^L
                       +2(1-2c)\mathbb E_d[2^{-L}\Delta(w)] .
\end{aligned}\qquad\text{(3)}
```

Indeed an off-diagonal $`W'`$ has $`L`$th moment $`(r/4)^L U`$ in U and $`(r/2)^L M/2`$ in M. The multiplier of $`M`$ on the left is larger than that of $`U`$, both positive. We will strictly order the right sides by proving

```math
\underbrace{\mathbb E_U\Delta(w)}_{\mathcal U}>
\underbrace{4c\left[\mathbb E_M(1+2x+Z)^L-(1+x)^L\right]
+2(1-2c)\mathbb E_d[2^{-L}\Delta(w)]}_{\mathcal M}.\qquad\text{(4)}
```

## 3. A product lower bound in U

For any list of $`s\le L`$ pairs of distinct labels in U, with repetitions and shared vertices allowed,

```math
\mathbb E_U\prod_{e} K_e\ \ge\ h^s.\qquad\text{(5)}
```

To prove it let $`m`$ be the minimum of the left side divided by $`h^s`$ over these lists including the empty one. It exists by finiteness. Suppose $`m<1`$ and take a minimizing list. Expand (1) separately for each edge using independent slot choices for each occurrence. Given the resulting labels, let $`I_e`$ indicate a diagonal. For all surviving off-diagonal factors the bound defining $`m`$ applies to the earlier independent pedigree. It is strict for the empty list, an event of positive probability because all the slots can coincide. Thus the minimizing expectation is strictly greater than

```math
m r^s\,\mathbb E\prod_e [h+(1-h)I_e].
```

Given the slot choices, distinct slot positions are labelled independently and uniformly in U. Any $`j`$ of the equality constraints have joint probability at least $`c^j`$. Indeed on the graph of the $`j`$ constraints on slot positions, each component of $`v`$ vertices needs $`v-1`$ independent equalities, and their total is at most $`j`$. Expand the last product with nonnegative coefficients. Its expectation is at least $`[h+(1-h)c]^s`$, contradicting minimality. This proves (5).

Let $`J`$ count the diagonal positions among the four parental comparisons. Given the labels in these slots, apply (5) in the preceding generation to every monomial of $`\Delta`$. We may lower bound by replacing off-diagonal entries by $`x`$ and diagonal ones by $`x+1`$. In particular,

```math
\mathcal U\ge \mathbb E(4x+J)^L-4c(x+1)^L-4(1-c)x^L.
```

Here $`\mathbb E J=4c`$. Values above one are 2 and 4, with probabilities $`6c^2(1-c)`$ and $`c^3`$. Four requires all labels identical. Two arises if one side repeats its label and the other uses it once ($`4D(D-1)`$ assignments), or both sides use the same two distinct labels ($`2D(D-1)`$). Three equalities imply four. For $`k\ge1`$,

```math
\mathbb E J^k=4c+6c^2(2^k-2)+c^3(2^k-2)(2^k-4).
```

The last term is nonnegative for integer $`k\ge1`$.

Throughout, list the coefficients multiplying $`\binom Lk x^{L-k}`$, with $`y=2^{L-k}`$ in the $`k`$th entry. We obtain $`\mathcal U\ge\sum_{k=0}^L\binom Lk x^{L-k}U_k`$ with

```math
U_0=4^L-4,\qquad
U_k=4c(y^2-1)+6c^2y^2(2^k-2)\quad (k\ge1).\qquad\text{(6)}
```

## 4. A quadratic upper bound in M

We need the following lemma, proved in Section 6. Let $`Z,V`$ be off-diagonal M entries for **distinct unordered pairs** of labels. They may share one label. Then

```math
\begin{aligned}
A=\mathbb E Z^2&\le \tfrac34 c, &
|\mathbb E ZV|&\le 3r^2 c^2,\\
|\mathbb E Z^2V|&\le \tfrac12 c^2, &
\mathbb E Z^2 V^2&\le c^2 .
\end{aligned}\qquad\text{(7)}
```

The bound on the cubic moment applies also after exchanging $`Z,V`$.

Define $`f_0(z)=1,\ f_1(z)=z,\ f_j(z)=z^2`$ for $`j\ge2`$. For $`x\ge0`$ and $`-x\le z\le1`$,

```math
0\le(x+z)^n\le Q_n(x,z)=\sum_{j=0}^n\binom nj x^{n-j}f_j(z).\qquad\text{(8)}
```

For $`n=0,1`$ this is equality. For $`n\ge2`$ the remainder after constant and linear terms is

```math
z^2 n(n-1)\int_0^1(1-t)(x+tz)^{n-2}\,dt.
```

The integral only increases on replacing $`z`$ by 1, giving (8). Equivalently the quotient of the remainder by $`z^2`$ is the polynomial $`\sum_{i=0}^{n-2}(n-1-i)x^{n-2-i}(x+z)^i`$, which gives the same comparison.

Applying (8) with base $`1+2x`$ to the first expectation in (4), the coefficients of the resulting bound on $`\mathbb E_M(1+2x+Z)^L`$ are $`y S_k`$, where

```math
S_k=1+(2^k-1-k)A.
```

Indeed after selecting $`k`$ factors outside $`2x`$, we sum $`\binom kj\mathbb E f_j(Z)`$ over $`j`$ of those factors.

For the other expectation, split the four positions into two groups, with averages $`a=(w_1+w_2)/2`$, $`d=(w_3+w_4)/2`$. Write

```math
B(s,t)=(s+t)^L-s^L-t^L=\sum_{i=1}^{L-1}\binom Li s^i t^{L-i}.
```

We have the identity

```math
2^{-L}\Delta(w)= B(a,d)+2^{-L}[B(w_1,w_2)+B(w_3,w_4)].
```

Since $`B`$ is separately convex on nonnegative inputs, $`B(a,d)`$ is at most the average of the four cross-group values $`B(w_i,w_j)`$. Thus it suffices to bound the expectation of $`B(x+Z,x+V)`$ uniformly for two distinct entries, with overall factor $`1+2^{1-L}`$. Distinctness of the four parental labels is important here.

For every mixed term in $`B`$ replace the two powers by the corresponding nonnegative $`Q`$ from (8) and multiply. To calculate the bound, first include the two unmixed terms **also** with their $`Q`$ replacements, and then subtract these exact replacements. The coefficient for $`k`$ in the full expansion is

```math
y H_k,\qquad H_k=\sum_{j=0}^k\binom kj\mathbb E[f_j(Z) f_{k-j}(V)].
```

Indeed choose $`k`$ positions among $`L`$ for deviations, give $`j`$ of them to the first entry and the rest to the second, and independently give each of the $`L-k`$ positions carrying $`x`$ to either entry. The subtracted coefficient is $`2\mathbb E f_k(Z)`$. Thus for the mixed terms alone the coefficient is $`y-2`$ for $`k=0`$, zero for $`k=1`$, and for $`k\ge2`$ it is

```math
2(y-1)A + y\sum_{j=1}^{k-1}\binom kj\mathbb E[f_j(Z) f_{k-j}(V)] .
```

For $`k=2`$ the sum is bounded by $`6r^2c^2`$. For $`k\ge3`$ the two end terms together cost at most $`kc^2`$, and the rest at most $`(2^k-2-2k)c^2`$ by (7).

Consequently $`\mathcal M\le\sum_{k=0}^L\binom Lk x^{L-k}M_k`$, where we may take the following bounds, using $`2(1-2c)(1+2^{1-L})\le3`$ on nonnegative majorants.

```math
\begin{aligned}
M_0 &=4c(y-1)+3(y-2),\\
M_1 &=4c(y-1),\\
M_k &=\tfrac{17}{2}c(y-1)+3yc^2(2^k-1-k+D_k) &&(k\ge2),\\
D_2 &=6r^2,\qquad D_k=2^k-2-k &&(k\ge3).
\end{aligned}\qquad\text{(9)}
```

Here $`17/2=4+3\cdot 2\cdot(3/4)`$. Although $`x,c,r`$ are related, these are valid termwise estimates at their actual values. No independence of the centered entries was used.

## 5. All lengths at once

For $`k=0`$, $`y=2^L\ge4`$, so $`U_0-M_0\ge y^2-4y+3>0`$ because $`4c\le1`$. For $`k=1`$ the difference is $`4cy(y-1)>0`$.

Consider $`2\le k<L`$, so $`y\ge2`$. For the terms linear in $`c`$, $`4(y+1)>17/2`$. For the quadratic terms, at $`k=2`$ we have $`3(1+6r^2)\le21<12y`$. At $`k\ge3`$ we have

```math
3(2^{k+1}-3-2k)<6(2^k-2)\le6y(2^k-2).
```

These comparisons give $`U_k>M_k`$. The last displayed strict inequality against $`6(2^k-2)`$ works also at $`k=L\ge3`$ since then $`y=1`$ and both linear terms vanish.

At $`k=L=2`$ the difference is $`(9-18r^2)c^2`$. Combine it with the $`k=1`$ contribution $`16cx`$. As $`x=rc/(1-r)\ge r^2 c`$, the sum is at least $`(9-2r^2)c^2>0`$. This proves (4) in all cases. By (3) we obtain $`U>M`$ and hence the theorem, subject only to (7).

## 6. Proof of the moment lemma

Here is a finite rational certificate for (7). The data are the 120 integers in [weights.json](checks/all-rates/weights.json). The standalone [checker](checks/all-rates/check.py) is independent of their construction. This section gives the full rules to verify the certificate.

**Rows of the moment system.** Use loopless undirected multigraphs with 2, 3 or 4 edges and no isolated vertices, up to renaming vertices. Vertices are distinct gamete labels and each edge is one occurrence of a centered variable. A string such as 010102 is read in successive pairs, so it has edges $`01,01,02`$. Set $`m_g=\mathbb E_M\prod_{ij\in g} Z_{ij}`$, independent of the choice of distinct labels by exchangeability. Use $`m_\varnothing=1`$ and $`m_{01}=0`$.

There are 3, 8 and 23 rows at orders 2, 3 and 4. Keep only graphs with at most $`2N`$ vertices. In fact closure of the listed rows suffices. For $`k`$ edges, (2) gives

```math
m_g=r^k\sum_h R_{gh}(c)m_h.\qquad\text{(10)}
```

To compute $`R`$, independently choose a bit for each of the $`2k`$ edge endpoints, using one common couple draw per vertex. These independent choices expand the product of the averages in (2), even with repeated edges. For each edge the selected labels $`i,j`$ give the factor $`Z'_{ij}-c`$. A loop gives $`1-c`$. For each ordinary edge retain it or delete it with factor $`-c`$, by distributivity, and discard isolated vertices. The resulting graph is $`h`$. Average the resulting weights over the choices of couples and bits. The pedigree of the preceding generation is independent and exchangeable, justifying the use of $`m_h`$. Only the retention of every edge with no loops can give another graph of order $`k`$. In particular $`R_{gg}\ge0`$.

**Exact enumeration.** Pair members can be named by their couple index and a bit. At a vertex of degree $`d`$ expose the other $`d-1`$ bits relative to its first bit, all $`2^{d-1}`$ lists equally likely. With $`j`$ couples used so far, the vertex takes a new couple with probability $`1-2jc`$, calling its first transmitted member 0 by symmetry. Or it takes any previous couple and either first member, each such option with probability $`c`$. This rule is valid because that first bit is uniform and independent of the relative bits. When $`j=N`$ the new-couple weight is zero. A formal branch past this point has zero total weight at this $`c`$.

With $`v`$ vertices and $`s`$ couples used, each resulting configuration has weight

```math
2^{v-2k}c^{v-s}\prod_{j=0}^{s-1}(1-2jc).
```

Use the expansion in (10) after sampling all the endpoints. For graph identification the checker tabulates all edge orders and all choices of orientation of each supplied graph, renaming vertices in order of appearance. It checks that no two keys encode the same graph. Every generated nonzero term must be represented or reduce to the empty graph or the single edge. Terms leading to more than $`2N`$ vertices at the two small sizes are checked to vanish there.

**Certificate inequalities.** Write $`a_g=1`$ when $`g`$ uses two vertices, $`a_g=2`$ otherwise for a listed nonempty graph, and $`a_\varnothing=0`$. Let $`w_g`$ be the supplied integer divided by $`10^6`$, let $`w_\varnothing=1`$, and omit the single edge. Put $`b_g=w_g c^{a_g}`$. We check $`w_g>0`$ and

```math
R_{gg}b_g+\sum_{h\ne g}|R_{gh}|b_h < b_g.\qquad\text{(11)}
```

The empty graph occurs only as a column. Take the maximum of $`|m_g|/b_g`$ over the rows and this column. If it exceeds 1, it is attained at a row, and (10) and (11) bound that value strictly below itself. Thus $`|m_g|\le b_g`$ throughout. Reapplying (10) gives $`|m_g|\le r^k b_g`$ as well. The weights satisfy the caps

```math
\begin{array}{c|c}
g& w_g\text{ at most}\\\hline
0101&3/4\\
0102,\ 0123&3\\
010102,\ 010123&1/2\\
01010202,\ 01012323&1
\end{array}
```

These are precisely the required pairs, covering adjacent and disjoint edges. This proves (7) once (11) is checked.

**Checking every population size.** Use intervals $`[0,1/16]`$, $`[1/16,1/8]`$ for $`N\ge4`$ and singletons $`1/6,1/4`$ for $`N=3,2`$. Set $`\delta_g=1`$ if $`v=2k`$ and 0 otherwise. In each row form

```math
T_{gh}=(R_{gh}-\mathbf1_{g=h})c^{a_h-a_g-\delta_g}.
```

This divides the residual by a common positive power of $`c`$ after including the powers in $`b_h`$. The checker collects coefficients and verifies there are no negative powers and the degrees are at most eight. On each interval $`[l,d]`$, compute

```math
p_{gh}(t)=(1+t)^8 T_{gh}\!\left(\frac{l+dt}{1+t}\right).
```

For each $`i=0,\ldots,8`$, the coefficient gap

```math
-w_g[t^i]p_{gg}-\sum_{h\ne g}w_h\left|[t^i]p_{gh}\right|
```

is strictly positive. This implies (11) by the triangle inequality for $`t\ge0`$. The leading coefficient checks the right endpoint, and a singleton uses $`l=d`$. The value zero of $`c`$ is only an auxiliary endpoint for the polynomial checks. All populations in the theorem have $`c>0`$.

For reproducibility the table gives the minimum gap after dividing by $`\binom8i`$. Run `python3 -B checks/all-rates/check.py` to compute every entry using integers and rational arithmetic.

| Range of $`c`$ | Rows | Gaps | Minimum normalized gap |
|---|---:|---:|---:|
| $`[0,1/16]`$ | 34 | 306 | $`199/2000000`$ |
| $`[1/16,1/8]`$ | 34 | 306 | $`50967/512000000`$ |
| $`\{1/6\}`$ | 32 | 288 | $`223/2250000`$ |
| $`\{1/4\}`$ | 20 | 180 | $`397/4000000`$ |

The construction in [generate.py](checks/all-rates/generate.py) and [graphs.py](checks/all-rates/graphs.py) instead expands the subproducts from centering **before** assigning couples. It enumerates equality partitions of their vertices and all bit strings on the retained edges. It seeks positive row bounds by solving linear systems at selected Bernstein coefficients. The search for weights plays no role in the proof once the displayed rational inequalities have been checked.

