# Match limits at finite population size

## 1. Statement and convention

Song and Slatkin, [*A graphical approach to multi-locus match probability computation: Revisiting the product rule*](https://doi.org/10.1016/j.tpb.2006.11.005), Theoretical Population Biology **72** (2007), 96–110, [§5.6, Conjectures 1 and 2](https://people.eecs.berkeley.edu/~yss/Pub/matchProb-TPB.pdf#page=32), posit the equalities quoted in [README.md](README.md). Use the paper's neutral infinite-alleles model, at equilibrium, with unlinked loci, common mutation probability $`0<u<1`$, and write

```math
D=2N,\qquad q=1-u,\qquad m=2p.
```

Here $`p=1`$ means a haplotype and $`p=2`$ an unordered diploid genotype. Sample $`m`$ distinct gametes without replacement, split into two groups of $`p`$. Thus $`N\ge p`$. At every locus the two multisets of alleles must agree. Write $`P_X`$ for this probability and $`F=P_M/P_U`$, suppressing $`p,L,N,u`$. We take $`L\ge1`$. The source assumes $`N`$ large in its Section 2. We keep $`N`$ finite and exact, since its Section 5.6 states the equalities as independent of $`N`$.

**Theorem.** For each finite $`N`$, $`F`$ equals the paper's ratio of product-rule ratios. Its limit as $`u\uparrow1`$ is $`A_M/A_U`$ given by (2) below. It is 1 at $`L=1`$ and **strictly less** than $`2^{p(L-1)}`$ at every $`L\ge2`$. At $`L=2`$ the two limits in order are

```math
\boxed{\frac{2D}{D+3}},\qquad
\boxed{\frac{2D^3(4D+1)}{2D^4+11D^3+28D^2-30D+5}}.
```

For fixed $`L`$, as $`N\to\infty`$ the limits approach $`2^{p(L-1)}`$. Section 6 also proves the population-first and joint limits. For haplotypes, [Yun S. Song's talk of 27 April 2009](https://archive.dimacs.rutgers.edu/Workshops/HumanPopulation/Slides/Song.pdf#page=90) (slide 34) already stated the limit as $`2^{L-1}+O(1/N)`$, without proof on the slides.

**Model check.** [Sections 2 and 5](https://pmc.ncbi.nlm.nih.gov/articles/PMC2268388/) distinguish the sample from the preceding generation's reproductive draws. In U each offspring gamete takes two independent uniform slots in $`[D]`$, allowing repetition. In M the generation has one common uniform partition of the $`D`$ labels into $`N`$ pairs. Each offspring gamete independently draws one of those pairs uniformly with replacement. Arbitrarily order each pair. Each gamete chooses a slot with a fair independent bit at each locus. Section 2.2 gives probability $`2^{-L}`$ for each inheritance word. The choices are independent between offspring, with fresh reproduction each generation. Mutations are independent across copies and generations and of reproduction. Each mutant has a fresh unique type at its locus. These are also the independence conventions of the paper's split, merge and mutation rules.

In particular §5.2 uses four distinct gametes and the union over the four two-locus choices of straight or crossed pairings (Figs. 13–14). An overlap counts just once. This allows the orientation to change between loci. At one locus, conditional even on the M partition, all transmitting labels are independent uniform on $`[D]`$ under either model. Thus the one-locus ancestral process including mutations has the same law under both. Its match probability is positive by immediate coalescence and no mutation. The product-rule denominators cancel exactly.

One may construct the equilibrium comparisons by tracing copies backwards to their most recent mutations. The probability any of the $`mL`$ paths still needs an allele from depth $`t`$ is at most $`mLq^t`$, by a union bound, so comparison is almost surely determined in finite time and independent in the limit of the starting population. Equivalently two alleles agree exactly when their paths meet before either suffers a mutation, with mutations checked on the descending copies up to that meeting. This construction avoids any need for a stationary distribution on actual allele names.

## 2. Removing mutation

Let $`A_X`$ be the probability that at each locus the **transmitting parental gamete labels** agree as multisets across the two groups. No mutations are included in $`A_X`$. Then

```math
0\le P_X/q^{mL}-A_X\le Lp^2q^2.\qquad\text{(1)}
```

Indeed a mutation on any sampled copy makes a match impossible, since the copies at that locus are distinct and a new type cannot occur on the other side. Conditioning on the absence of all these mutations divides by $`q^{mL}`$ and leaves the pedigree and earlier generations unchanged. Label agreement suffices. If a match occurs without label agreement, at some locus some cross-group comparison must be an allele equality between distinct parental gametes. Conditional on the first-step draws and transmissions, each such equality requires absence of mutations on both those parental copies in their own generation. Its conditional probability is at most $`q^2`$. There are $`Lp^2`$ possible comparisons. This argument requires no independence among the comparisons. Since $`A_U>0`$ (all slots can be the same), (1) proves the quotient limit at fixed $`N`$.

## 3. Exact formulas for all lengths

Use $`(d)_k=\prod_{i=0}^{k-1}(d-i)`$, zero for integers $`0\le d<k`$. Set $`(d,s)=(D,2m)`$ for U and $`(N,m)`$ for M. The $`s`$ independent draws have equality partition $`\pi`$. A specified partition with $`k`$ blocks has probability $`(d)_k/d^s`$ by injectively labelling its blocks. Let $`c(\pi)`$ be the number of successful one-locus bit strings among $`2^m`$. In U the selected block is the transmitted label, and in M the label is the ordered pair (block, bit), because different couples are disjoint. Loci are independent conditional on these draws. Hence with $`v_X(k,c)`$ the number of such partitions,

```math
A_X=\frac{\sum_{k,c>0} v_X(k,c)(d)_k c^L}{d^s 2^{mL}}.\qquad\text{(2)}
```

Here are the complete positive rows, with entries $`(c,v)`$.

| k | h U | h M | g U | g M |
|---|---|---|---|---|
|1|(4,1)|(2,1)|(16,1)|(6,1)|
|2|(2,6)| |(4,24), (6,40), (8,48), (16,2)|(4,2)|
|3|(1,4)| |(1,16), (2,192), (3,128), (4,376), (8,24)| |
|4| | |(1,256), (2,656), (4,88)| |
|5| | |(1,272), (2,96)| |
|6| | |(1,32)| |

In M the two sides must draw the same multiset of couples. One shared couple gives two ways to match bits for haplotypes and $`1+4+1=6`$ ways for genotypes. Two distinct couples give two relative orders and four successful words per order. Thus

```math
A_{hM}=\frac{2^L}{4^L N},\quad
 A_{gM}=\frac{N6^L+2N(N-1)4^L}{16^L N^4},\quad
 A_{hU}=\frac{D4^L+6(D)_2 2^L+4(D)_3}{4^L D^4}.
```

**Reproducible finite proof of the table.** For each $`1\le d\le s`$ use the actual names $`0,\dots,d-1`$. For U take each unordered slot pair $`i\le j`$ with weight 2 if unequal and 1 otherwise. For M take $`(2i,2i+1)`$ with weight 1. For a group of $`p`$ gametes and fixed slots, form the histogram of transmitted multisets over its $`2^p`$ words. For two groups the inner product of histograms is exactly $`c`$, counting even identical transmissions from different words. Sum the products of the group weights by this inner product. For each positive $`c`$ the result must equal $`\sum_k v(k,c)(d)_k`$. This determines every entry uniquely since at $`d=k`$ the diagonal is $`k!`$, and there are at most $`s`$ blocks. The program [checks/check.py](checks/check.py) implements these loops and tests every equality.

A second certificate method under U fixes the successful word to select the first slot of each gamete. Swapping slots permutes the partitions and preserves $`c`$, so the count left at each $`(k,c)`$ is $`cv/2^m`$. The first slots have canonical names $`(0,0)`$, $`(0,0,0,0)`$, or $`(0,1,0,1)`$ with the last order also swapped on the right. Expose each spare slot by choosing any existing name or the next new name. Exchanging the last two gametes gives identical counts for the two orders. The Lean kernel checks these weighted counts by explicit reduction. Sections 4–5 give a derivation of the counterexamples and strictness independent of any table enumeration.

## 4. Two loci by hand

**Haplotypes.** In [Figs. 10 and 11](https://people.eecs.berkeley.edu/~yss/Pub/matchProb-TPB.pdf#page=20), take the last equation for $`G_3`$ in each figure. Divide out $`q^4`$ and let $`q\downarrow0`$. Every nonempty parental comparison graph vanishes since it requires at least two copies free of mutation. With $`f(n,k)=(D)_k/D^n`$ from equation (2) of the paper, the constant terms in U are

```math
r^2[f(4,2)+f(4,1)]+2r(1-r)f(3,1)+(1-r)^2 f(2,1)
 =r^2/D^2+2r(1-r)/D^2+(1-r)^2/D.
```

In M they are $`r^2/D+0+(1-r)^2 f(2,1)`$. At $`r=1/2`$ this gives

```math
A_{hU}=\frac{D+3}{4D^2},\qquad A_{hM}=\frac{1}{2D}.
```

This agrees with (2). The zero mixed term in M reflects the impossibility of matching a single transmitted gamete to both members of a disjoint pair.

**Genotypes.** In U a single gamete transmitting label $`i`$ at locus one transmits $`j`$ at locus two with probability $`K_{ij}/(2D)`$, where $`K_{ij}=1+D\mathbf1_{i=j}`$. Indeed with probability $`1/2`$ the slot stays the same, otherwise the other slot is independent uniform. Across gametes the conditional laws are independent. This kernel also gives $`A_{hU}=D^{-1} S/(2D)^2`$ with $`S=\sum_j K_{ij}^2=D(D+3)`$.

For locus one, each ordered quadruple has probability $`D^{-4}`$. Of the successes, $`D`$ have all names equal and $`2D(D-1)`$ have distinct names $`i,k`$ on the left, repeated in either order on the right. Relabel the right gametes to align the first locus. Sum over straight and crossed matches at the second locus and subtract their intersection (all four names equal there), exactly as in §5.2 of the paper. In units of $`(2D)^{-4}`$ the two conditional probabilities are

```math
B_{=} = 2S^2-[(D+1)^4+D-1],\qquad
 B_{\ne}=S^2+(3D)^2-[2(D+1)^2+D-2].
```

Here $`\sum_j K_{ij}K_{kj}=3D`$ for $`i\ne k`$, and the common subtraction is $`\sum_j K_{ij}^2K_{kj}^2`$ with $`k=i`$ in the first case. Therefore

```math
A_{gU}=\frac{D B_{=} +2D(D-1) B_{\ne}}{16D^8}
 =\frac{2D^4+11D^3+28D^2-30D+5}{16D^6},\qquad
 A_{gM}=\frac{36N+32N(N-1)}{256N^4}=\frac{4D+1}{8D^3}.
```

The two quotients give the displayed theorem. For the genotype the difference between four times the denominator polynomial and the numerator is $`42D^3+112D^2-120D+20>0`$ for $`D\ge4`$. For the haplotype the gap below 2 is $`6/(D+3)`$.

## 5. Strictness for all lengths

Condition separately in each model on immediate label success at the first locus. Write $`C_X`$ for the count $`c`$ of successful bit strings for the resulting random parental draws. This conditioning weights the original draws in proportion to $`c`$. The conditioning event has the same probability in both models, $`1/D`$ or $`(2D-1)/D^3`$, by uniform independent transmission. With $`t=L-1`$,

```math
\frac{A_M}{A_U}=\frac{\mathbb E[C_M^t]}{\mathbb E[C_U^t]}.\qquad\text{(3)}
```

Indeed the other $`t`$ words are independent given the draws and each succeeds with probability $`c/2^m`$. For $`t=0`$ the ratio is 1.

In U, after revealing the first word and its selected labels, the spare slot of the first gamete is still independent uniform. With probability $`1/D`$ its label duplicates the selected one. Flipping just this bit gives another success. Thus for $`t\ge1`$

```math
\mathbb E[C_U^t]\ge 1+(2^t-1)/D.
```

For haplotypes $`C_M/2=1`$. For genotypes $`C_M/4`$ is 1 or $`3/2`$, the latter with probability

```math
\frac{6N}{6N+8N(N-1)}=\frac{3}{2D-1}
```

by the two M cases. Convexity of $`x^t`$ gives $`(3/2)^t-1\le(2^t-1)/2`$. Hence

```math
\mathbb E[(C_M/4)^t]\le 1+\frac{3(2^t-1)}{2(2D-1)}
 <1+\frac{2^t-1}{D}
```

since $`D\ge4`$. Equation (3) proves both strict comparisons.

As $`D\to\infty`$, conditional on the U first-locus success, the spare labels are all distinct and avoid the selected ones with probability tending to 1 (a union bound over at most $`m^2+\binom m2`$ possible equalities). Then only the original word succeeds, so $`C_U\to1`$ in probability. The counts are bounded by $`2^m`$, and $`C_M\to 2^p`$ in probability by its displayed law. For fixed $`t`$ their moments converge, giving $`2^{pt}`$. In particular the finite limits cannot be independent of population size at any $`L>1`$.

## 6. Taking population size first

This section is independent of the finite table. In fact it works for two groups of any fixed size $`p\ge1`$, requiring multiset equality at each locus. Keep $`L`$ fixed. Put

```math
a=2^{1-L},\qquad b_U=a^2,\quad b_M=a.
```

For each $`q_0<1`$ with $`q_0>0`$, uniformly in $`0<q\le q_0`$, we claim

```math
D^p\frac{P_X}{q^{2pL}}
 = p!\left(\frac{b_X}{1-a^2q^{2L}}\right)^p + O_{p,L,q_0}(D^{-1}).\qquad\text{(4)}
```

Consequently $`F\to 2^{p(L-1)}`$ at each fixed $`0<u<1`$ and also jointly as $`N\to\infty`$, $`u\uparrow1`$. The two iterated limits agree. The point of the finite correction is that increasing mutation alone at fixed population does not attain the claimed values.

**Histories.** Condition on no mutation in the sample as in (1). Trace all $`mL`$ paths, even after meetings, ignoring mutation for the construction of ancestry. Paths at the same locus in one gamete share that locus's subsequent ancestry. At any depth group paths by current gamete and expose the reproductive draws of each occupied gamete only once. In U expose only the slots used by some path at that step, choosing the independent inheritance bits first. In M expose one couple draw per occupied gamete. One may index the couples and their members afresh each step. Given the past, draws are independent uniform on $`D`$ or $`N`$ names respectively. In M different couples never share a member.

Call each draw after the first occurrence of its name **within the same step** a repeat. There are at most $`B=2mL`$ draws per step. For any $`r\ge1`$, the probability of at least $`r`$ repeats through depth $`n`$ is bounded by

```math
\binom{Bn}{r}(2B/D)^r.
```

Pad each step to $`B`$ positions with dummy nonrepeats. Each position conditionally repeats with probability at most $`2B/D`$. Iterate conditional expectation for any fixed $`r`$ positions and take the union bound.

A witness to matching consists of a bijection of the groups at each locus, with every matched pair meeting before any mutation along its two branches. Such a witness exists exactly on a match, almost surely by Section 1. On a match let $`n`$ be the earliest depth by which some such witness is complete. Given the pedigree, that event requires some pair of paths at some locus to meet for the first time at depth $`n`$, with no mutations on its two branches. After the sample conditioning this costs at most $`Lp^2 q^{2(n-1)}`$ by a union bound. Consequently the contribution with at least $`p+1`$ repeats by completion, summed over $`n\ge1`$, is at most

```math
Lp^2\sum_{n\ge1} q_0^{2(n-1)}\binom{Bn}{p+1}(2B/D)^{p+1}
 = O_{p,L,q_0}(D^{-p-1}).
```

**Histories with the minimum number of repeats.** At a given locus the decrease in the number of distinct ancestors per step is at most the repeat count. In U restrict the list of draws to the slots used at the locus. Each name with $`j`$ occurrences contributes $`j-1`$ repeats, and restricting the list cannot increase this. In M restrict to the gametes carrying that locus and then distinguish the transmitted members of each couple, which can only decrease the number of mergers. By completion at most $`p`$ distinct ancestors remain from $`2p`$ at each locus, so at least $`p`$ repeats are needed.

If there are exactly $`p`$, every step attains equality at every locus. All final groups at each locus are pairs, one from each side, since they must be unions of witness pairs. Thus every repeated name occurs exactly twice. In U **both** of those slots must be used at every locus, since omitting even one occurrence loses a merger. In M both users must carry every locus and choose the same member as each other at each locus. Each such event merges two lines at every locus, and no line already merged at a locus can merge again there.

To see why this synchronizes the witnesses, consider the first time the paths of one sampled gamete participate in a merger at any locus. Until then its paths cannot have joined those of a different gamete, even at different loci, since sharing a parental label from distinct gametes would have required a repeat, forcing a merger at every locus. Nor could paths separated into different gametes reunite without such a repeat. At this first merger the participating gamete must carry all loci. Hence the sample gamete has never split before the merger. Both participants have this property, since an already merged participant would violate the final pair sizes. They merge as one common pair at all loci. This proves a single bijection across loci and a single meeting time for each of its pairs. Paths after their meeting may split freely, subject only to avoiding further repeats.

**Summing the minimum histories.** Fix one of $`p!`$ bijections and times $`n_1,\ldots,n_p\ge1`$ for its pairs, and set $`n=\max_i n_i`$. At each step strictly before a pair meets, each of the two gametes must keep all loci in a single slot, with joint probability $`a^2`$. At the meeting step U again requires this with probability $`a^2`$ and then equality of the two used labels with probability $`1/D`$. In M the couple draws must coincide with probability $`1/N`$, and the two inheritance words must agree, with probability $`2^{-L}`$. The meeting factor in either case is $`b_X/D`$. The pre-meeting branch mutations further contribute $`q^{2L(n_i-1)}`$ for each pair, since the sample is already conditioned. No mutation restrictions apply above meetings.

Thus, ignoring the avoidance of unintended repeats, the product of the required factors is

```math
W=\prod_{i=1}^p (b_X/D)(a^2q^{2L})^{n_i-1}.
```

More precisely the probability of the specified minimal history is between $`W(1-2nB^2/D)`$ and $`W`$. Indeed at each step conditional on preceding success, impose the required bit patterns and equalities for the disjoint scheduled pairs. These have exactly the indicated probabilities. Conditional on these, each group of equated draws and each remaining singleton draw has an independent uniform name. Even conditioning on all other bits, a union bound gives at most $`2B^2/D`$ probability of any unintended equality at this step. This bound is uniform over the paths of already merged pairs. Multiplication of the stepwise bounds (using zero for a negative lower bound) proves the estimate. The mutation factors are valid independently given such histories because the pre-meeting copies are distinct at each locus. These events are disjoint over the schedules and bijections, since the final pair groups and their first meeting times are unique.

Summing $`W`$ gives the geometric series in (4) divided by $`D^p`$. The total avoidance error is $`O(D^{-p-1})`$ since $`\max_i n_i\le\sum_i n_i`$ and the geometric series with one extra linear factor converges uniformly for $`q\le q_0`$. Adding the earlier bound for extra repeats proves (4). Its U leading coefficient is bounded away from zero, justifying division. This argument gives no uniform estimate as $`u\downarrow0`$.

## 7. Dependence on population and length

Here $`F_L^*`$ means the fixed-population high-mutation limit. Two consequences clarify the numerical trends.

**Population.** For each $`L>1`$, both $`F_L^*`$ increase strictly with $`N`$. For haplotypes put $`z=2^t`$, $`t=L-1`$. By (2),

```math
\frac{z}{F_L^*}=1+\frac{3(z-1)}{D}+\frac{(z-1)(z-2)}{D^2}.
```

Hence at fixed $`L`$ the haplotypic limit is $`z-3z(z-1)/(2N)+O(N^{-2})`$.

For genotypes set $`G_t=\sum_{k,c} (cv/16)(D)_k c^t`$ using g U. In (3) the U expectation is $`G_t/G_0`$, where $`G_0=D^5(2D-1)`$ by the one-locus probability. Thus

```math
\frac{4^t}{F_L^*}
 =1+\frac{(G_t-G_0)/D^5 - 3((3/2)^t-1)}
             {2D-1+3((3/2)^t-1)}.
```

The numerator of the fraction is positive at admissible $`D`$ by Section 5. We show it decreases, while the denominator increases.

For $`j=3,4,6,8,16`$ let $`T_j=\sum_{k}\sum_{c\ge j}(cv/16)(D)_k`$, where the restriction is only $`c\ge j`$ and all $`k`$ are included. Let $`i`$ be the predecessor of $`j`$ in $`2,3,4,6,8,16`$. Telescoping the increments of $`c^t`$ along the support, starting with the line through $`1,2`$, gives

```math
G_t-G_0=(2^t-1)(G_1-G_0)+
 \sum_j [j^t-i^t-(j-i)(2^t-1)] T_j.
```

All bracketed coefficients are nonnegative by convexity. Section 4 or direct expansion gives

```math
(G_1-G_0)/D^5=12+28/D-30/D^2+5/D^3,
```

strictly decreasing for $`D\ge4`$ since $`28D^2-60D+15>0`$. Each $`T_j/D^5`$ decreases as well. For transparency, the coefficients of $`5T_j-DT_j'`$ in ascending powers of $`D-4`$, obtained by multiplying out the table, are

| j | 0 | 1 | 2 | 3 | 4 |
|---|---:|---:|---:|---:|---:|
|3|1840|3344|1761|348|22|
|4|1456|2576|1401|300|22|
|6|1520|1208|303|24|0|
|8|1040|908|258|24|0|
|16|80|44|6|0|0|

The program `checks/check.py` checks these degree-at-most-four identities at five distinct points. This proves strict increase in population for the genotypic ratio too.

**Length.** At any fixed finite population both sequences are unimodal in $`L`$, with at most a two-term plateau at the maximum, and tend to zero. In (2), up to a positive factor independent of $`L`$, write the quotient as $`\sum_b w_b b^L/\sum_c v_c c^L`$, using M bases $`b`$ and U bases $`c`$ and absorbing the falling factorials into nonnegative weights. The largest positive-weight U base is $`2^m`$, strictly larger than every M base. This gives decay to zero.

The sign of $`F_{L+1}^*-F_L^*`$ is the sign of

```math
\sum_{b,c}w_b v_c (b-c)(bc)^L.
```

For haplotypes $`b=2`$ and positive terms have $`bc<4`$, negative ones $`bc>4`$. For genotypes $`b=4,6`$. Positive terms have $`bc\le24`$ and negative ones $`bc\ge24`$, by the support table. Dividing by $`4^L`$ or $`24^L`$ respectively gives a strictly decreasing expression, since the largest U base yields a strictly decreasing negative term diverging to minus infinity. This proves the shape assertion, including the possibility of a maximum at the first length. In particular the increases observed over small ranges of lengths cannot continue indefinitely in this limit.

## 8. Comparing the two effects

An additional consequence of the counts is that, for $`N\ge2`$,

```math
W_t=\frac{F_{g,t+1}^*}{(F_{h,t+1}^*)^2}
```

starts at 1, increases strictly in integer $`t\ge0`$, and for $`t\ge1`$ decreases strictly with $`N`$ to 1. This section uses a second small finite certificate and is independent of the proof of the conjecture verdicts.

Write $`H_t=\sum_{k,c}(cv/4)(D)_k c^t`$ using h U. With $`G_t`$ as in Section 7, the moment formulas give

```math
W_t=P_t/Q_t,\qquad P_t=H_t^2[2D-4+3(3/2)^t],\quad Q_t=D G_t.
```

Here $`P_t,Q_t`$ are polynomials in $`D`$ with coefficients that are finite exponential sums in $`t`$. The denominator is positive even for real $`D\ge4`$. In $`G_t`$ the only possibly negative term is $`2(D)_6`$ when $`4<D<5`$, and adding $`(17+12\cdot 2^t)(D)_5`$ makes their sum nonnegative. The $`k=1`$ term is strictly positive.

Set $`x=D-4`$. Expand

```math
B_t=P_{t+1}Q_t-P_t Q_{t+1},\qquad
 C_t=P_t Q_t'-P_t' Q_t
```

in powers of $`x`$, with derivatives in $`D`$. Degrees are at most 14 and 13, respectively, since both inputs have degree at most 7. For each coefficient collect equal bases, discard zero terms and write it as $`\sum_i a_i b_i^t`$ with $`b_1>\dots>b_s>0`$. The finite checks are as follows.

* For $`B`$ the nonzero degrees are 0 through 13. For each of these degrees all prefix sums $`\sum_{i\le j}a_i b_i^{t_0}`$ are positive for $`t_0=0`$.
* For $`C`$ the nonzero degrees are 0 through 12. The same prefix condition holds at $`t_0=2`$, and every such coefficient is positive at $`t=1`$.

The certificate [checks/comparison.json](checks/comparison.json) records, by increasing degree, the term count, minimum prefix, total at $`t_0`$ and value at 1. To reproduce the calculation without formal polynomial multiplication, at each $`D=4,\ldots,18`$ evaluate the input weights and their derivatives by the product rule. A term $`r b^t`$ in $`P`$ and $`s c^t`$ in $`Q`$ contributes $`(b-c)rs`$ to base $`bc`$ in $`B`$ and $`rs'-r's`$ to that base in $`C`$. Interpolate each base in $`x`$ by forward differences. The 15 points suffice by the degree bounds. The program [checks/check_comparison.py](checks/check_comparison.py) executes exactly these operations using rational arithmetic.

For $`t\ge t_0`$, multiply the sequence of summands at $`t_0`$ by $`b_i^{t-t_0}`$. These factors are positive and nonincreasing. By summation by parts the new sum is the last prefix times the last factor plus the sum of earlier prefixes times successive factor drops. It is strictly positive. Thus $`B_t>0`$ for $`t\ge0`$, and $`C_t>0`$ for $`t\ge1`$, throughout $`x\ge0`$. Cross multiplication and differentiation prove the two monotonicities. The limit follows from Section 5.
