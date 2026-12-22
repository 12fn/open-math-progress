# The sharp asymptotic lower bound is one step

## Setting and result

Use [Rosenberg (2005), §§2 and 5](https://rosenberglab.stanford.edu/papers/adaptive.pdf#page=6). Two words are neighbors if they differ in exactly one letter. Fitness is nonnegative. A peak has strictly higher fitness than every neighbor. Greedy adaptation stops at a peak, including at time zero, and otherwise moves to the fittest neighbor. All starts below are uniform and independent of the landscape.

**Theorem.** On the binary cube of each dimension $`n\ge7`$, put
```math
k=\lfloor\log_2(n+1)\rfloor,\qquad m=2^k,\qquad p=1/m.
```
There is a finite random field of distinct nonnegative rational fitnesses with identical one-point laws and positive adjacent correlation. In every realization the peak fraction is $`p`$, and the greedy walk has probabilities $`p,1-p`$ of lengths zero and one, respectively. Correlation is positive both for any fixed edge over the field law and for a uniform oriented edge within any one realization.

Thus the revised conjecture is false. The sharp asymptotic lower bound under (i)–(iii) is **1**. Indeed $`m\le n+1<2m`$, so $`p\to0`$. By Rosenberg's Lemma 2, every adaptive algorithm has conditional mean at least $`1-r`$ in a landscape with peak fraction $`r`$, since it must take at least one step from every nonpeak. This passes to the ensemble mean by averaging, including when (i) holds almost surely by bounded convergence. Our means equal $`1-p\to1`$. In particular take $`\epsilon=1/2`$. Since $`e>1+1+1/2`$ by its power series, every one of these means is strictly below $`e-1-\epsilon`$. A fixed binary alphabet suffices. A second construction below treats all alphabet sizes.

## 1. Syndrome classes

Write $`X=\mathbf F_2^n`$, $`V=\mathbf F_2^k`$, and let $`e_j`$ flip coordinate $`j`$ under addition. List the $`m-1`$ nonzero vectors of $`V`$ in any order and cycle through the list to form $`n`$ columns $`c_1,\ldots,c_n`$. Each occurs since $`m-1\le n`$. Set
```math
Hx=\sum_j x_jc_j,\qquad C=\{x:Hx=0\}.
```
This uses the standard [Hamming parity-check matrix](https://errorcorrectionzoo.org/c/hamming) with repeated columns when needed. The following direct arguments cover repeats.

* Every syndrome occurs, since the unit vectors realize the nonzero ones. Translating by a preimage of a syndrome carries $`C`$ bijectively to that fiber. Each fiber therefore has fraction $`p`$.
* A flip changes the syndrome by a nonzero vector. Every vertex sees all syndromes other than its own among its neighbors. In particular $`C`$ is independent and dominating.
* Every bit is fair in every fiber. For coordinate $`i`$, choose $`a\ne0,c_i`$ in $`V`$. Both $`a`$ and $`a+c_i`$ occur as columns, at positions $`j,\ell`$ distinct from one another and from $`i`$. Adding $`e_i+e_j+e_\ell`$ preserves the syndrome and interchanges the two values of bit $`i`$. This argument works already for $`k\ge2`$.

## 2. A finite probability space

Let $`D=2^n`$. Fix any bijection $`r:X\to\{0,\ldots,D-1\}`$ and put
```math
d(u)=r(u)/(100D),\qquad B(u)=2\,\mathbf1_C(u)+d(u).
```
Draw $`Z`$ uniform on $`X`$, $`I`$ uniform on the $`n`$ coordinates, and $`b`$ a fair bit, independently. Define
```math
T(x)=x_I\mathbin{\mathrm{xor}} b,\qquad
F(x)=B(x+Z)+T(x).
```
Here a bit in a sum is the integer 0 or 1. The random coordinate and orientation randomize the single-bit term directly. This is a finite variant of the proposed translation and permutation construction. Carrying distinct offsets with the translation avoids sampling an extra random permutation.

For each fixed $`x`$, the argument $`x+Z`$ is uniform and independent of the fair bit $`T(x)`$. Thus the full fitness law is the same at every word. Distinct words have distinct offsets in $`[0,1/100)`$. The other summands are integers, so there are no ties. The translated code $`C+Z`$ scores at least 2 and every outsider scores less than $`1.01`$. Independence and domination show that the codewords are exactly the peaks. Every outsider's best neighbor is a peak. This proves the claimed walk law even conditional on the entire landscape.

## 3. Correlation

For a fixed edge $`x,y=x+e_j`$, put $`A=B(x+Z)`$ and $`A'=B(y+Z)`$. Both have mean $`\mu\le 2p+1/100\le 26/100`$, and the pair is independent of $`(T(x),T(y))`$. These fair bits are complementary when $`I=j`$ and identical otherwise. Since $`AA'\ge0`$,
```math
\operatorname{Cov}(F(x),F(y))
\ \ge\ -\mu^2+\frac{1-2/n}{4}
\ \ge\ - (26/100)^2 + 5/28 >0 .
```
All moments exist and the marginals have positive variance, already from the independent bit. The two means are constant over edges, so mixing over an independent uniform oriented edge preserves positivity.

For the stronger spatial claim, fix the seed and draw $`U`$ uniform on $`X`$ and $`J`$ independently uniform on the coordinates. Set $`W=U+e_J`$, also uniform. Each undirected edge has both orientations equally likely. Write $`P(x)=\mathbf1_C(x+Z)`$ and $`R=2P+T`$. Then $`P(U)P(W)=0`$. Conditional on $`J`$, the bit at either endpoint is the bit at the other endpoint or its complement. The balance in §1 gives
$`\mathbb E[P(U)T(W)]=\mathbb E[T(U)P(W)]=p/2`$.
Also $`\mathbb E[T(U)T(W)]=(1-1/n)/2`$. Consequently
```math
\mathbb E R(U)=2p+1/2,\quad
\mathbb E[R(U)R(W)]=2p+(1-1/n)/2,\quad
\operatorname{Cov}(R(U),R(W))=\frac{1-2/n}{4}-4p^2.
```
The raw covariance is at least $`5/28-1/16=13/112`$ for $`n\ge7`$. Adding the offsets cannot lower the product expectation, and increases the square of the mean by at most
$`2(3/4)/100+1/10000`$, strictly less than $`13/112`$. Hence spatial correlation is positive too. Spatial variance is positive by injectivity.

The formula for raw scores includes $`n=5`$, where it gives $`-1/10`$. No small-length extrapolation is needed. To define the family also at $`1\le n<7`$, take independent continuous uniforms, excluding the null event of ties. This has zero ensemble edge correlation. The stronger spatial conclusion is only asserted on the tail. In dimension one a fixed tie-free landscape necessarily has spatial correlation $`-1`$.

## 4. A version with continuous offsets

Start with $`R_0(x)=2\mathbf1_C(x)+x_1`$. Apply a uniform coordinate permutation and a uniform translation, independently, to the argument. A fixed edge becomes a uniform oriented edge, since the direction becomes uniform and the translated first endpoint is conditionally uniform. Every word likewise becomes uniform. Add independent uniforms on $`[0,1/100]`$ at the vertices, independent of the transformation. All marginals agree, ties have probability zero by finiteness, and the separation between code and complement persists. The calculation in §3 gives exactly $`(1-2/n)/4-4p^2`$ for every fixed edge's covariance, since different offsets have zero covariance and are independent of the raw field. The spatial bound in §3 uses only the offset range and holds here too. Thus the continuous version also works.

## 5. A separate strengthening with independent neighbors

This section uses condition (iii) for the random field. Within a single realization the expected edge covariance is minus the variance of the landscape average, hence negative, so this construction does not satisfy the within-landscape reading of (iii). It is independent of the finite positive-covariance proof.

**Lemma.** Suppose a finite graph has $`M\ge2`$ equally large color classes, no equal-colored neighbors, and every vertex has a neighbor of each other color. There is a tie-free field whose fitnesses on any fixed set of differently colored vertices are independent uniforms on $`[0,1]`$, with greedy mean exactly $`1-1/M`$ almost surely.

**Proof.** First give each color an independent uniform value. This already suffices if ties within a color are allowed. To remove all ties, generate these values as independent streams of fair binary digits. Stop at the first common depth $`K`$ at which the $`M`$ prefixes are pairwise distinct. This is finite almost surely, since the chance that some two prefixes still agree at depth $`t`$ is at most $`\binom M2 2^{-t}`$. Keep the length-$`K`$ prefix at each vertex of that color and append independent fair digits separately for every vertex.

For any choice of one representative per color the resulting values have the joint law of the original streams. Indeed, conditional on any possible stopping depth and stopped prefixes, the stopping event uses only the displayed digits. In the original streams the remaining digits are therefore fresh independent fair digits, exactly the replacement law for those representatives. Averaging gives the assertion, also for subsets of representatives. A fair stream gives a uniform real since each prescribed prefix of length $`t`$ has probability $`2^{-t}`$ and specifies a dyadic interval of that length in measure. Exclude the null events of ambiguous expansions, infinite stopping depth and within-color ties. The class with the largest prefix outranks all other classes. Its vertices are precisely the peaks, and every outsider moves there in one step. This proves the lemma.

The binary syndrome coloring of §1 applies directly with $`M=m`$. In particular **when $`n=2^k-1`$, every fixed closed radius-one ball has the full i.i.d. law**. The center and its $`n`$ neighbors have all $`m`$ colors exactly once. Thus even knowing the entire joint distribution in each single neighborhood does not control the greedy mean at these lengths. This says nothing about joint independence across overlapping balls.

The lemma gives the sharp asymptotic result for **every fixed alphabet size $`q\ge2`$**. Here are details that also handle composite $`q`$. Identify letters with $`\mathbb Z/q\mathbb Z`$. For $`n\ge q-1`$, let $`h=\lfloor\log_q(n+1)\rfloor`$, $`G=(\mathbb Z/q\mathbb Z)^h`$, and $`M=q^h`$. Use as columns all vectors of additive order $`q`$, repeating any of them until there are $`n`$ columns. There is at least one, and at most $`M-1\le n`$. Color a word by its linear combination of these columns. No nonzero change to a letter fixes the color.

Every nonzero $`v\in G`$ is a scalar multiple of an order-$`q`$ vector. To see this, work separately modulo each exact prime power $`s^a`$ dividing $`q`$. If the component of $`v`$ is zero use scalar zero and a unit vector. Otherwise take integer representatives and factor out the largest common power $`s^b`$, $`b<a`$, from the coordinates. The resulting vector has a unit coordinate modulo $`s^a`$, hence order $`s^a`$. Combine the scalars and vectors by the Chinese remainder theorem. The combined vector has order $`q`$ and the scalar is nonzero modulo $`q`$. Thus any desired nonzero color difference is attainable by changing one letter. Surjectivity and equal fibers follow as in §1 by translation. Apply the lemma. Since $`q^h>(n+1)/q`$, the peak fraction tends to zero. The result is edgewise independence, with no claim of joint independence of the whole field. For $`n<q-1`$ use independent continuous uniforms, as in §3.

The construction uses strong dependence across neighborhoods. A high-ranking color is guaranteed to be available from every other color. Even a product law at the endpoints of each edge does not constrain this collective property sufficiently.

## Appendix. Exact offset correction in the finite checks

The certificates use the untranslated code, the first bit with no complement and the integer rank $`r(x)=\sum_{i=1}^n 2^{i-1} x_i`$. For $`k\ge2`$ the exact increase in spatial covariance due to these particular offsets is
```math
(1-2/n)\left(\frac{1}{200D}+\frac{D^2-1}{12(100D)^2}\right).
```
Indeed the code indicator at either endpoint is uncorrelated with each individual bit at the other, as in §3. Bits in different coordinates across an edge have zero covariance by conditioning on its direction. The same coordinate across the edge has covariance $`(1-2/n)/4`$. Bilinearity now gives the increase as $`(1-2/n)`$ times $`2\operatorname{Cov}(U_1,d(U))+\operatorname{Var}(d(U))`$. Independence of the bits gives the first term $`1/(200D)`$ including the factor two, and the second is $`\sum_{i=1}^n4^{i-1}/[4(100D)^2]`$, as claimed.

## Appendix. Independent fitnesses with a rule that sees the whole landscape

Rosenberg's definition of an adaptive algorithm also allows a rule that looks at the whole landscape and need not move uphill at each step. For that reading the bound $`e-1`$ already fails for independent fitnesses. We include the short argument for the binary cube so that the reader can separate this point from the main result. We do not claim it as new.

Let the $`2^n`$ fitnesses be independent continuous uniforms. Walk straight to a nearest peak, and let $`D`$ be its distance from the start. Then $`\mathbb E D\to 1+1/e<e-1`$.

* $`\Pr(D=0)=1/(n+1)\to0`$.
* Let $`W`$ be the number of peaks among the $`n`$ neighbors of the start. Fix $`j`$ of these neighbors. Their neighborhoods share only $`O(j^2)`$ vertices. Dropping the shared vertices gives the upper bound $`(n-O(j^2))^{-j}`$ for the chance that all $`j`$ are peaks. Conditional on each of the $`j`$ beating its private neighbors, a given shared vertex beats one of them with chance $`O(1/n)`$, which gives the matching lower bound. So every factorial moment of $`W`$ tends to one, $`W`$ tends to a Poisson variable of mean one, and $`\Pr(D\ge2)\to1/e`$.
* Peak events at distance three or more are independent. At distance two their joint probability is at most $`1/(n-1)^2`$. The sphere of radius two therefore has about $`n/2`$ peaks on average with variance $`O(n)`$, and Chebyshev's inequality gives $`\Pr(D\ge3)=O(1/n)`$. The sphere of radius four has order $`n^3`$ expected peaks with variance $`O(n^4)`$, so $`\Pr(D\ge5)=O(1/n^2)`$.
* Since $`D\le n`$, these bounds give $`\mathbb E D=\Pr(D\ge1)+\Pr(D\ge2)+o(1)\to1+1/e`$.
