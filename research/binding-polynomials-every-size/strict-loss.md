# Part II. When mixed volume overcounts decoupled molecules

**Theorem.** Let $`n=5L`$ and $`m=5H`$ for any integers $`L,H\ge48`$. For a generic complex binding polynomial of bidegree $`(n,m)`$ with constant coefficient 1, fix an ordering of the single-site constants of each type. **Each** assignment of the two opposite edges gives at most $`M(n,m)-1`$ solutions, where $`M(n,m)`$ is the mixed volume of the full reduced supports. All these solutions are simple. Counting up to site relabeling gives

```math
 N(n,m)\le n!m!\bigl(M(n,m)-1\bigr)<n!m!\,M(n,m).
```

The same bound holds with multiplicities. It gives no exact count. By [Part I, Section 7](proof.md#7-the-original-and-reduced-mixed-volumes) the rightmost number is also the mixed volume before reduction with the axes ordered.

We first work through the square case $`L=H\ge50`$, writing $`N=5L`$ for the side length. Section 6 gives the changes for independent $`L,H\ge48`$, including the case when either parameter is 48. A bare $`M`$ below denotes a matrix of weights, distinct from the mixed volume $`M(n,m)`$.

We use the model, pairing and elementary margin chart of [proof.md, Section 1](proof.md). The two main ingredients of the proof here are cancellation of a rectangle of equations on one face and independent monomial ratios for the remaining equations. The latter ensure intersection even after prescribing all the dependent coefficients, by projectivity.

## 1. A sufficient test for strict loss

There are $`(N-1)^2`$ interior equations. Fix generic ordered edge parameters. For each interior size $`(a,b)`$ take a projective coordinate for every rectangle $`I\times J`$ of the given size, with coordinate value $`w_{I,J}`$, and also one for the constant 1. The equation is the hyperplane with coefficients $`g_I h_J`$ and $`-y_{ab}`$. Proportional monomials may be kept separately. The Newton polytope in the margin chart is full dimensional with 0 in its interior, by the positive maximum argument in proof.md. Grouping identical exponents does not remove support generically, as positive real parameters demonstrate.

Take a nonzero integral zero-margin weight $`W`$. In each projective factor keep just the maximizing rectangles. Write $`\Phi`$ for the resulting map on the margin fiber to the product of these smaller projective spaces. We use the following test.

* Suppose on a translate $`T`$ of a subtorus in that fiber some of the maximizing sums vanish identically.
* For every remaining equation take the rational space spanned by exponent **differences within that factor**, restricted to $`T`$. Suppose one can choose one vector in each of these spaces with all chosen vectors independent.

For fixed ordered edges satisfying these hypotheses, every interior target with finite simple fiber has strictly fewer torus roots than the full reduced mixed volume. If the hypotheses hold on a nonempty Zariski open set of ordered edges, the generic polynomial satisfies the strict bound after summing over assignments. The translate may depend on the edges.

To see this, let $`X`$ be the projective closure of $`\Phi(T)`$. The first hyperplanes contain $`X`$. For the remaining factors allow arbitrary linear forms (including zero). At the identity of the translating torus, a hyperplane through the image can induce any differential in the complex span of the indicated exponent differences. Indeed a difference of two coordinates, each divided by its value there, has exactly that logarithmic differential. Choose hyperplanes with independent differentials. By the implicit function theorem all nearby choices have a simultaneous solution on $`T`$. The incidence of points of $`X`$ with these hyperplanes projects to a closed algebraic set in the space of coefficients because $`X`$ is projective. Containing a Euclidean open set, this projection is the whole coefficient space. In particular the prescribed hyperplanes have a common point in $`X`$. This does not require a common point in the open orbit.

Here are details giving strictness directly. Approach that point by a sequence in $`\Phi(T)`$, possible since the image is constructible and dense in the irreducible complex variety $`X`$ and hence contains a Zariski open dense subset, also Euclidean dense. For each corresponding $`w`$, multiply the entries by $`R^{W_{ij}}`$ for a sufficiently large positive $`R`$. This preserves margins. On taking $`R\to\infty`$ for fixed $`w`$, the full projective vectors tend to the maximizing vectors with all other coordinates zero. By choosing $`R`$ separately at each step, the full vectors converge to the common point with zeros inserted. The sequence escapes every compact subset of the margin torus, since the constant coordinates tend projectively to zero.

Perturb the full equation coefficients by amounts tending to zero to make these escaping points exact roots, one point per perturbed system. In each factor normalize by a coordinate nonzero at the limit and correct its coefficient by the negative normalized residual. One can further perturb arbitrarily little keeping that root to make it simple. With the value fixed at zero, differentials span the full cotangent space in each factor by full dimensionality, so the good coefficient choices are dense in these affine spaces. This perturbation is allowed for applying the upper bound, which holds for arbitrary coefficients in the supports.

For completeness, generic solutions of the original ordered problem are finite and simple at every size. With axes fixed, the map from the $`N^2`$ interactions to all coefficients with $`a,b\ge1`$ has invertible differential at the all-ones interaction array for generic axes. Its columns there are coefficient vectors of
```math
 g_i X\prod_{s\ne i}(1+g_sX)\ \cdot\ h_j Y\prod_{t\ne j}(1+h_tY).
```
The factors in each variable are a basis of the polynomials of degree at most $`N`$ with zero constant by evaluation at the distinct roots of the corresponding axis polynomial. Thus the full map including the ordered axes is dominant of equal dimensions with proper critical locus, whose image has smaller dimension. Over a generic target all roots are simple, hence isolated and finite. The margin and edge coordinate changes of proof.md transfer this to the reduced equations. Equivalently, the map to ordered margins and interiors is dominant since its composition with the finite edge map is dominant. One can intersect the good opens over all assignments as there.

Each of the original simple roots persists in a disjoint relatively compact neighborhood under small coefficient perturbations. The escaping extra simple root is outside all of them for sufficiently late terms. Bernstein's upper bound on isolated roots of the perturbed system proves strict loss. This proves the test.

We choose vectors greedily. A space of dimension at least $`r`$ permits a new independent choice after fewer than $`r`$ earlier choices. We can also start a fresh batch by restricting to directions annihilated by earlier batches. Independence on these directions suffices for the new vectors to be independent modulo the earlier ones.

In fact one may choose actual differences. Expand a nonzero maximal minor of the chosen rows multilinearly in their expressions as combinations of within-factor differences. Some summand has nonzero determinant and uses one such difference from each equation.

## 2. The weight and its maximizing rectangles

Partition rows and columns into five corresponding groups of $`L`$ labels each, numbered $`0,1,2,3,4`$. Let $`M`$ be zero off the five diagonal blocks. In diagonal block $`u`$ set $`M=\mathbf 1+V_u`$, where $`\mathbf 1`$ is all ones. The matrix $`V_u`$ is supported on disjoint cycles, with $`+1`$ at $`(i,i)`$ and $`-1`$ at $`(i,\sigma(i))`$ for each label in a cycle, where $`\sigma`$ is the successor. In group 0 take five disjoint transpositions. In each ordinary group $`1,2,3,4`$ take four disjoint 3-cycles. Call unused labels neutral. Each row and column of $`M`$ sums to $`L`$, and its entries are nonnegative. Set $`W=5M-\mathbf 1`$ on the whole array. This is a nonzero integral zero-margin weight. For fixed sizes maximizing $`W`$ amounts to maximizing $`M`$.

For a partial block with $`x`$ rows and $`y`$ columns, put $`\bar x=\min(x,L-x)`$, $`\bar y=\min(y,L-y)`$. Its maximum $`V_u`$-sum is
```math
 f_c(x,y)=\min(\bar x,\bar y,c),\qquad c=5\text{ in group 0},\quad c=4\text{ elsewhere}.
```
Indeed each selected row or column adds at most one, complementation on one side negates the sum, and a single cycle contributes at most one in absolute value (in a triple the nontrivial row choices are one row or the complement of one). To achieve the bound first reduce to sizes at most $`L/2`$, changing the desired sign if necessary. Select one row and one column of the required sign in each of that many distinct cycles, then fill each side independently with neutral labels. There are at least $`L-12\ge L/2`$ such labels.

Write a size pair as $`a=kL+x, b=lL+y`$, $`0\le x,y<L`$. For $`k=l`$ and $`x,y>0`$ the maximum $`M`$-sum is
```math
 kL^2+xy+f_5(x,y).\qquad\text{(4)}
```
It is attained by $`k`$ full matching groups and one common partial group 0, or by an ordinary partial group whenever $`f_4=f_5`$. If $`\bar x,\bar y\ge5`$, **every** maximizing rectangle consists of $`k`$ full matching groups and the partial group 0 with all five cycles contributing $`+1`$.

We prove these assertions to rule out any hidden extra terms. If the numbers chosen in each group are $`u_i,v_i`$, relax the sum to $`\sum_i F(u_i,v_i)`$ with $`F(u,v)=uv+f_5(u,v)`$. Sort the two lists in the same decreasing order. This cannot decrease the relaxed sum. The unit mixed difference of $`uv`$ is one, and that of $`f_5`$ is at least $`-1`$, since a unit increase of $`u`$ changes the minimum by either zero or a fixed sign of magnitude one, depending on $`v`$. Summation over rectangles of unit differences proves the interchange inequality.

Whenever two positions have both counts strictly between 0 and $`L`$, simultaneously transfer one row and one column from the later to the earlier. Choose the first and last such positions. The gain in the product part is the row gap plus the column gap plus two. Each minimum changes by at most one. Resort if needed. Repeat until there is at most one jointly partial position. Then compress the row list alone, transferring from its last positive to its first unfilled entry as long as these are distinct. At most one affected position is jointly partial. Every affected position that is not jointly partial has column count 0 or $`L`$ (both row counts are partial before the transfer), with minimum identically zero. If one column count is partial and a minimum can decrease, the product gain is at least one because the column counts differ. With both column counts extreme no minimum can decrease. This operation keeps the row list sorted and cannot create additional jointly partial positions. Finally compress the column list by the same argument. Termination follows from increasing sums of squares of counts under each transfer. The fully compressed lists give (4).

For strictness in the stated interior range, consider the last transfer if any. If it changes only one list, the other is already compressed. The two changed entries have different final values because their gap increased by two. The two compressed lists have the same pattern of full, partial and empty positions, so the corresponding entries in the fixed list also differ, by at least five. Thus the product gain is positive. The minimum sum cannot decrease since only one position in the fixed list can contribute and the final value is five. If the last transfer is joint, the two resulting positions include at least one extreme in each count list, with both resulting gaps at least five. Indeed in each compressed list the two positions have different values since the transfer increased their gap by two, and the possible distinct values are separated by at least five. Thus the gain was strict. Consequently both original count lists must already be compressed up to permutation. Only their two partial positions can contribute a minimum, with total at most five, and maximizing the product sum requires matching the sorted lists level by level, by the strict interchange inequality for unequal entries of the product. A partial ordinary block gives at most four. This proves the assertion.

The other sizes are conveniently described by $`a`$ selected rows and $`b'`$ **omitted** columns. If
```math
 \alpha=\lceil a/L\rceil,\quad \beta=\lceil b'/L\rceil,\qquad \alpha+\beta\le5,\qquad\text{(5)}
```
the maximum for $`(a,N-b')`$ is $`La`$, attained whenever the excluded rectangle of size $`a\times b'`$ lies in zeros of $`M`$. In particular disjoint groups work. In the margin fiber the monomial is a fixed row product divided by the excluded rectangle monomial. Its complementary equation at $`(N-a,b')`$ has the same maximizing indices after double complementation and the same exponent differences. Count two equations per (5) when $`a+b'<N`$, one per ordered pair when $`a+b'=N`$ (then both are multiples of $`L`$). Including the complementary equations, these are precisely all sizes outside the open diagonal squares $`k=l,\ x,y>0`$, since (5) says $`\lceil a/L\rceil\le\lfloor(N-b')/L\rfloor`$. The reversed inequalities are covered by complementation. Additionally the diagonal sizes $`x=1,y=L-1`$ and their complements $`x=L-1,y=1`$ attain saturation via a single internal zero, as used below.

## 3. A translating torus and cancellation

In group 0 label the first two transpositions $`(1,2),(3,4)`$ and put $`K=\{1,2,3,4\}`$. Choose a neutral reference label in every group, on both sides. For every off-diagonal block use all its entries as parameters subject to the following product requirements.

1. The product in outgoing blocks of a group (its rows, other groups’ columns) divided by that in incoming blocks (its columns, other groups’ rows) is fixed to the product of its row margins divided by that of its column margins. These are precisely the compatibility conditions for filling in the diagonal blocks.
2. In each outgoing block of group 0, rows 1 and 2 have equal products, and rows 3 and 4 have equal products. In each incoming block of group 0 impose the corresponding equalities for columns.

A starting point exists by using only reference-to-reference entries to achieve the group balances, for instance along a star, and ones elsewhere. In the ordinary diagonal blocks vary freely all entries off the reference row and column. In block 0 set the entries off the reference row and column to one except on $`K\times K`$.

Choose a fixed $`4\times4`$ matrix $`B`$ on $`K`$ with row products $`r_i`$ and column products proportional to $`c_j`$ for $`i,j\in K`$. Choose the proportionality constant to match total products (a fourth root exists), then fill by the margin chart. Use $`B`$ on $`K\times K`$, multiplying entries $`(1,3),(2,4)`$ by $`z`$ and entries $`(1,4),(2,3)`$ by $`z^{-1}`$, for a nonzero $`z`$ to be chosen. Complete every diagonal block by the unique reference entries giving the required global margins. This amounts to multiplying and dividing known entries and margins. The four changes have unit products in every row and column so do not affect these completions. In group 0 the two reference-column entries in each protected pair of rows agree, as do the two reference-row entries in each protected pair of columns. Indeed the needed ratios are already absorbed by $`B`$, and requirement 2 makes the external ratios one. Here and below rows and columns 1, 2 form one protected pair, and 3, 4 the other.

Consider any of the $`5(L-9)^2`$ sizes with $`k=l`$ and $`5\le x,y\le L-5`$. By Section 2 every maximizing rectangle selects one row and the same column in each of the five transpositions, plus neutral labels and the same full groups on both sides. Fix all choices except the two transpositions in $`K`$. The factors involving neutral labels are invariant under the four remaining choices, by the equalities just proved and the entries set to one. The same holds for interactions with the three other transpositions. Requirement 2 handles every selected full group. Thus the four choices indeed contribute a common factor times
```math
 \sum_{i\in\{1,2\},\ j\in\{3,4\}}
 g_i h_i g_j h_j B_{ii} B_{ij} B_{ji} B_{jj} z^{s_{ij}},
 \qquad
 s_{13}=s_{24}=1,\quad s_{14}=s_{23}=-1.
```
The coefficients of both $`z`$ and $`z^{-1}`$ are generically nonzero, since for fixed margins the two summands in each have different monomials in the independent axes. Fix a nonzero root. This cancels every designated equation identically. The existence condition here is generic also as margins vary, e.g. take the fourth root for the proportionality constant on a finite cover and discard the union of the exceptional images for all choices of root.

Keep $`B,z`$ fixed. Take the translate through the starting point of the identity component of the parameter variations. All relations on varying entries are monomial, and projection to the free entries inverts the filling. We use logarithmic tangent coordinates over $`\mathbb Q`$ to test character independence. In particular the ordinary internal entries not in the reference row or column are independent coordinates. We call the ordinary negative cycle positions internal zeros because $`M_{ij}=0`$ there. At these positions $`W_{ij}=-1`$ and $`w_{ij}\ne0`$.

## 4. Sufficient independent directions at saturation

We give details of the linear spaces used in the test. In logarithmic variables the off-diagonal parameters are arrays $`Z_{uv}`$, $`u\ne v`$, with group indices from 0 to 4. Denote the total of each block by $`s_{uv}`$. These totals have equal outgoing and incoming sums at each group. Over $`\mathbb Q`$ every block splits into

* its constant part with specified total,
* its row sums modulo the constant list, represented by a zero-sum list and spread uniformly over columns,
* the analogous column part,
* a matrix with all row and column sums zero.

These pieces vary independently, with requirement 2 imposing only the two indicated row equalities in each outgoing block of group 0 and the two column equalities in each incoming block. Write $`U`$ for the space of last pieces, $`V_r,V_c`$ for the row and column pieces. Their dimensions are
```math
 \dim U=20(L-1)^2,\qquad \dim V_r=\dim V_c=20(L-1)-8.
```
For disjoint groups the excluded-rectangle monomial involves just off-diagonal parameters. All uses of differences below allow taking linear combinations of them. In particular four-term alternating differences of rectangles belong to their span.

**Whole groups.** For the four equations $`a=\alpha L,b'=(5-\alpha)L`$ take a set $`S`$ of $`\alpha`$ groups and its complement. The forms up to sign are the cut sums $`\sum_{u\in S,v\notin S}s_{uv}`$. Even on the balanced family $`s_{uv}=t_u+t_v`$, $`\sum t_u=0`$, their differences span dimension four for each $`\alpha`$. The cut is $`(5-2\alpha)\sum_{u\in S}t_u`$, and swaps give all differences. Choose four independent vectors. Reserve all other whole-group equations for the internal zeros. There are $`2(1+2+3)=12`$ of these, counting both orientations for $`\alpha+\beta<5`$.

**One partial group.** Take $`a`$ not divisible by $`L`$ and $`b'=\beta L`$. There are $`2\sum_{\beta=1}^4(5-\beta)(L-1)=20(L-1)`$ equations. Reserve eight with $`\alpha=\beta=1`$ for the internal zeros, for example both orientations for $`a=1,2,3,4`$. In the others choose the omitted columns as $`\beta`$ whole groups $`S`$ and the rows in $`\alpha`$ disjoint groups with one partially selected group $`u`$. Swapping two rows in that group gives a difference of row sums over the blocks $`(u,v)`$ for $`v\in S`$. Each $`u`$ and every $`\beta`$-subset of the other groups is possible. These differences annihilate $`U,V_c`$. For $`\beta<4`$, the indicator lists of all $`\beta`$-subsets span $`\mathbb Q^4`$ by swaps and their nonzero total. Thus each such equation supplies the entire dual of $`V_r`$ by restriction. For $`\beta=4`$ the restriction has dimension $`5(L-1)-2`$, since it sees the aggregate of the four outgoing row lists at each group. This suffices for the $`2(L-1)`$ equations of this type. Choose these first and complete to a basis on $`V_r`$ with the others. Interchanging rows and columns supplies the identical argument for $`V_c`$, reserving eight more equations.

**Two partial groups.** If neither $`a`$ nor $`b'`$ is divisible by $`L`$, (5) gives $`20(L-1)^2`$ equations. For any two distinct groups $`u,v`$ we may make these the partially selected groups of rows and omitted columns respectively, using disjoint group lists. Alternating two choices of row swap in $`u`$ and column swap in $`v`$ gives on block $`(u,v)`$ the tensor of two arbitrary label differences, zero elsewhere. These span the dual on $`U`$, so take a basis. All vectors chosen so far use disjoint group rectangles, hence vanish on the independent internal parameters.

**Internal zeros.** In addition to the $`12+8+8`$ reserved equations include the ten sizes consisting of those at $`x=1,y=L-1`$ and their complements (five of each). Each of these 38 equations admits a saturated excluded rectangle involving just **one chosen** internal zero, arbitrarily among the $`4\cdot12=48`$ ordinary ones. For the reserved equations use its row and column in their shared group. The other $`a-1`$ rows and $`b'-1`$ omitted columns fit in disjoint groups among the other four since $`\alpha+\beta\le4`$. For the additional five sizes $`a=kL+1`$, $`b'=(4-k)L+1`$, use $`k`$ and $`4-k`$ whole groups in addition to the chosen zero. Complementation gives the other five. Restricting to variation of the 48 internal zeros leaves just one coordinate up to sign, because the other excluded entries are off-diagonal. Differences thus span dimension 47 for every one of the 38 equations. This completes independent choice for all sizes treated so far. These vectors use no independent ordinary internal entries except the zeros.

## 5. Directions inside ordinary blocks

The outstanding sizes have $`k=l, x,y>0`$ and $`\min(\bar x,\bar y)\le4`$, excluding the two saturated corner types per square. By (4) take any ordinary block as the partial group, filling $`k`$ of the others on both sides. We will use only internal directions of ordinary blocks with their zeros fixed. For such a block write $`A`$ for its 12 cycle labels, $`B'`$ for its $`L-12`$ neutral labels, and $`o\in B'`$ for the reference. In logarithmic coordinates the independent entries are those not meeting $`o`$, excluding the 12 negative positions. On them the form for a partial rectangle with indicator columns $`u,v`$ has coefficients
```math
 (u_i-u_o)(v_j-v_o)\quad(i,j\ne o),
```
by completion with zero row and column sums. Full groups give zero on these directions. Complementing a local subset changes the sign of its factor. Thus we can work with the smaller row and column sizes $`d=\bar x, e=\bar y`$, choosing the sign of the desired $`V`$-sum according to whether zero, one or two local subsets were complemented. When a size is exactly $`L/2`$, either representation with the corresponding sign is valid.

**Equal smaller sizes.** Here $`d=e\le4`$. For the positive sign select $`d`$ distinct triples and in each choose one label and its matching column. For the negative sign use its successor column. These attain the required signed extremum. All their forms on the indicated directions use only $`A\times A`$. For $`d=1`$ only the positive sign remains, with ten equations. Their differences within blocks span at least $`4(12-1)=44`$ dimensions from the positive diagonal entries. For each equation with $`2\le d\le4`$, fix any two triples among the four and include them among the $`d`$. Vary the chosen label in each of these two triples, keeping all other choices fixed. The four-term alternating difference on the rectangle forms is supported on just the two cross blocks between these triples. On the block in one direction it is the tensor of a label difference on the first triple and a column difference on the second. These span dimension four by projection, for either sign, since the successor permutes labels and none of these positions is an internal zero. Different unordered pairs of triples have disjoint cross blocks. Thus each such equation has a space of dimension at least $`4\cdot\binom42\cdot4=96`$ over the four ordinary groups. There are $`3\cdot4\cdot5=60`$ of them. After the ten choices one can make all 60 more greedily. Their restrictions still use only active rows and active columns.

**Unequal smaller sizes.** First suppose $`d<e`$, so $`1\le d\le4`$. Pick a row in each of $`d`$ distinct triples. Include its matching or successor column according to the required sign, then fill the other $`e-d`$ positions with neutral columns. The sum is extremal. One may swap any two neutral labels since $`1\le e-d<L-12`$. Restrict to the independent coordinates on $`A\times(B'\setminus\{o\})`$. The differences from these swaps span the tensors of the chosen row indicator with the full neutral column space of dimension $`L-13`$. Indeed the differences of neutral unit lists span the zero-sum subspace, and subtracting their reference value and deleting that coordinate maps this isomorphically onto the stated space. The chosen row indicators span all 12 dimensions if $`d<4`$, by swaps within triples and the spanning property of the size-$`d`$ subsets of four triples on the triple totals. If $`d=4`$ they span nine dimensions, eight within-triple differences and one common total. These directions are independent across the four groups. The restrictions for each equation therefore span dimension at least $`48(L-13)`$ for $`d<4`$, or $`36(L-13)`$ for $`d=4`$.

For $`d=4`$ there are $`10(L-9)`$ equations. For all four $`d`$ together there are
```math
 10\sum_{d=1}^4 (L-1-2d)=40L-240
```
equations. The first number is at most $`36(L-13)`$ and the second at most $`48(L-13)`$ for $`L\ge50`$. Choose first for $`d=4`$, then for the rest. For the rank calculation, a swap involving the reference column can also give components on active-by-active coordinates. These cause no problem since the preceding choices vanish on the mixed coordinates. The differences used in this paragraph vanish on the neutral-row by active-column coordinates, since the row choices on the smaller side are entirely active. Thus the transposed argument for $`e<d`$ supplies independent further choices on those coordinates, using the predecessor in a triple to find the negative row for a specified column. Earlier equal-size choices vanish on both sets of mixed coordinates.

This completes the independence proof. As a check, the counts in Sections 4 and 5, together with the canceled equations, sum to
```math
 4+2(20(L-1)-8)+20(L-1)^2+38+70+2(40L-240)+5(L-9)^2=(5L-1)^2.
```
The test in Section 1 now proves strict loss for generic ordered data. Intersecting the finitely many good opens over the orderings and descending as in [proof.md, Section 5](proof.md) gives strict loss for the generic polynomial up to relabeling. This proves the square case.

## 6. Rectangular extension

The proof also gives strict loss for **$`(5L,5H)`$ for every $`L,H\ge48`$**, with the assignment factor $`(5L)!(5H)!`$. Here are the changes in detail.

* Use row groups of $`L`$ and column groups of $`H`$. The cycles occupy only the first 12 or fewer labels on either side. $`M`$ has row sums $`H`$ and column sums $`L`$, so $`5M-\mathbf 1`$ still has zero margins. In Section 2 use $`a=kL+x`$, $`b=lH+y`$, $`\bar x=\min(x,L-x)`$, $`\bar y=\min(y,H-y)`$. Both sides have at least half their labels neutral. The relaxed function is $`uv+\min(u,L-u,v,H-v,5)`$. Its unit mixed differences are nonnegative by exactly the same one-step bound. Joint compression still gains at least two in products and loses at most two in minima, and single compression compares a partial count to an extreme count of the same list. The last-transfer gaps in the interior range are still at least five. Thus (4) holds with $`kLH`$ in place of $`kL^2`$, with the same rigidity. There are $`5(L-9)(H-9)`$ canceled equations. The reference row and column completion and four-label choice in Section 3 work unchanged.
* In (5) use $`\beta=\lceil b'/H\rceil`$ and compare $`a/L+b'/H`$ to 5 to determine whether to include the complementary equation separately. For $`(a,5H-b')`$ satisfying (5) the maximum of $`M`$ is $`Ha`$. For the double complement $`(5L-a,b')`$ it is $`Lb'`$. The maximizing rectangles correspond by complementation, with the same exponent differences. The count of two-partial equations and the dimension of $`U`$ both become $`20(L-1)(H-1)`$. The row and column counts after reservations are $`20(L-1)-8`$ and $`20(H-1)-8`$, respectively, precisely the dimensions of the row and column pieces. The four cut choices use whole groups as before. The 38 choices on the internal zeros use $`b'=(4-k)H+1`$ for the five additional sizes, together with complements and the same reservations. The disjoint-group capacity checks use only the ceilings.
* The 70 equal-size choices are unchanged. For $`d<e`$, where $`d=\bar x,e=\bar y`$, the 12 active rows are tested against $`H-13`$ free neutral columns. Counts for $`d=4`$ and for the whole batch are $`10(H-9)`$ and $`40H-240`$, respectively. These are at most $`36(H-13)`$ and $`48(H-13)`$ for $`H\ge48`$. The transposed batch uses $`L`$ and satisfies the same inequalities. Summing the batch counts and the canceled count gives $`(5L-1)(5H-1)`$.

For clarity, the full count of interior sizes in the rectangular case is

```math
\begin{aligned}
 &4+[20(L-1)-8]+[20(H-1)-8]+20(L-1)(H-1)\\
 &\quad+38+70+(40H-240)+(40L-240)+5(L-9)(H-9)\\
 &=(5L-1)(5H-1).
\end{aligned}
```

For either side parameter $`s=L,H`$ the last two capacity checks leave $`26s-378`$ and $`8(s-48)`$ dimensions to spare, respectively. The second is tight at 48.

The strictness test in Section 1 uses the rectangular tensor basis of size $`5L\cdot5H`$ in place of the square one. The same descent over all assignments now proves the theorem. The numerical cutoff is sufficient, with no claim of minimality.

## 7. Supplemental checks

Run `python3 -B checks/verify_boundary.py` for the square example $`L=50`$. It checks a partition of all 62,001 sizes and dimension budgets, some generating ranks by modular elimination, and the maximizing sizes by integer dynamic programming. It enumerates both subsets of each small cycle, adds neutral selections, then maximizes over all decompositions of the two sizes among the five blocks. The count of 8,405 canceled sizes, the uniqueness of the special partial sizes there, and the local maximizing counts are checked. This finite check does not formalize the incidence argument, the algebraic cancellation or the general proof. No computational assertion is needed for the theorem.

The [referee checks](audit/AUDIT-strict-loss.md) also test two unequal pairs and the limiting square. They select one actual difference for each uncanceled equation and check the resulting ranks. A separate finite-field test evaluates the canceled sums at two points and at a control point.
