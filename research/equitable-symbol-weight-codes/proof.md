# Completing the mixed packing family and extending the block-five list

Write CKLW for Chee, Kiah, Ling and Wang, [arXiv:1304.0278v3](https://arxiv.org/pdf/1304.0278) and [J. Combinatorial Designs, DOI 10.1002/jcd.21398](https://doi.org/10.1002/jcd.21398). The theorem numbers are the same in the two versions. All labels in the constructions start at 0.

## What must be certified

By §2.2 an equitable word of length $`n`$ on $`q`$ symbols uses each symbol either $`\lfloor n/q\rfloor`$ or $`\lceil n/q\rceil`$ times. The distance counts unequal positions. Write $`A_q^{ESW}(n,d)`$ for the maximum code size at distance $`d`$. Our upper bounds allow distance at least $`d`$, and all the new witnesses have minimum exactly $`d`$.

Encode an array by integers $`W_{xc}`$, the row of point $`x`$ in column $`c`$. Thus the cell at $`(r,c)`$ is $`\{x:W_{xc}=r\}`$. Each column is a resolution class if the cells have the required sizes, since each point already has one row. The frequency condition is exactly Definition 3.2(ii). A pair of points lies in as many common cells as there are agreements between its words. This proves the direction of the correspondence in §3.1 that we need, including distinctness of words when the agreement bound is less than the length. For the arrays we call simple we also require that all cells are distinct as sets. This is the literal reading of §2.1. The source does not enforce it, since its Theorem 3.5(ii) and (iii) include designs with one row and repeated blocks.

* In §3.3 we need $`2q+1`$ points, $`2q-3`$ columns, one triple and $`q-1`$ pairs per column, row frequencies one or two and at most one agreement. These imply simplicity.
* In §3.2 take $`k=5,\lambda=4`$. We need $`5m`$ points, $`m`$ rows and $`5m-1`$ columns of fives, with four or five occurrences of each point per row and exactly four agreements for each pair. Each word then uses exactly one symbol four times. These parameters also give the required maximum resolution size, since one point meets four partners per class and can meet each other point at most four times.

## The two upper bounds

Both bounds are due to CKLW (Theorem 3.6 for the first and Theorem 3.4 for the second). We prove them again in the form used by the formal checks.

In a coordinate of $`M`$ words with symbol populations $`u_i`$, the number of unordered agreeing pairs is $`\sum_i\binom{u_i}2`$. Moving one from a larger population to a smaller one when their difference is at least two decreases this integer by the difference minus one. Thus the minimum occurs with balanced populations. This argument requires no condition on symbol weights in individual words.

If $`2q+2`$ words agreed at most once per pair, the minimum per coordinate would be $`q+4`$ from two threes and $`q-2`$ twos. The excess over the pair budget is
```math
(2q-3)(q+4)-\binom{2q+2}2=2q-13>0\qquad(q\ge7).
```
For $`5m+1`$ words with at most four agreements, one six and $`m-1`$ fives give the corresponding excess
```math
(5m-1)(10m+5)-4\binom{5m+1}2=5m-5>0.
```
Any larger code would contain a subset of the forbidden size. These are direct proofs of the needed cases of the generalized Plotkin bound. The first argument does not require equality in the pair bound at size $`2q+1`$.

## The two mixed witnesses

For $`q=12,13`$, use the seven permutations in the respective power files in `seeds/`. On a set of size $`s`$, let $`P_s`$ cycle each consecutive full group of three and fix the leftover elements. In permutation number $`j=0,\ldots,6`$, take consecutive pairs except for a final triple. Put group number $`i`$ in row $`(i+3j+q-12)\bmod q`$. Include that column and its images under the first and second powers of $`(P_{2q+1},P_q)`$ on points and rows.

For 13 add columns $`b=0,1`$. Point $`3a+t`$, $`0\le t<3`$, uses row 12 if $`u=(a-b)\bmod9=0`$, and otherwise row $`3\lfloor(u-1)/2\rfloor+t`$. These are the only extra columns.

The independent matrix check yields the following exhaustive counts.

| Alphabet | Points | Columns | Cells | Pairs with one agreement | Disjoint word pairs (zero agreements) |
|---:|---:|---:|---:|---:|---:|
|12|25|21|252|294|6|
|13|27|23|299|345|6|

Every row frequency is one or two. Hence the two missing packings exist, and the first bound proves optimality. Together with the published lemma, this gives the conclusion of Lemma 7.6 for every integer $`m\ge4`$. For $`q\ge7`$ apply the row correspondence and the upper bound. For $`3\le q\le6`$ use CKLW Proposition 3.1. This proves Theorem 2.3(vii) with the two exceptions removed. These deductions use the published results on their stated domains as prior theorems. They do not require an inference from the absence of other exceptions in a search.

## A cyclotomic construction

Let $`p>5`$ be prime. Use five nonzero elements $`B=(h_0,\ldots,h_4)`$, a set $`K`$ of nonzero field elements and $`c\ne0`$. Require the following multiset equalities, with $`F^*=\mathbb F_p\setminus\{0\}`$.
```math
BK=F^*,\qquad (B-c)K=F^*,\qquad
\langle k(x-y): k\in K,\ x,y\in B,\ x\ne y\rangle=4F^* .
```
Also require that the five-sets $`kB`$ for distinct $`k\in K`$ are inequivalent by translation. The two inputs below use the nonzero fifth powers for $`K`$.

| $`p`$ | $`B`$ | $`c`$ |
|---:|---|---:|
|31|1,2,4,8,16|11|
|61|1,33,5,16,8|52|

Points are $`(j,x)`$ in five layers over the field. For each column $`a`$ put all $`(j,a)`$ in row $`a`$. Put the pure block with second coordinates $`a+h_jkB`$ in layer $`j`$ in row $`a+h_jkc`$ for each $`k\in K`$. Each layer is partitioned by the first equality and all noncentral rows are used once by that same equality. For a fixed point the point coordinate minus the row runs once over the field as $`a`$ varies, by the second equality and the central entry. For a same-layer ordered pair, divide its nonzero difference by $`h_j`$. Each of the four representations in the third equality determines one translate containing the pair, with no multiplicity ambiguity because a point appears just once per column. Distinct layers agree exactly once if their field coordinates coincide and otherwise never in this part.

Now append columns indexed by $`(b,s)\in\{0,1,2,3\}\times\mathbb F_p`$ except $`(0,0)`$. The row of $`(j,x)`$ is
```math
x+(j+1)s+b(j+1)^2.
```
These are transversals. Each fixed $`b`$ before the deletion gives each point each row once, no same-layer agreements and exactly one agreement for a pair from different layers. The deleted column accounts exactly for the cross-layer agreements already present. The resulting frequencies are four at $`x`$ and five elsewhere.

Pure blocks are distinct by the translation test and because a proper nonempty subset of a prime field cannot have a nonzero translation period. The central blocks are the missing affine column. For two transversal blocks to be equal the two quadratic row formulas solved for $`x`$ must agree at the five layer labels. Their difference has degree at most two, so the row, $`b`$ and $`s`$ agree. This proves simplicity and the construction.

A simpler construction at 31, whose matrix is `cert/C31.txt`, is recovered in the first part by using the subgroup of fifth roots for $`B`$. Multiplication by $`h_j`$ fixes $`B`$ setwise, so the row is $`a+11h_j r(x-a)`$ with $`r`$ the unique $`K`$-factor, extended by zero. Its appended columns instead use the linear term four times at nonzero slopes and three times at slope zero. The same counting proves its code parameters, but it repeats blocks. That matrix has 1,891 different cells as sets, whereas the construction above has 4,774. We use the latter for the design with distinct blocks.

## Two cyclic constructions with a one-column correction

Take $`m=21`$ or 26 and use five layers of $`X=\mathbb Z_m`$, with point index $`jm+x`$ for $`(x,j)`$. In the seed named plane followed by m each line represents one layer, in order from zero. Write $`p=(m-1)/5`$. Read the line as a number $`d_j`$, then p masks, then p row offsets. Mask N denotes the subset of X with bit x of N set, using least significant bit zero.

For each $`a\in X`$ make a column. Its central row a has the five points with coordinate a. For each mask with associated offset r put its translate by a, in its own layer, in row $`a+r`$. For the other columns use vectors $`v\in X^5`$, putting $`(x,j)`$ in row $`x-v_j`$. Here is the full prescription.

* At 21 use two copies, $`b=0,1`$, of six columns indexed by k starting at zero, and seven slopes $`s\in\mathbb Z_7`$ per column. Let H have rows 000000, 001122, 010221, 012012, 022101, 021210. Put
```math
v_j=7H_{j+1,k}+15((j+1)s+b d_j)\pmod {21}.
```
Omit $`(b,k,s)=(0,0,0)`$, and add 19 to every entry for $`(1,0,0)`$.
* At 26 take $`k=0,\ldots,7`$ and $`s\in\mathbb Z_{13}`$. Let $`c=(1,2,3,5,4)`$. Use the binary inner product of three-bit labels, denoted by a dot. Put
```math
v_j=13(c_j\cdot k)+14((j+1)s+1_{k=1}d_j)\pmod {26}.
```
Omit $`(k,s)=(0,0)`$, and add 19 to every entry for $`(1,0)`$.

At 21 the coefficients 7 and 15 lift residues modulo 3 and 7 respectively, and at 26 the corresponding moduli are 2 and 13. Each pair of H rows has every ternary difference twice, as can be read from the rows. At 26 every nonzero binary functional on the three-bit labels takes both values four times. Thus before the omission and correction, the offsets in every layer and the differences in each pair of distinct layers attain every value four times. Indeed the slope coefficient of each single coordinate and of each difference is nonzero modulo the larger prime, so it suffices to count the smaller-prime residues. Both omitted vectors are zero, precisely replacing their agreements by those of the central blocks. Adding a constant preserves differences.

The data satisfy the following conditions, which were used to find them. In each layer the masks partition the nonzero coordinates and their internal ordered differences cover every nonzero coordinate four times. All the row offsets together partition the nonzero rows. The multiset of x minus its associated r over the masks of layer j has just one repeated value, $`d_j`$, with multiplicity two. Two values are missing, one being $`d_j+19`$. Before correction the designated vector equals d (at 21 every $`d_j`$ is zero modulo three, and at 26 the parity vector is the low bit of c). The shift moves one occurrence from the double to a missing value, giving the required row counts. Equivalently the verifier checks all final counts directly.

The compressed checks use the same translation argument as for 25 below, now with a single initial column at $`a=0`$ and the row-zero transversal blocks. In checking distinctness one may normalize at each point of the first occupied layer. This catches all translation equivalences and stabilizers, including any between pure blocks with different offsets. The central block and each transversal need just their layer-zero anchor. The expanded check uses every cell.

## Paired starters at 25

For $`m=25`$ put $`X=\mathbb F_5^2`$, encode $`(a,b)`$ as $`a+5b`$, and let $`e=(1,0)`$. Points are $`(x,j)`$ for $`x\in X, j\in\mathbb F_5`$, indexed by $`25j+\mathrm{index}(x)`$. All vector operations use componentwise arithmetic. The following data give the complete recipe.

Take five blocks $`B_i`$. In $`B_0`$ the horizontal coordinates in layer order are $`0,3,5,9,20`$. For the others use this table.

| i | t | h | d | C |
|---:|---:|---:|---:|---|
|1|1|0|17|9,10,18,19|
|2|1|1|18|0,17,22,24|
|3|2|1|20|0,4,17,19|
|4|2|0|17|3,12,16,23|

Put the singleton $`d`$ in layer $`(1-h)t`$ and put the four entries $`d+(2h-1)c`$ for $`c\in C`$ in layer $`ht`$. For each sign $`\epsilon=+1,-1`$ and each $`a\in X`$, make a column. For every $`i,k\in\{0,\ldots,4\}`$ its row $`a+ke+r_{\epsilon,i}`$ contains
```math
\{(x+a+ke,\epsilon(j+k)):(x,j)\in B_i\},
\quad r_+=(13,9,20,0,19),\quad r_-=(16,2,11,20,8).
```
In each row list the second components form a permutation. Across the blocks the values $`x-je`$ are a permutation of X. These two tests give a partition in each column since for a prescribed layer the value of k is determined by j. The search matched same-layer differences twice in the initial five blocks. It matched each cross-layer difference up to horizontal negation, letting the reversed copy supply the other orientation.

Here are the remaining 74 columns. For each nonzero $`s=(u,v)\in X`$, the row of $`(x,j)`$ is
```math
x+(2v,u)+js.
```
For each $`b`$ equal to 5 or 15 in our encoding and each $`a,k\in\mathbb F_5`$ use the row
```math
x+z_{b,a}+b(j+k)^2+ae(j+k),
```
where $`z_5=(17,2,21,1,23)`$ and $`z_{15}=(24,7,13,24,3)`$.

These last three families partition points because at each layer they add a constant. With zero restored, the first uses each offset once per layer since the linear map has determinant $`j^2-2\ne0`$. For the other two families varying k cycles the five layers, so the offset distribution does not depend on j. For distinct layers, each complete family makes two given points meet once. In the linear family this follows by subtraction and in a quadratic family by taking the difference of the squares. After division by the layer difference the variables a and k have independent vector coefficients e and $`2b`$. Omitting zero removes exactly the meetings between layers at equal horizontal positions. No pair in the same layer meets in these columns.

For precision, the full finite test of this construction can be compressed as follows. Retain the two columns at $`a=0`$ in the first part and row zero of each transversal column. All 124 retained blocks, with their individual row numbers, are developed by adding every element of X to the horizontal and row coordinates. For the first two columns this generates the other columns, and for a transversal it generates the other rows. The compressed test checks the two partitions and the transversal conditions. At each layer, point coordinate minus row over these blocks must give four or five of each value. For each initial layer j, mark a point of that layer in each retained block in every possible way. Subtract the marked horizontal coordinate from those of its four partners, retaining their layer labels. Every point except $`(0,j)`$ must result four times. Both tests suffice by the unique translation sending the marked point to a prescribed point of its layer. Finally each block has a layer occurring exactly once. Choose the least such layer and subtract its unique horizontal coordinate throughout the block. The 124 normalized sets must be distinct. The chosen point is invariantly specified under horizontal translation, so the blocks have trivial horizontal stabilizers and different normalized sets give disjoint orbits. These compressed tests are checked in Lean. The independent Python verifier checks the entire array directly.

## Paired starters at 20

This time $`X=\mathbb F_5\times\mathbb F_2^2`$, labelled $`u+5v`$ for $`0\le u<5,0\le v<4`$, with bitwise exclusive-or on the two-bit component. There are five layers as before. In the pair20 seed the data list consists of eight records of length 11, each giving a scalar g followed by a block of five coordinate pairs $`(x,j)`$. Write $`z_i`$ for entry i of the shifts list, an element of X. Adding a scalar in X means adding in the first component only.

Use the first four records to make one initial column and the other four to make another. For record i and every $`k\in\mathbb F_5`$ put
```math
\{(x+gk,j+k):(x,j)\text{ in the record}\}
\quad\text{in row }gk-z_i.
```
Develop each column by translating both the horizontal and row coordinates by every element of X. This gives 40 columns. The scalar is constant within each group of four records. The four binary components of the shifts are distinct in each group, and $`x-gj`$ runs once through X in each group, yielding the required partitions.

Take the remaining 59 columns from the three arrays T, b and C in that seed. Index them by $`(i,s)\in\{0,\ldots,11\}\times\mathbb F_5`$ excluding $`(0,0)`$. Point $`(x,j)`$ uses row x minus the vector
```math
(b_i s^2 + js + C_{ij}, T_{ij}).
```
The design idea is that for two different layers the difference of first components ranges over $`\mathbb F_5`$ for each i. In T each difference of two columns takes each two-bit value three times. Thus complete families give three agreements for each cross-layer pair. The zero vector that is omitted would have accounted for one when horizontal coordinates coincide. The row adjustment uses the two square classes of $`\mathbb F_5^*`$ and independent translations $`C_{ij}`$ to compensate the initial-column counts.

The finite checks determine all the resulting numbers independently. As at 25, retain the two initial columns and the row-zero blocks of the transversals. Apply exactly the same tests of shape, row counts and partner differences, using subtraction in this X. For distinctness normalize each block in turn at all its points in its least occupied layer. A repeat between or within orbits would give two equal normalized sets, as the layer is unchanged by translation. This also covers blocks without a singleton layer. The positive tests certify the array. No general existence assertion about these auxiliary matrices is needed.

## A frame with 25 extra points

Here is a sufficient criterion and its proof. It explains the shorter certificates independently of direct verification of the expanded matrices.

Take an abelian group $`X`$ of size $`t`$, and put $`G=X\times\mathbb Z_5`$. Add 25 special points, five special rows to the ordinary rows $`X`$, and 24 extra columns to the ordinary columns $`G`$. Thus $`m=t+5`$. In the special rows and extra columns insert the simple design on 25 points certified by D5. Its seed is a permutation of 25 indices and a table of six labels per index. The six columns come from parallel classes of an affine plane of order five with relabelled lines. For powers $`k=0,1,2,3`$ use the table at the permuted index of $`R^k x`$ and apply $`R^{-k}`$ to its labels, where $`R`$ fixes zero and cycles consecutive quartets starting at 1 on both domains. The D5 check verifies the resulting array directly.

The remaining data are the following.

1. An ordinary starter column with one block per row. The finite parts $`B_i`$ partition $`G`$. The special rows have five finite points each. Exactly 25 ordinary rows have four finite points, and all other ordinary rows have five. Attach one different special point to each four. Develop column $`(a,b)`$ by translating finite points by $`(a,b)`$, ordinary rows by $`a`$, and fixing the other labels.
2. For each extra column $`e`$ a list $`f_e(j)\in X`$, one offset for each layer. Its ordinary row $`r`$ contains the five points $`(r+f_e(j),j)`$.

These prescriptions partition the points in every column. Each special point visits each ordinary row five times and its remaining frequencies come from D5. Each finite point visits each special row five times by translation. For a finite point $`(x,j)`$ and ordinary row $`r`$, its number of visits is the multiplicity of $`x-r`$ in
```math
\langle u-i: i\in X,\ (u,v)\in B_i\rangle
\ \uplus\ \langle f_e(j):e\rangle.
```
Indeed, each starter occurrence specifies a unique translating column. Require every multiplicity to be four or five for every $`j`$.

Two special points meet four times in D5. A special and a finite point meet four times by translating the four finite partners of the former. For distinct finite points, take the difference of the second minus the first and denote it by $`d\in G\setminus\{0\}`$. The number of ordinary meetings is the multiplicity $`U(d)`$ in all ordered within-block differences of the finite parts. Each representation specifies a unique translation sending the first starter point to the given first point. If its layer is $`j`$, the extra meetings have multiplicity
```math
V_j(d)=\#\{(e,k): k\ne j,\ (f_e(k)-f_e(j),k-j)=d\}.
```
Require $`U(d)+V_j(d)=4`$ for all such $`d,j`$.

To ensure that no block repeats, normalize a finite set at any one of its elements by subtracting that element. Require that all normalizations of all five-point starter blocks are distinct. Within each four-point finite part require distinct normalizations, since the special point identifies that starter block. These checks detect both translation equivalence and nontrivial stabilizers. Normalize the extra offset blocks at layer zero, and require those 24 sets distinct from one another and from every normalized five-point starter block. This suffices because the extra blocks are only translated horizontally. The all-special blocks are already simple and cannot appear elsewhere. This proves the criterion.

### How to read the compact data

Each T file gives the list of finite parts as pairs, their parallel list of row labels, and two length-five lists $`S,Z`$, together with either coefficients or permutations. Use the group specified below. Special rows have labels at least $`t`$. Attach the special points in order of appearance of the fours. In the coefficient version, in lexicographic order on nonzero $`(u,v)\in\mathbb F_5^2`$, take
```math
f_{u,v}(j)=S_{c_j(v+uj)\bmod 5}+Z_u .
```
The sum outside the subscript is in $`X`$. For each pair of different layers the two linear forms are independent because the coefficients are nonzero. Thus their pair of indices runs through all ordered pairs except $`(0,0)`$, so the same offset-difference histogram works for all distinct ordered layer pairs. For row counts the five bundles with fixed $`u`$ each contribute a translate of $`S`$, with one deletion overall. These facts motivated the search. Verification can simply enumerate the offset blocks.

In the version with a replacement let $`\pi_j`$ be the stored permutations of S, indexed starting at zero. They agree at indices 0 and 1. For the same 24 columns use
```math
f_{u,v}(j)=\pi_j((v+uj)\bmod5)+Z_u,
```
except that $`f_{0,1}`$ is the constant tuple with the stored replacement value. Before the exception, any ordered pair of layers sees all ordered pairs of values from S in the unshifted arrays, except the deleted common pair from the origin. The translations cancel when taking differences. Replacing one constant tuple by another also preserves every difference. For row counts, the bundle at zero now contributes just three common entries of S translated by $`Z_0`$, plus the replacement. In particular a search can first fit four complete translates and a three-element subset of a fifth translate in the bins of capacity five. Two vacancies will remain. Putting the replacement in one leaves a single vacancy. Simplicity still requires an independent check, which was done.

For the split version the permutations instead agree at index zero and have common unordered images of each pair $`\{1,2\},\{3,4\}`$. Use the same permutation formula with no replacement, except that in the two columns $`(0,3),(0,4)`$ use the last shift in the data in place of $`Z_0`$. This allows the two pairs of values in the bundle at zero to be translated independently, still with an identical histogram for each layer. As before all the translations cancel from the pair checks.

Use $`X=\mathbb Z_t`$ except at 27 where the three base-three digits add componentwise, and at 39 where a label $`a+13b`$ is added componentwise modulo 13 and 3. Positions in $`G`$ have integer index $`x+tj`$.

The compact inputs were found by imposing multiplier orbits, matching differences and then assigning rows. The search need not be trusted. The finite proof consists of the integer arrays in `cert/` and the exhaustive check described below.

## The seven other code maxima

The alphabet sizes here are $`m=19,22,23,24,27,28,29`$. We can meet the coding bound at all seven with a much smaller auxiliary design. This time the construction repeats a block. The arrays are therefore $`\mathrm{GBTD}_4(5,m)`$ if repeated blocks are allowed, but they are not simple.

Put $`t=m-1`$, $`G=\mathbb Z_t\times\mathbb Z_5`$. There are five extra points $`P_0,\ldots,P_4`$ and one extra row labelled t. In U followed by t the blocks are the finite parts of the starter, listed with their corresponding rows. The first five are fours, each assigned $`P_i`$ in order. The remaining $`t-4`$ are fives. The extra row contains a five. Develop by all elements $`(a,b)\in G`$ exactly as in the frame above, now in lexicographic order on $`a,b`$. Each of four further columns, indexed by the successive values z in Z, contains all five extra points in the extra row, and in ordinary row r the points
```math
\{(r+z,j): j\in\mathbb Z_5\}.
```
As in the preceding frame the point index is $`x+tj`$ and the extra points follow the finite points.

Here are sufficient tests on these shorter inputs. The finite starter must partition G with the shapes and rows specified above. Its ordered differences must cover each element with nonzero first component four times, with no other differences. In the list of $`x-r`$ from all finite starter entries $`(x,j)`$ in ordinary rows r, augmented by Z, every value must occur four or five times. These are also the tests implemented by UnitFrame, with the four extra columns included when checking differences.

Indeed each special point meets the other four special points once in each extra column and each finite point once for each of its four ordinary partners by translation. It visits each ordinary row five times and the extra row four times. Each finite point visits the extra row five times. At an ordinary row its frequencies are exactly the tested counts by unique translation. Finite pairs with the same horizontal coordinate meet in the four extras, and all other finite pairs meet four times by the difference test. The four extra columns necessarily repeat the block of five special points. Thus all pairs of words agree exactly four times, all frequencies are correct, and the length is $`5t+4=5m-1`$. The bound proves optimality independently of simplicity.

One idea is worth recording because it accounts for several of the small solutions. Write the nonzero layer labels as $`1,2,4,3`$, in powers of two. A pair of starter blocks can be obtained from one by shifting the horizontal coordinate and reversing the layer sign. This gives both signs of each nonzero layer difference for a fixed ordered horizontal difference. For a quartet, take all powers of doubling the layer and on odd powers reflect the horizontal coordinate by $`x\mapsto g-x`$. Counting both orientations of an unordered pair of entries, this still treats all four nonzero layer differences equally for a prescribed horizontal difference up to sign. For example, with original ordered difference $`(d,e)`$, the four images are $`(d,e),(-d,2e),(d,-e),(-d,-2e)`$, and one includes their negatives. The identity as multisets also holds when $`d=-d`$. The equal-treatment assertion here assumes $`e\ne 0`$. In a quartet a representative at $`(x,1)`$ covers horizontal x in layers $`1,4`$ and $`g-x`$ in layers $`2,3`$. This allows a search on the paired blocks leaving reflected sets of available positions in the two layer pairs. The data retain the actual blocks, so the correctness checks require no symmetry assumption.

## A separate partial result at 19

There is also an explicit **simple resolvable** $`2\text{-}(95,5,4)`$ design here in 19 rows and 94 columns. Its current row placement fails equitability. No new existence claim about ordinary resolvable designs is intended. The independent partial checker verifies all 1,786 different blocks, the 4,465 pair counts and the precise row defect. For 38 points the counts are one four and eighteen fives. For the other 57 points they are three fours, fourteen fives and two sixes. This accounts for exactly 114 excesses above five.

For reproducibility the point indices are $`19j+x`$, with $`x\in\mathbb F_{19}`$. Read each star19 record as a row followed by five pairs $`(x,j)`$. For each $`i=0,1,2,3`$ make an initial column from all six records with the three multipliers $`h=1,7,11`$. Rotate the labels $`1,2,3,4`$ by i steps, fixing zero. Multiply the row and x entries by h, with the following change before multiplication. When $`i<3`$ and $`h=7^i\bmod 19`$, add 1 throughout the horizontal and row entries of the first record, and subtract 1 in the second. The records have four matching entries apart from this translation. This exchanges the corresponding sets of four points. The two unmatched points leave holes filled by the row-zero cell. In layer zero that cell has horizontal coordinate $`-h`$, in layer $`1+i`$ it has h, and in all other layers zero. For $`i=3`$ it has zero everywhere. Translate each complete initial column by all 19 common horizontal and row shifts.

Ignore the first partial19 line, which encodes the first changed centre. Each of the other six lines gives a row r and five coordinates in layer order. For $`k=0,1,2`$ rotate layers $`1,2,3`$ by k steps, fixing 0 and 4. Multiply the coordinates and row by $`7^k`$ modulo 19. Develop this block by common horizontal and row translation within one column. This gives the remaining 18 columns. The negative conclusion concerns this row placement alone.

### A finite non-completion theorem for this prefix

**Claim.** Keep the first 76 columns of the displayed 19-row resolution, including their row labels. Use 18 further columns, each consisting of the 19 horizontal translates of one transversal, with the set of the 18 classes invariant under multiplying horizontal coordinates by 7 and cycling layers $`1,2,3`$ forward. There are **221** unordered sets of such columns that complete the simple resolution with index four, counted on the given labelled points and ignoring row placements in the final columns. None admits even a placement of one cell per additional column into row zero that keeps every point there at most five times. In particular arbitrary row permutations of the additional columns cannot suffice. There is no restriction on the symmetry of those row permutations.

Here is the exhaustive argument implemented independently in complete19.cpp. Normalize a transversal by subtracting its horizontal coordinate in layer 4 from all entries. Denote the resulting vector by $`v`$, with $`v_4=0`$. Each such vector represents one entire column up to row order. Distinct vectors give disjoint collections of cells. Any vector obtained by normalizing a transversal already in the prefix is forbidden. The symmetry on these vectors is
```math
T(v)=7(v_0,v_3,v_1,v_2,0)\pmod {19}.
```
Its cube is the identity. For each ordered pair of layers $`j,k`$ and difference d, compute the deficit from four meetings of $`(x,j),(x+d,k)`$ after the prefix, skipping identical points. The checker verifies independence of x, zero deficits within layers, valid cell sizes and simplicity of the prefix. A new class contributes once to each distinct-layer pair with $`d=v_k-v_j`$, and zero otherwise.

For $`j=4,k=0`$, the deficit is three at zero, zero on $`\{8,12,18\}`$, and one at each of the other 15 nonzero elements. Nonzero values of $`v_0`$ therefore require five orbits of triples, one per remaining multiplicative coset of $`\{1,7,11\}`$. In each case choose its unique representative with $`v_0`$ the smallest element of that coset. For $`v_0=0`$ one needs either another triple or three distinct fixed vectors. Take the lexicographically first representative of a triple or enumerate the three-element subsets of the fixed vectors. All representatives are obtained by running $`v_1,v_2,v_3`$ independently through the field. Thus choosing one option in each of the six lists enumerates every candidate exactly once.

For speed, store a bit for each required nonzero difference from layer 4, 0 or 2 to layer 1. Each deficit at these nonzero differences is at most one, as verified before enumeration. An option with a forbidden or repeated such difference is discarded. Chosen masks must be disjoint and must cover all the required bits. Each remaining option covers at most nine, justifying the pruning test. At each leaf the checker tests **all** layer differences, including zero. This yields 178 sets with six triples and 43 with three singletons.

For each set, subtract the number of appearances of point p in row zero of the prefix from five. This gives capacity $`5-\#\{c<76:W_{pc}=0\}`$. For the next class try all 19 translations as its cell in that row, decrementing the five capacities and backtracking when a capacity would be negative. This branches on every possible placement of a single row with the required upper bounds. Exhaustion without a leaf for every set proves the claim. The standalone run also mutates a prefix entry and requires rejection. The shorter obstruction.py performs an independent version of this last test directly on the one displayed array, using bit sets of still available cells and choosing the next class with the fewest choices. The same Python test is applied to every saved completion in inspect19.py. Each line of resolutions19.txt is one set of 18 consecutive five-entry normalized vectors. The Python program builds all the corresponding cells, checks the pairs and orbit type, rejects duplicate solutions and verifies inclusion of the displayed example. It also tests a corrupted vector from each line. The C++ enumeration regenerates the list and compares it byte for byte. Neither exclusion applies if the prefix changes, and only the family test addresses alternative completions.

## Verification and deduction

For each file the standalone verifier checks its point count, column count, alphabet and every frequency. For each column it buckets the point indices by their row, checks the exact multiset of cell sizes, and inserts the ordered lists of increasing point indices into a set. For every design it checks that the set has as many elements as cells. It increments every unordered pair in every cell, and loops over **all** point pairs including pairs absent from the counter, comparing with an independent word-agreement count and testing the required multiplicities. Finally it checks the minimum distance and the integer upper-bound inequality. No random or optimization step is involved. The C files repeat blocks, so they are exempt from the test of distinctness. Each is also tested for rejection as a simple design. The separate seed checker verifies the auxiliary claims about the two field inputs, permutation data, the affine plane, the two cyclic corrections, the paired starter parameters and the frame offset recipes. It corrupts each type of input in turn.

The new cases are listed in [the main page](README.md). Applying the two bounds to the checked witnesses proves the asserted exact maxima. For clarity, among integers from 5 to 61 inclusive, remove the published intervals 5–18, 30, 42, 46, 48–50 and 54–57. This leaves
```math
19\text{–}29,\quad31\text{–}41,\quad43\text{–}45,\quad47,\quad51\text{–}53,\quad58\text{–}61.
```
Each of the 33 remaining integers has a D witness or one of the seven U constructions above. The published theorem supplies all larger sizes. Thus the formula of Theorem 2.3(iv) holds for every $`q\ge5`$.

For Theorem 3.5(iv) there are two readings. If blocks may repeat, the same 33 arrays and the published theorem show that a $`\mathrm{GBTD}_4(5,m)`$ exists for every $`m\ge5`$. If all blocks must be distinct, only the 26 D sizes are added, and 19, 22, 23, 24, 27, 28 and 29 remain open. We use the published results as printed and did not check whether those designs have distinct blocks. In particular we do not claim a design with distinct blocks at every size from 30 up. The distinction matters because a code alone need not give an array with distinct blocks. The 26 new designs pass the stronger test.

For completeness, the passage from designs to codes holds for all integers $`k,m\ge2`$. An index $`k-1`$ GBTD gives $`km`$ distinct equitable words by the same incidence argument. Their length is $`km-1`$ and their distance is $`km-k`$. With one further word the balanced column populations would be one $`k+1`$ and $`m-1`$ copies of $`k`$. Hence the lower bound on total agreements minus the budget would be
```math
(km-1)\left(m\binom{k}{2}+k\right)
-(k-1)\binom{km+1}{2}= k(m-1)>0.
```
This proves the implication without asserting any further existence. Conversely, at size $`km`$ the minimum total is
```math
(km-1)m\binom{k}{2}=(k-1)\binom{km}{2}.
```
So the upper limit on agreements is attained by every pair, and every column must have exactly k occurrences of each symbol, by strict improvement under the balancing operation above. If the code is equitable, each symbol in each word occurs $`k-1`$ or k times. The fibres therefore form the required resolvable array. When all fibres are distinct this is a simple design. So designs and optimal codes correspond in both directions, with simple designs corresponding to codes whose fibres are all distinct.

## Generality of the field method

The following is a construction result, and its priority is uncertain. CKLW Theorem 3.5(ii), (iii) and (iv) already claim existence for block sizes $`k=3,4,5`$ at all sizes from 3, 4 and 62 respectively, so for those block sizes only the construction could be new. For general $`k`$ we found no earlier statement of this form, but the cyclotomic method is standard and we make no priority claim.

**Proposition.** Let $`k\ge3`$, $`s=\binom{k+2}{2}`$, and let Q be a prime power with
```math
k\mid Q-1,\qquad \sqrt Q>s(2k)^s.
```
If k is odd or $`(Q-1)/k`$ is odd, there is a simple $`\mathrm{GBTD}_{k-1}(k,Q)`$ by the one-starter field method above. If k and $`(Q-1)/k`$ are both even, the required ordered difference identity for one set B developed by all nonzero kth powers is impossible, regardless of the size bound. This last assertion concerns only the specified construction.

**Proof.** Let K be the subgroup of kth powers in $`\mathbb F_Q^*`$. It has index k by cyclicity. To recall why the field group is cyclic, let e be the least common multiple of its element orders. For each prime power exactly dividing e, take an element whose order contains that prime power and power it to obtain that order alone. The product has order e by commutativity and coprimality. Every group element is a root of $`X^e-1`$, hence there are at most e of them, proving cyclicity.

Color directed differences by their cosets of K. For odd k, $`-1\in K`$, so the color is independent of orientation. For even k the characteristic is odd, and the unique element of order two belongs to K exactly when $`|K|`$ is even. When that happens, every coset receives an even number of ordered differences within B because reversing a pair preserves color. Developing by K gives that even count at each element of the coset, making the required odd multiplicity $`k-1`$ impossible. In the remaining even case negation pairs up the k colors without fixed points.

First we show that every prescription of colors on the s edges of a labelled complete graph on $`k+2`$ vertices, with one orientation chosen per edge, can be met. Write $`Q=p^a`$ with p prime. Choose a nonzero linear functional L from the field as a vector space over $`\mathbb F_p`$ to $`\mathbb F_p`$ and put $`\chi(x)=\exp(2\pi i L(x)/p)`$. For a coset C let $`f=1_C`$ and $`d=|C|/Q`$. The sums $`F(r)=\sum_x f(x)\chi(rx)`$ satisfy
```math
\sum_r |F(r)|^2=Q|C|.
```
Indeed expanding gives the inner sum $`\sum_r\chi(r(x-y))`$, equal to Q for equal indices and zero otherwise. For unequal indices the products range over the field and L takes all p values equally often. Each nonzero frequency has the same value as all its multiples by K by changing variables, so $`|K|\,|F(r)|^2\le Q|C|`$ there. As $`|K|=|C|`$, the matrix $`f(x-y)-d`$ has operator norm at most $`\sqrt Q`$. In detail, the Q vectors with coordinates $`Q^{-1/2}\chi(rx)`$ are an orthonormal basis by the same sum. The matrix acts on them with eigenvalues $`F(-r)`$ for nonzero r and zero at frequency zero.

Count all assignments of field values to vertices by summing the product of the prescribed edge indicators. Replace one indicator at a time by d. Keeping every other vertex fixed, the remaining factors apart from the edge being replaced split as a product of a function of one endpoint and a function of the other, with absolute values at most one. By the norm bound and Cauchy–Schwarz the change in the sum over the two endpoints is at most $`Q^{3/2}`$. There are $`Q^k`$ assignments of the other vertices. Thus the original count is at least
```math
Q^{k+2}(d^s-s/\sqrt Q)>0,
```
since $`d=(Q-1)/(kQ)\ge1/(2k)`$. Repeated vertex values cannot contribute to the original product.

Name the vertices $`o,c,h_0,\ldots,h_{k-1}`$. Number the colors modulo k. Give both $`h_i-o`$ and $`h_i-c`$ color i, and $`c-o`$ any color. For differences among the h's use these prescriptions.

* For odd k give $`h_i-h_j`$ color $`i+j\bmod k`$. Among ordered pairs of distinct indices every sum occurs $`k-1`$ times because doubling permutes the residues. The missing incident color $`2i`$ distinguishes each vertex.
* For even k take one representative color in each negation pair. Partition the $`\binom{k}{2}`$ differences $`h_i-h_j`$ with $`i<j`$ arbitrarily into $`k/2`$ classes of size $`k-1`$, one for each representative color. The reverse differences account for the other colors exactly $`k-1`$ times each. Vertex i is distinguished by its $`k-1-i`$ differences to other vertices in the representative colors, taking i as minuend.

Realize the prescription and translate o to zero. For $`B=\{h_i\}`$, both B and $`B-c`$ are transversals. Multiplying all ordered nonzero differences by K therefore covers every nonzero field element exactly $`k-1`$ times by the color counts. A color-preserving permutation of B is the identity by the vertex distinctions. In particular if $`uB+a=vB+b`$ for $`u,v\in K`$, the permutation $`x\mapsto (ux+a-b)/v`$ fixes every element, so $`u=v`$ and $`a=b`$.

Use k layers. As before, in column a put all $`(j,a)`$ in row a and the pure block $`a+h_j u B`$ of layer j in row $`a+h_j u c`$ for each $`u\in K`$. Choose k distinct nonzero field labels $`w_j`$, and a set of $`k-1`$ field elements b including zero. Include all transversal columns $`(b,s')`$ with $`s'\in\mathbb F_Q`$ except $`(0,0)`$, with row $`x+w_js'+bw_j^2`$. The transversal identities partition every first-part column and give one occurrence per row there over the whole first part for each point. The difference identity gives $`k-1`$ same-layer agreements. Each of the $`k-1`$ complete affine families gives one cross-layer agreement and one occurrence per row because the labels are distinct and nonzero. The central blocks replace exactly the agreements deleted with $`(0,0)`$. Each point therefore occurs k times in all rows except one, where it occurs $`k-1`$ times. Distinctness of pure blocks follows by dividing within a layer by $`h_j`$ and applying the preceding affine argument. Distinctness of the other blocks follows from equality of degree-at-most-two polynomials at $`k\ge3`$ distinct arguments. There are $`kQ-1`$ columns. This proves the proposition.
