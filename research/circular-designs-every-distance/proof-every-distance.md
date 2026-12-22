# Proof: one circle balanced at every distance from 1 to a fixed k

**Theorem.** For each integer $`k\ge1`$ there is a finite $`N(k)`$ such that for every integer $`n\ge N(k)`$ there exists a cyclic word $`s`$ of length $`n(n-1)`$ on $`n`$ letters with the following property. For every $`j=1,\ldots,k`$ the map
```math
i\longmapsto (s_i,s_{i+j})
```
is a bijection from the positions to the ordered pairs of distinct letters.

This concerns the directed, self-pair-free question of [Aldred, Bailey, McKay and Wanless](https://doi.org/10.1093/biomet/asu036). We use Wilson's existence theorem for pairwise balanced designs (PBDs) and elementary finite field facts. We include the needed affine-plane seed argument in [seed.md](seed.md). The proof uses no computed existence certificates. The [Lean checks](lean/README.md) cover local statements only. They are supplementary, and the theorem itself is not checked by Lean.

### Idea

Take $`h`$ large equal groups and a much smaller last group. A transversal design partitions the pairs between groups into blocks. An ordinary block of size $`h`$ gets one circle. A block of size $`h+1`$ gets an **odd** number of circles, possibly very many. In each enlarged block designate one circle as main. Each extra circle can be inserted at the cost of interchanging the continuations of two main circles. The interchanges come in pairs and can be undone using further cuts. This permits a single prescribed routing of the main circles.

We do this locally inside each block of a second transversal design. One further circle, supplying pairs inside a group, may be included in each local operation. A first application without this option, iterated down to bounded sizes, supplies the internal circles for the final application. The two applications use different constants.

## 1. Cuts and permutations

A collection of circles *covers* a set of ordered pairs when at each required lag their multiset over the collection is that set with multiplicity one. A window is a consecutive string of positions, and is *simple* if its letters are distinct. Everything needed about cuts is proved in this section. The same cutting rule and translations are used in [three-distances-explicit.md](three-distances-explicit.md) and [prime-power-orders.md](prime-power-orders.md).

Use disjoint windows of $`2k`$ positions on the original circles. At a simultaneous cut, one such window per index $`z`$ is divided into halves $`L_1,\ldots,L_k\mid R_1,\ldots,R_k`$. Route the left half at $`z`$ to the right half at $`Pz`$, for a permutation $`P`$. It suffices that
```math
[(L_i(z), R_j(Pz))]_z=[(L_i(z),R_j(z))]_z\qquad (1\le j\le i\le k) .\qquad\text{(1)}
```
Indeed the distance across the cut is $`k+j-i`$. The segments between cuts have at least $`k`$ positions, so no pair at distance at most $`k`$ crosses two cuts, before or after routing. All other pairs in the segments are unchanged. One may omit fixed indices, since their contributions on the two sides of (1) agree. This proof applies simultaneously to different sets of cuts satisfying (1).

We often use consecutive $`2k`$-windows in a longer interval with a common order across the indices. Routing at their middles keeps moving forward in the interval. Every interior position belongs to a path from an entrance to an exit, by also following the routing backwards. Thus for tracing the circles the whole interval acts by the product of its permutations in time order. We write products as functions, rightmost first. With one interval per circle, the resulting circles correspond exactly to cycles of that product. An indexed interval on which the net routing fixes an index can still have different letters in its interior. Only its connection from entrance to exit is being asserted.

### Plane switches

Let $`V=F^2`$ for a finite field $`F`$ of order $`q`$ and characteristic $`p`$. A direction here means a nonzero linear form on $`V`$ up to scalar, with representatives
```math
H_s(x,y)=x+sy,\qquad H_\infty(x,y)=y .
```
At any one cut suppose the $`2k`$ letters at $`z\in V`$ are columnwise functions of $`2k`$ pairwise independent forms, meaning every two forms are linearly independent. The functions may differ between columns but are fixed across $`z`$. For each compared left and right form $`f,g`$ define $`M=M(f,g)`$ by
```math
f(Ma)=0,\qquad g(Ma)=g(a).
```
For a displacement $`a`$, and a specified pair of cut boundaries, take
```math
W(a)=\mathrm{span}_{\mathbb F_p}\{a,\ M(f,g)a\text{ for the comparisons at the two boundaries}\}.
```
Write $`W_{r,s}(a)`$ when the chosen boundaries are numbered $`r,s`$. There are at most $`B_p=p^{1+k(k+1)}`$ vectors, each $`Ma`$ for an operator from the corresponding prime-field span of $`I`$ and the comparison operators. Translation by $`\pm a`$ on $`x+W(a)`$, identity off it, satisfies (1) at either boundary. On the coset the new compared values at $`z`$ are the old ones at $`z\pm M(f,g)a`$, a reindexing of the same coset. Consequently it suffices to have the stated letters on the participating cosets alone.

At four successive boundaries let $`A`$ translate by $`a`$ on $`x+W_{2,4}(a)`$, and $`B`$ by $`b`$ on $`x+W_{1,3}(b)`$. Suppose $`a,b\ne0`$ and the cosets meet only in $`x`$. Use, in time order,
```math
B^{-1},\ A^{-1},\ B,\ A .
```
The net routing is $`(x,\ x+a,\ x+b)`$. Following those three inputs gives the displayed cycle. To check the others, an input in the support of $`A`$ alone, other than $`x+a`$, stays away from $`x`$ under $`A^{-1}`$ and so the two $`A`$ moves cancel. An input in the support of $`B`$ alone, other than $`x+b`$, stays away from $`x`$ under $`B^{-1}`$ and so the two $`B`$ moves cancel. Inputs outside both are fixed. We call this a four-cut operation.

**Arbitrary triples.** With 16 successive boundaries as above, for $`q`$ sufficiently large at fixed $`p,k`$, any specified 3-cycle on distinct indices $`x,y,z`$ can be made. One may additionally avoid all indices whose second coordinate lies in a set $`E`$ excluding the three given second coordinates, provided
```math
7/q^2+4(B_p^2+2B_p|E|)/q<1.\qquad\text{(2)}
```
In fact, with $`A_w=(w,u,v)`$ use
```math
(x,y,z)=A_y A_x^{-1} A_z A_y^{-1}.
```
This follows by evaluating on the five indices. Choose $`u,v`$ independently uniformly on $`V`$. Collisions cost at most $`7/q^2`$. In each factor the two displacements are independent uniform vectors, interchanged for an inverse. A nonzero coincidence $`Ma=Nb`$ for fixed operators has probability at most $`1/q`$ by conditioning on $`a`$, since a nonzero $`N`$ has rank at least one. The second coordinate of $`w+Ma`$ is constant at the allowed value or is uniform. The union bound gives (2). The combined supports have size at most $`8B_p`$. Translating a whole construction translates the prescribed cycle. Disjoint supports can be used in parallel by (1).

### A single cycle in 17 boundaries

At one boundary an affine permutation with linear part $`T`$ satisfies (1) on the full plane if $`f,gT`$ are independent for every comparison. Indeed the changed form pairs still give all of $`F^2`$ once. Identify the plane with the quadratic extension and take multiplication by a primitive element $`\gamma`$, or by $`\gamma^2`$. For odd $`q>3`$ neither multiplier lies in $`F`$ since its order exceeds $`q-1`$. Neither linear map has an eigenline over $`F`$, since a nonzero eigenvector in the extension would give the multiplier itself as eigenvalue. An invariant line in the dual would give an invariant kernel in the plane. A uniformly random conjugate sends a given dual direction to a uniform different one. This follows from transitivity of the stabilizer of a direction on the others, by mapping bases to bases. For each comparison the probability of failure is $`1/q`$, so a conjugate working for all comparisons exists for $`q>k(k+1)/2`$. We can center the affine map at any point by conjugating by a translation.

Multiplication by $`\gamma`$ centered at $`x`$ fixes $`x`$ and cycles all other indices. Multiplication by $`\gamma^2`$ has three cycles, the center and two equal nontrivial cycles. Follow the latter map by a 3-cycle on one representative of each, using the next 16 boundaries with (2) for $`E=\varnothing`$. This joins the three cycles because the three outgoing paths are cyclically exchanged. This gives the required single cycle. Forms may change between boundaries. We use this for large fields of characteristics 3 and 5.

## 2. Circle ingredients

Put
```math
u=8k,\qquad v=2k(8+17)=50k,\qquad w=2k(17+17)+u=76k .
```
These are the window lengths for a four-cut operation, the main routing inside a local design, and the outer routing with an extra saved window, respectively.

### An attachment on a bounded set of directions

Fix a sufficiently large power $`b`$ of 3. It will stay fixed. Suppose the field of the local plane contains $`J=\mathbb F_{b^2}`$. Temporarily use coordinates with the **receiving** group, the group that contains the internal window, in direction infinity. An index $`(x,y)`$ selects the point labelled $`H_s(x,y)`$ in each direction $`s`$. We want to include one internal circle whose simple $`u`$-window consists of points of the receiving group. We can assign their labels to be distinct $`\lambda_1,\ldots,\lambda_u`$ in
```math
\{\tau^{b-1}:\tau\in J^*\},
```
a set of size $`b+1`$. For each $`t\in J^*`$ use the state
```math
 z_t=(t^{-1},t^{b-1}),\qquad
 D_i(t)=(\lambda_i t-t^b)^{-1},\qquad\text{(3)}
```
where inversion of zero denotes direction infinity. Require a window on the main circle of this state with the selected points in directions $`D_i(t)`$ in order. These directions are distinct at each state, and all belong to $`J\cup\{\infty\}`$. The states are distinct by their first coordinate.

Use index $`t=0`$ for the internal window. In column $`i`$ the letter is a function of $`\delta_i(t)=\lambda_i t-t^b`$. For $`\delta\ne0`$ it is the point with direction $`1/\delta`$ and label $`\lambda_i/\delta`$, since $`1/t+t^{b-1}/\delta=\lambda_i/\delta`$. At zero it is the point of the receiving group with label $`\lambda_i`$, including at $`t=0`$. On the two-dimensional space $`J`$ over $`\mathbb F_b`$, each $`\delta_i`$ is linear with a one-dimensional kernel, since the nonzero solutions to $`t^{b-1}=\lambda_i`$ form a coset of $`\mathbb F_b^*`$. Kernels for different columns are distinct. Identifying each image separately with $`\mathbb F_b`$ therefore supplies the forms of §1.

A four-cut operation centered at zero is possible. Independent uniform displacements fail by being zero or by having a nonzero coincidence with probability at most $`2/b^2+B_3^2/b`$. Choose $`b`$ with this bound below 1 and $`b+1\ge u`$. Thus the internal circle and two different main states undergo a net 3-cycle. All other indices of (3) are fixed by the net operation. We will ensure the requested windows exist. The construction extends the projective coordinates in [the three-distance proof, §3](three-distances-explicit.md).

### The two consecutive block sizes

Choose integers $`d,e`$ sufficiently large with $`e`$ odd, and take
```math
 K=\{2^d,2^{d+1},3^e\},\qquad \min K-1>u( b^2+v+w+5).
\qquad\text{(4)}
```
We use [Wilson's asymptotic PBD theorem](https://doi.org/10.1016/0097-3165%2875%2990067-9) in its [index-one form](https://encyclopediaofmath.org/wiki/Pairwise_balanced_design). For fixed finite block sizes $`K\subset\{2,3,\ldots\}`$, every sufficiently large $`m`$ with
```math
 \gcd_{s\in K}(s-1)\mid m-1,\qquad
 \gcd_{s\in K}s(s-1)\mid m(m-1)
```
has a system of subsets of sizes in $`K`$ covering every unordered pair exactly once. Here the first gcd is 1 since $`2^{d+1}-1-2(2^d-1)=1`$. For the first two sizes the second gcd is $`2^d`$, and $`3^e\equiv3\bmod4`$, so the full second gcd is 2. Thus all $`m\ge m_0`$ work for some fixed $`m_0`$, which we increase to exceed $`u+1`$.

On a block of prime power size $`s`$ identify the points with a field and use the $`s`$ simple circles
```math
c+g^i\quad(i\bmod s-1),\qquad c\in\mathbb F_s
```
with $`g`$ primitive. At lag $`j\le k`$ the ordered difference determines $`g^i`$ uniquely by division by $`g^j-1`$, and the first point determines $`c`$. Thus at every $`m\ge m_0`$ we have a collection of simple circles covering all unequal ordered pairs.

Choose $`h=3^{2D_0}`$ sufficiently large, fixing it from now on. Require $`h>m_0+b^2+v+w+u+10`$. By the [seed lemma](seed.md) for lag bound $`v+w+u`$ it has one circle covering all required pairs, in which every window of length $`v+w+u`$ is simple. Indeed repeats at a smaller positive distance are excluded. This gives our ordinary block.

For $`h+1`$ use the PBD collection. Since $`h\equiv1\bmod4`$, we have $`h(h+1)\equiv2\bmod4`$. Summing $`s(s-1)`$ over its blocks gives $`h(h+1)`$. The two even sizes are multiples of 4 and contribute zero modulo 4, and $`3^e`$ contributes 2. The number of odd blocks is odd. Consequently the number of circles is odd too, since a block contributes $`s`$ circles. Fix one as main. Its length allows any requested list of at most $`v+w+u`$ distinct points as a consecutive window by relabelling the entire collection. We call all other circles *extra circles*. They occur in pairs.

## 3. Inserting many pairs of extra circles

Here $`h,k,K,b`$ are fixed as above. Fix any further integer $`L\ge1`$. Work over a sufficiently large field $`F`$ of order $`a`$, where $`a`$ is a power of $`b^2`$ so that $`F`$ contains $`J`$. Its plane of states is $`V=F^2`$. Use a transversal design on $`h`$ full groups of size $`a`$ and a last group with labels in $`Y\subset F`$, $`|Y|\le L`$. A state $`(x,y)`$ selects the point labelled by its group's linear form in every full group. It selects the last point labelled $`y`$ just when $`y\in Y`$. Use $`H_\infty`$ for the last group and pairwise distinct finite directions for the others. Rescaling a form only changes the labelling. Two points from different groups determine one state by independent equations.

States with $`y\in Y`$ will be called exceptional. At each other state use one main circle as at order $`h`$. At each exceptional state use the collection at $`h+1`$. By the transversal property the resulting circles together cover exactly the ordered pairs between groups. The rest of this section specifies the windows and proves a routing assertion for these circles.

### Directions and reserved windows

Allow at most $`b^2+1`$ full groups to have preassigned distinct directions, for the possible use of (3). From the other full groups choose distinct ordered groups for a common main window of length $`v`$, the same at every state. Its first $`8`$ boundaries will be used in this section and its last 17 in §4. We require the main circle of each state to have this window of its selected points, and may also reserve a window of length $`u`$ in preassigned groups and the last group at each of at most $`b^2`$ designated states. Any last point requested must be present, and the directions in that window must be distinct. These requirements are disjoint in groups and can be imposed when relabelling by §2. We may also prescribe a list of $`w`$ distinct full groups disjoint from the $`v`$ common groups, for a later window at one ordinary state outside the designated states. The latter state will be chosen after routing positions are allocated. At an ordinary state the labelling can be deferred until we know all requirements there.

Each extra circle can supply a simple window of length $`u`$ avoiding the last group, all preassigned groups, and the $`v`$ common groups. In fact the circle is simple, so at most $`b^2+v+2`$ positions are forbidden. Each forbids at most $`u`$ starts, so (4) suffices. Choose such a window in each extra circle. The ordered list of its groups will be called its list. At one state no two extra circles have the same list, since even their first ordered pair would repeat at lag one. Pair the extras at each exceptional state in any way, ordering the members of each pair.

We choose the finite directions of the groups without preassignments to have the following additional property. Write $`\pi(x,y)=y`$. For either of the two spans of operators used in any four-cut operation on a list of $`u`$ distinct such groups, the map
```math
 M\longmapsto\pi M
\qquad\text{(5)}
```
is injective on the span over $`\mathbb F_3`$. Here we include $`I`$ as in §1. The property will apply both to extra lists and to the first eight common boundaries.

To see existence, temporarily take the finite slopes as independent variables. For a comparison of directions $`s,t`$ one has
```math
 M(f,g)=\binom{-s}{1}\frac{(1,t)}{t-s},\qquad
 \pi M(f,g)=\frac{(1,t)}{t-s}.
```
The formula is unchanged by rescaling the forms. The rational functions $`1/(t-s)`$ for distinct unordered pairs in this span are linearly independent over $`\mathbb F_3`$. After clearing their product of denominators, set the variables of one pair equal. Only that term survives and the other factors there are nonzero polynomials. Each pair is used just once because the list is distinct. Hence the first coordinates force all comparison coefficients of a vanishing row combination to be zero. Then $`\pi I=(0,1)`$ forces the remaining coefficient to be zero as well. Avoiding these finitely many nonzero polynomial obstructions, coincidences and preassigned slopes is possible for large $`a`$. Indeed, for each nonzero combination use the numerator of the first entry when any comparison coefficient is nonzero, and the constant second entry for a multiple of $`I`$ alone. Multiply these tests and the linear factors excluding all direction collisions. A bound for the degree of this nonzero product is
```math
h^2+h(b^2+1)+2h^u B_3 k(k+1).
```
There are at most $`h^u`$ lists, two spans per list, at most $`B_3`$ coefficient choices per span and at most $`k(k+1)`$ denominators. For $`a`$ larger than the degree the product cannot vanish everywhere, by the univariate root bound applied successively. This proves (5) simultaneously for all lists.

### What a pair of insertions must do

For one pair at state $`z`$ we allocate four ordinary states
```math
p_1=z+A,\qquad p_2=z+B,\qquad p_3=z+C,\qquad p_4=z+D .
```
For the first extra circle use its list at its own window and also at auxiliary windows on ordinary main circles. Perform the four-cut operation centered at $`z`$ with displacements $`A,B`$. The index $`z`$ in this operation stands for that **extra** circle. The main circle at $`z`$ has its own separate cuts. This results in a 3-cycle on the extra and the main circles at $`p_1,p_2`$. Use $`C,D`$ for the second extra in the same way at its own list. The four-cut tests hold since the lists use fixed group directions and the selected labels at participating states are their linear forms. The point $`z`$ has two distinct extra windows, one on each of the two circles.

Tracing only from main entrances to main exits through these operations, the first interchanges $`p_1,p_2`$, threading the entire remaining part of the extra circle through one route. In detail, with the extra indexed by $`e`$, the net cycle $`(e,p_1,p_2)`$ sends the path entering at $`p_1`$ to the exit at $`p_2`$. From $`p_2`$ it goes to the exit at $`e`$, around the extra circle to its entrance, and out at $`p_1`$. There is no separate cycle. The two extra insertions thus induce
```math
(p_1\,p_2)(p_3\,p_4).
```
On the first eight boundaries of the common window we ask for the very same permutation. This takes two four-cut operations since
```math
 (p_1\,p_2)(p_3\,p_4)=(p_1,p_3,p_2)(p_1,p_3,p_4).
\qquad\text{(6)}
```
Use the right factor first. Each factor is centered at $`p_1`$ with the displayed two differences as displacements. These common windows are on the main circles throughout.

### Simultaneous allocation

We now prove that all the required supports can be allocated. In particular each ordinary state needs at most one auxiliary window for the extra circles, disjoint from its common window. This holds because two auxiliary supports can meet only at a common height, each noncentral height belongs to one point of one prototype, and translates of that point have different first coordinates. This is the point of allowing $`a`$ to grow after fixing $`L`$.

For each $`y\in Y`$ and each ordered pair of lists occurring together at height $`y`$, take a single independent set of four vector variables $`A,B,C,D`$ for that combination. **Reuse** these displacements for all $`z=(x,y)`$ having that ordered pair. There are at most $`Lh^{2u}`$ combinations. First consider the prototype $`z=(0,y)`$. Its sets of participating indices, before translating by $`(x,0)`$, have the following forms. In each row $`M,N`$ run over the two operator spans for the indicated operation, including zero.

| Operation | First support | Second support |
|---|---|---|
| first insertion | $`z+MA`$ | $`z+NB`$ |
| second insertion | $`z+MC`$ | $`z+ND`$ |
| right factor of (6) | $`z+A+M(C-A)`$ | $`z+A+N(D-A)`$ |
| left factor of (6) | $`z+A+M(C-A)`$ | $`z+A+N(B-A)`$ |

For the two insertion rows together require all projected heights except their common center to be distinct, to avoid $`Y`$ and the heights of the designated states, and to differ from all other prototypes' noncentral insertion heights. Repeated occurrences of the center are identified for this test. For each correction row separately require all projected heights, including that row's center counted once, to be distinct within and across prototypes for that row.

Every required inequality can be achieved simultaneously. For the insertion rows a noncentral projected offset is a nonzero linear function of the corresponding displacement variable by (5). Distinct operators on one variable give distinct rows, and the four variables are independent. In either correction row, change independent variables to $`A,C-A,D-A`$ or $`A,C-A,B-A`$. The projected center now contains $`\pi A`$ and each remaining projected difference from it has exactly the same independence property as above. In particular all projected heights in a correction row are nonconstant, and comparing different prototypes uses independent variables. Hence each prohibited equality is a proper affine equation, with probability at most $`1/a`$ for independent uniform choices. For clarity put $`U=4B_3 L h^{2u}`$. There are at most $`U`$ noncentral heights tested for the insertions and at most $`U`$ heights for each of the two corrections. The number of equations to avoid is bounded by
```math
3U^2+U(L+b^2).
```
For $`a`$ larger than this fixed number the union bound proves the assertion. This choice is uniform even when the lists and labels depend on $`a`$.

This test ensures nonzero displacements and exactly the central intersection of the two supports in each operation, since $`I`$ belongs to each span. Translates of one prototype by distinct $`(x,0)`$ have disjoint supports within each tested family, as each height corresponds to just one prototype point and its translates at that height have different first coordinates. The only coincident insertion centers for different pairs are on distinct extra circles. At a given state an ordered pair of lists is used at most once. Thus ordinary auxiliary windows are required on disjoint sets of ordinary states avoiding the designated states, and their lists are disjoint in groups from the common list. Each can be imposed by the seed window. Both common correction rows can be executed, one after the other, on their respective four boundaries. No disjointness between different rows of (6), or between the common and auxiliary operations on the state set, is needed. Their windows occupy separate positions.

Consequently the insertions collectively induce a product $`T`$ of disjoint transpositions on the ordinary main states, with every extra included. The first eight common boundaries realize $`T`$ also. In addition, the heights of all ordinary states needing auxiliary windows belong to a set of bounded size independent of $`a`$. This last fact follows directly from the prototype count and the support bound.

## 4. The local lemma with one optional attachment

Here is the precise output of the local construction. Take $`L`$ fixed and $`a`$ as in §3, sufficiently large uniformly for all the choices below. Use $`h`$ full groups of $`a`$ points and one last group of any size from 0 to $`L`$. Specify $`w`$ distinct full groups in order and one point of each. Optionally give one further circle, of length at least $`u`$, with a simple $`u`$-window on one group, called the receiving group. The rest of this circle is unrestricted. Then there is **one circle** with the combined lag multisets of all ordered cross-group pairs and the given circle, with the $`w`$ specified points in order in an intact window. The optional circle may have letters elsewhere in the alphabet. The combined multisets are taken with multiplicity, so the lemma does not require a disjointness assumption on its lag pairs.

To prove this, assign directions and point labels afresh within this construction. If attaching a circle, arrange (3) as follows.

* For the last group as receiving group, use the coordinates of (3) directly. Give its $`u`$ specified window points the prescribed $`\lambda_i`$ as labels, and add arbitrary other distinct labels to get $`Y`$ of the required size. Thus every request at infinity is present.
* For a full group as receiving group, use direction $`H_0`$ for it in the coordinates of §3. Interchange $`x,y`$ to get the coordinates of (3), so the receiving group is now at infinity there. The last group becomes direction zero in (3), which is never requested because $`D_i(t)`$ cannot be zero. Give the points of the receiving group in the internal window the labels $`\lambda_i`$. Choose any last label set of the required size.

In either case assign the other directions occurring in (3) to distinct full groups using at most $`b^2+1`$ preassignments in total. In swapped coordinates a finite nonzero direction $`s`$ in (3) uses the form $`y+sx`$, proportional to $`H_{1/s}`$, and we may use this scaling as the group's label form. The states of (3) in the coordinates of §3 are the designated states. In the absence of an attachment no such directions or states are needed and the last labels are arbitrary.

Choose the $`v`$ common groups outside all preassignments and the $`w`$ specified groups. There are enough by the choice of $`h`$. Complete the directions by (5). The $`w`$ desired points might include one point of the receiving group with an assigned label. If the receiving group is full and occurs in that list, fix the desired point's label now, respecting any existing assignment or choosing a fresh label if necessary. Keep the remaining bijections to the physical points provisional. All windows and constructions of §3 can be specified on the labels alone.

Require the windows of (3) at the designated states and apply §3. We can now impose the $`w`$-window at a single ordinary state $`z_*`$ outside all the designated and auxiliary states. Indeed exclude the heights of the designated and auxiliary states and all of $`Y`$, at most $`b^2+U+L`$ exclusions. We may take $`a`$ larger than that bound. If one label of a full receiving group is prescribed, its form is independent of $`\pi`$, so at any remaining height there is a state selecting it. Otherwise any state there works. For each other group in the list, assign the label selected at $`z_*`$ to its specified point. This is consistent since the groups are distinct. Complete all point bijections. The ordinary seed there allows the $`w`$-window disjoint from its common one. These labellings do not change any calculation on the labels, and all assignments in the optional window are respected.

If present, perform the attachment operation of §2. Its net effect on the main paths is a transposition $`S`$ on two designated states with the internal circle inserted, by the same tracing as in §3. Otherwise put $`S=1`$. The ordinary auxiliary states for the extra circles are disjoint from the designated states, and exceptional insertion centers use only extra circles. Thus the arcs outside the common windows give routing $`TS`$ from common exits back to common entrances. Every other circle is included in these paths. This uses the fact that each main circle has at most one other active interval and each extra or internal circle has just one interval. In each family of operations paths progress through the interval in order and no interior cycles remain.

On the last 17 common boundaries realize a permutation $`P`$ as follows. If $`S=1`$, use the single cycle of §1. Otherwise use a primitive multiplier fixing one of the two points of $`S`$ and cycling the other $`a^2-1`$ states, padding with identities. Thus $`SP`$ is one cycle in either case. From common entrance to common exit we have $`PT`$, including the corrections. The return permutation is
```math
TS P T=T(SP)T^{-1}.
```
It has one cycle. Every cut satisfies (1), and the $`w`$-window at $`z_*`$ is untouched. This proves the local lemma.

## 5. A second transversal design

Let $`D=3^i5^j`$, with both exponents sufficiently large for the conditions below. Put $`m=aD`$. Take $`h`$ full groups of size $`m`$ and a last group of size $`r\le LD`$. Partition each into $`D`$ fibres, of size $`a`$ in a full group and of size at most $`L`$ (possibly zero) in the last group. Use a transversal design on the **fibre indices** with $`h+1`$ groups. Its states are in
```math
\mathbb F_{3^i}^2\times\mathbb F_{5^j}^2 .
```
Assign $`h+1`$ pairwise distinct directions in each factor. The two form values in a group select its fibre, including empty fibres. Thus there are $`D^2`$ states, each fibre index occurs $`D`$ times, and two indices in different groups determine their unique state. This follows in each factor from the two independent linear equations. Both fields are large enough for the directions and §1.

We may assign at most one internal circle to each state, provided its chosen simple $`u`$-window lies in a fibre selected by that state. Apply §4 to each state on its selected fibres with this attachment if assigned. We prescribe the same $`w`$ distinct full groups in the same order at every state, and use a fixed point in each full fibre whenever that fibre occurs in the list. All other labels and directions inside the local lemma are independent between states. The cross-group part of the combined multisets supplies each ordered pair of retained points in different groups exactly once, since the fibre indices determine the state and the local lemma supplies both orders at every lag. Any contributions of assigned circles are counted separately.

Use the first $`2k\cdot34`$ positions of the $`w`$-windows to join the state circles. In the first 17 boundaries cycle the first factor as in §1, simultaneously for every fixed second factor. In the next 17 cycle the second factor at just one fixed value of the first factor, acting identically elsewhere. Condition (1) holds in each case. Within a slice with the unchanged factor fixed, each column is a function of the corresponding direction in the varying factor, since the point in the fibre depends only on its fibre index and group. The second operation uses the same slice for all its boundaries. Its net action advances the second cycle once per full revolution of the first, hence the product has one cycle on the $`D^2`$ states. The last $`u`$ positions of each $`w`$-window survive, on distinct full groups. We have proved the following.

**Assembly lemma.** For any fixed $`L`$, take $`a`$ sufficiently large as in §3 and $`i,j`$ sufficiently large as above. With the indicated partitions and assignment of internal circles, we obtain one circle covering the cross-group pairs plus the lag multisets of all attached circles. It has a simple $`u`$-window on $`u`$ distinct full groups. In particular an empty assignment gives one circle for the cross-group pairs alone.

### Choice of sizes

For any fixed lower bounds on $`i,j`$ and any $`\rho>1`$, every sufficiently large interval $`[X,\rho X]`$ (that is, sufficiently large $`X`$) contains $`3^i5^j`$ with those bounds. For completeness, $`\theta=\log_3 5`$ is irrational by unique factorization. By pigeonholing the fractional parts of $`0,\theta,\ldots,M\theta`$, some positive multiple has distance $`\delta`$ to an integer with $`0<\delta\le1/M`$. Its multiples from 0 through $`\lfloor1/\delta\rfloor`$ give a finite set of residues modulo 1 with all circular gaps at most $`\delta`$, in one orientation or the other. Shift all the exponents of 5 by the prescribed lower bound on $`j`$. Choose $`M`$ with $`1/M<\log_3\rho`$. For large $`X`$, among these finitely many $`j`$ choose a residue at forward distance at most $`1/M`$ from $`\log_3 X`$ modulo 1. Then $`i=\lceil\log_3 X-j\theta\rceil`$ meets its lower bound and gives the claim.

Consequently for fixed $`a,h`$ and any fixed reals $`0<\alpha<\beta\le L`$, every sufficiently large $`n`$ has a splitting
```math
n=haD+r,\qquad \alpha D\le r\le\beta D,\qquad\text{(7)}
```
by taking $`D`$ in $`[n/(ha+\beta),n/(ha+\alpha)]`$. All $`h+1`$ group sizes tend to infinity with $`n`$.

## 6. Internal circles with windows in bounded parts

We first apply §5 **without attachments**, with $`L=1`$ and one fixed admissible $`a=a_0`$. Use (7) with $`\alpha=1/2,\ \beta=1`$. Fix an integer $`T_0>m_0`$ large enough that for every order at least $`T_0`$ this splitting works, each child group has size at least $`m_0`$, and the assembly lemma applies. The last group can be divided into $`D`$ fibres of size zero or one. Thus the cross pairs at any such split have a single covering circle with a simple $`u`$-window meeting $`u`$ distinct children once each.

We claim that at every order $`m'\ge m_0`$ there is a collection covering all unequal ordered pairs, with one chosen simple $`u`$-window on each circle and with a partition of the letters into parts satisfying
```math
 \text{part size}\le H:=uT_0,\qquad
 \text{each chosen window lies within one part},\qquad
 \#\text{singleton parts}\ge m'/T_0 .\qquad\text{(8)}
```
Here a window lies in a part when all its letters belong to that part. Different windows may use the same letters.

Recursively split orders at least $`T_0`$ in this way. All children are smaller, so the finite tree ends in leaves of sizes between $`m_0`$ and $`T_0-1`$. At each leaf use the PBD collection of §2. Reserve one letter of the leaf as a singleton. On every leaf circle choose a simple $`u`$-window avoiding that letter. This is possible by simplicity and (4). At each internal vertex include the single cross-pair circle. The resulting collection covers the required pairs because each pair belongs to one leaf or is first separated at a unique split.

Process the tree from the leaves up. For the window of each cross-pair circle choose one as yet unused leaf in each of its $`u`$ participating children, and make the letter there a nonreserved letter of that leaf. This is possible by relabelling the entire design of each child onto the corresponding group, as only one letter per participating child is specified. Mark those $`u`$ leaves used. Each subtree has at least one unused leaf remaining, by induction, since a split has $`h+1>u`$ children each with at least one available. The bijections preserve all earlier leaf choices. In the partition keep the reserved singletons separate, combine the nonsingleton remainders of the $`u`$ leaves used at each vertex into one part, and keep each unused leaf's remainder as a part. This proves (8), since the leaves number at least $`m'/T_0`$.

## 7. All sufficiently large orders

We now fix $`L=2H`$ and choose a new admissible $`a`$ for §4 with
```math
a>HT_0 .
```
This is possible by taking large extensions of $`J`$. Apply (7) with $`\alpha=H/2,\ \beta=H`$. For all sufficiently large $`n`$ the assembly lemma applies, each group size is at least $`m_0`$, and we can require
```math
D>(h+1)\max(a,L)^2 .\qquad\text{(9)}
```
Use (8) independently within every group.

In a full group pack the parts of size greater than one into $`D`$ fibres of capacity $`a`$, without splitting a part. Fill a fibre until the next such part will not fit, then start the next fibre. If a part remained after $`D`$ fibres, each would contain more than $`a-H`$ letters from nonsingleton parts. But there are at most $`aD-aD/T_0<D(a-H)`$ such letters. Thus all fit, and the singleton letters fill the remaining spaces exactly. In the last group pack all parts, including singletons, by the same sequential rule with capacity $`2H`$. A failure would require more than $`HD`$ letters, whereas $`r\le HD`$. Empty fibres are allowed there.

Each fibre now contains the chosen windows of at most $`\max(a,L)^2`$ internal circles. Indeed their first two letters form distinct ordered pairs by lag-one coverage **within that group**. For each such circle we need a distinct outer state in §5 selecting its fibre.

For any subset of the internal circles let $`f`$ be the number of different fibres containing their chosen windows, counting fibres in different groups separately. The size of the subset is at most $`f\max(a,L)^2`$. Each such fibre is incident with $`D`$ states and each state with at most $`h+1`$ of the fibres. The subset therefore has at least $`fD/(h+1)`$ candidate states, sufficient by (9). Hall's marriage theorem gives an injective assignment. This argument uses only the incidence counts, even when many windows in a fibre overlap.

Apply the assembly lemma with this assignment. Each internal circle is included once, and every cross-group ordered pair is covered once at every lag. Since the internal collections supply exactly the unequal ordered pairs within groups, the final lag lists cover all unequal ordered pairs once each and contain no equal pairs. There is one circle, of length $`n(n-1)`$ by the count at lag one.

All parameters were chosen in the order $`k`$, $`b`$, $`K`$, $`m_0`$, $`h`$, $`a_0`$, $`T_0`$, $`H`$, $`L=2H`$, $`a`$, then the lower bounds on $`i`$, $`j`$ and $`D`$, and finally $`n`$. Each depends only on earlier ones. The field exponents in §5 have only constant lower bounds, and (7) and (9) hold for every sufficiently large $`n`$. Thus $`N(k)`$ is finite. $`\square`$

