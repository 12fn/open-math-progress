# Proof: three distances at every order from 1,700,000

**Theorem.** For every integer $`n\ge1\,700\,000`$ there is one circular word of length $`n(n-1)`$ on $`n`$ letters such that for each $`d=1,2,3`$ the list
```math
(s_i,s_{i+d})\qquad(i\bmod n(n-1))
```
contains every ordered pair of different letters exactly once. In particular it contains no equal pair.

This is the directed problem without self-pairs of [Aldred, Bailey, McKay and Wanless](https://doi.org/10.1093/biomet/asu036). The number 1,700,000 is what this argument gives. It is not the true threshold: a [later proof](../three-distances-from-408/proof.md) gives every order from 408.

**What is on paper and what is computed.** The argument is on paper, but it uses finite computations: the listed words of orders 17 to 33, one permutation table for the field of order 25, the join permutations of 67 field orders, and a table of bounds together with the range $`1\,700\,000\le n\le8\,000\,000`$ in §6. They are listed in §8 with the programs that repeat them. One fact is taken from the [earlier page](../three-distance-circular-designs/README.md): its multiplication lemma, which gives circles at all odd multiples of 243.

### Plan

Partition the alphabet into 26 groups, of which 24 or 25 have the same size $`25D`$. The pairs between groups can be covered by many small circles from a transversal design. We can join these by permuting the continuations at selected cuts. The delicate part is bringing in the circles that cover the pairs *within* groups. In a single transversal block we cannot even find two letters from one group. Instead, **24 different blocks together provide the partners for one cut inside a group**. We give the switch explicitly, including the order in which the 24 cuts are met. Each attachment is completed inside its own collection of blocks before the final join.

## 1. Ingredients and cutting rule

Say that a circle or collection *covers* a set of ordered pairs if at each of the three lags the multiset of pairs, taken over all its circles, is exactly that set with multiplicity one. An ordinary circle covers all unequal pairs of its alphabet. A window in this proof consists of six consecutive letters. We call it distinct if the six letters are different.

We use the following inputs, with the window observations made here.

* Ordinary circles exist for orders 17 through 33. Use the [listed rows](checks/rows.txt), which are those of the [earlier page](../three-distance-circular-designs/README.md). At order $`v`$, put $`h=v-1`$ and write the row as $`c_0,\ldots,c_{h-1}`$. Concatenate $`(h,c_0+j,\ldots,c_{h-1}+j)`$ for $`0\le j<h`$, reducing the last $`h`$ entries modulo $`h`$. Call the resulting circular word $`B_v`$. The checker counts all pairs directly. Developing a short row in this way is Proposition 1 of Aldred, Bailey, McKay and Wanless, and the order 17 example is theirs. Three more facts are checked for every such $`v`$. The first six letters of $`B_v`$ are different. The six letters starting at position $`v`$ are also different. They are the first six under translation by one on the finite letters, and the two windows can be cut separately. Finally $`B_v`$ has two disjoint windows whose twelve letters are all different.
* Every odd multiple of 243 admits an ordinary circle with a distinct window. For existence we use the multiplication lemma and its iteration in the [earlier proof](../three-distance-circular-designs/proof.md). There a *strong* circle is one that contains all ordered pairs once at each distance, the equal pairs included. Here is why its outputs have the extra property. The [starting strong circle](checks/strong.txt) of order 27 has 65 disjoint distinct windows just counting starts $`0,6,12,\ldots`$ without wraparound. Suppose the strong input has at least five disjoint distinct windows. At most four are broken by the four cuts of that lemma. A surviving window lifts to distinct letters because it already has distinct low letters. In the strong output it occurs disjointly in each of the $`(qb)^2`$ copies, where $`q=9`$ or 27 and $`b\ge1`$. In the ordinary output the common part is present throughout, and there are $`(qb)^2-qb`$ traversals using the strong path from triple 4 through the next triple 0. A surviving window has six letters, so it does not fit inside one of the triples 1, 2 and 3. It lies on that path, and so it occurs in the ordinary output too. This proves the assertion by induction, since the iteration has at least one multiplication.

**Cutting rule.** At each cut write the surrounding window as
```math
L_0,L_1,L_2\mid R_0,R_1,R_2 .
```
Distinct cuts on the same circle must be at least three steps apart cyclically. Each circle involved has length greater than six. Index cuts by $`i`$. For a permutation $`P`$ replace the successor at cut $`i`$ by the beginning of the right side of cut $`P(i)`$. This operation reorders intact segments and preserves the pair counts if for every $`0\le b\le a\le2`$
```math
[(L_a(i),R_b(P(i)))]_i=[(L_a(i),R_b(i))]_i\qquad\text{(1)}
```
as multisets. Indeed a pair at distance at most three crosses at most one cut, including after the change since every segment has length at least three. The distance across the cut is $`3+b-a`$. All other pairs stay in their segments. If $`S`$ maps each cut to the next cut on its original circle, the new successor on cut indices is $`S\circ P`$, since one follows the segment starting just after $`P(i)`$. Its cycles correspond exactly to the new circles among those cut. In particular with one cut per circle a cyclic permutation of all cuts joins them all.

## 2. Joining the transversal blocks

A transversal design with $`b`$ groups of size $`u`$ consists of blocks selecting one point per group so that any two points in different groups belong together to exactly one block. It has $`u^2`$ blocks, and each point is in $`u`$ of them, by pairing with another group. One may delete points and restrict all blocks. Every surviving pair from different groups is still covered in exactly one block.

In a field of order $`q`$ use group directions $`s\in\mathbb F_q\cup\{\infty\}`$ and states $`k=(x,y)\in\mathbb F_q^2`$. In direction $`s`$ select the point with label
```math
H_s(k)=x+sy,\qquad H_\infty(k)=y.
```
Two different directions determine the state uniquely by linear equations, so this is a transversal design with group size $`q`$ and up to $`q+1`$ groups.

Let $`d_0,\dots,d_5\in\mathbb F_q`$ be different directions. We want a permutation $`P`$ of $`\mathbb F_q^2`$ that is one cycle of length $`q^2`$ and for which
```math
k\longmapsto\bigl(H_{d_a}(k),\,H_{d_{3+b}}(Pk)\bigr)\quad\text{is bijective for all }0\le b\le a\le 2.\qquad\text{(2)}
```
### The table for the field of order 25

Write $`\mathbb F_{25}=\mathbb F_5[T]/(T^2-2)`$, coding $`u+vT`$ as $`u+5v`$ with digits between 0 and 4. Here 2 is a nonsquare modulo 5. A state has code $`x+25y`$ using the integer codes. The file [p25.txt](checks/p25.txt) gives the six directions, with codes $`0,1,2,3,4,5`$, followed by the images of the states in code order. The resulting permutation $`P_{25}`$ is one cycle of length 625 and satisfies (2).

These are finite assertions. Check that the image list is a permutation, traverse from zero and require 625 different states and a return to zero. For each of the six maps mark its outputs over all states and require the full square.

### More fields

Now let $`q\ge7`$ be an odd prime power. Put $`u=(d_2-d_1)H_{d_0}`$ and $`v=(d_1-d_0)H_{d_2}`$. Then $`u+v=(d_2-d_0)H_{d_1}`$. In the same way put $`U=(d_5-d_4)H_{d_3}`$ and $`V=(d_4-d_3)H_{d_5}`$, so $`U+V=(d_5-d_3)H_{d_4}`$. Define $`P`$ by
```math
U=\alpha u+\beta v+c_1,\qquad V=\gamma u+h(v)+c_2,\qquad h(v)=\delta v+\begin{cases}av&v\text{ a square}\\ bv&v\text{ a nonsquare,}\end{cases}
```
with $`\delta=\alpha+\gamma-\beta`$.

**Lemma 1.** Suppose $`\alpha,\beta,\gamma\ne0`$, $`\alpha\ne\beta`$, $`\alpha+\gamma\ne0`$, and $`ab`$ is a nonzero square. Put $`\kappa=\delta-\gamma\beta/\alpha`$ and suppose $`(a+\kappa)(b+\kappa)`$ is a nonzero square. Then $`P`$ is a permutation and (2) holds.

*Proof.* If $`a'b'`$ is a nonzero square, the map $`v\mapsto a'v`$ on squares and $`b'v`$ on nonsquares is a permutation, because it either preserves or exchanges the two classes. Eliminating $`u`$ gives $`V=\gamma\alpha^{-1}(U-c_1)+c_2+h(v)-\gamma\beta\alpha^{-1}v`$. For fixed $`U`$ the last two terms are such a map with constants $`a+\kappa`$, $`b+\kappa`$, so $`P`$ is a permutation. The six cases of (2) are as follows. In each, fix the left form and see that the right one runs through the field.

* $`(u,U)`$ needs $`\beta\ne0`$.
* $`(u+v,U)`$ needs $`\alpha\ne\beta`$.
* $`(v,U)`$ needs $`\alpha\ne0`$.
* $`(u+v,U+V)`$: for fixed $`w=u+v`$, $`U+V`$ is a constant plus $`h(v)-\delta v`$, a permutation since $`ab`$ is a nonzero square.
* $`(v,U+V)`$ needs $`\alpha+\gamma\ne0`$.
* $`(v,V)`$ needs $`\gamma\ne0`$. $`\square`$

Whether $`P`$ is a single cycle is a finite test. [params.txt](checks/params.txt) lists parameters for 71 orders. The checker builds each $`P`$, follows it through all $`q^2`$ states, and also tests the six maps in (2) directly. All pass. Let $`Q`$ be the set of the 67 orders that are at least 17:

17, 19, 23, 25, 27, 29, 31, 37, 41, 43, 47, 49, 53, 59, 61, 67, 71, 73, 79, 81, 83, 89, 97, 101, 103, 107, 109, 113, 121, 125, 127, 131, 137, 139, 149, 151, 157, 163, 167, 169, 173, 179, 181, 191, 193, 197, 199, 211, 223, 227, 229, 233, 239, 241, 243, 257, 269, 271, 281, 283, 293, 307, 311, 331, 359, 373, 379.

The row for order 25 in that file uses another description of the field and other directions than $`P_{25}`$. The two permutations must not be mixed. $`P_{25}`$ is used in §3 and for the fast blocks of §5. The file is used for everything else.

**Products.** Let $`\mathcal U`$ be the set of products of one or more elements of $`Q`$, repetition allowed. For $`t=q_1\cdots q_s`$ use states and labels that are tuples, one entry per factor. In factor $`i`$ assign different directions of $`\mathbb F_{q_i}\cup\{\infty\}`$ to different groups. This gives a transversal design with group size $`t`$ and up to $`\min_i(q_i+1)`$ groups. Let $`N(t)`$ be the largest value of this minimum over all ways of writing $`t`$ as such a product. Give the six specified groups the directions $`d_0,\dots,d_5`$ of each factor. No relation between the factors is needed. For each $`t`$ fix one factorization that attains $`N(t)`$ and use only that one.

**The counter.** In each factor order the states by the cycle of its $`P`$ beginning at zero. Advance one step in the first factor and carry to the next whenever a factor returns to zero, with wraparound of the whole counter. Call this permutation $`P`$ again. In cycle ranks this is addition of one modulo $`t^2`$ in mixed radix, hence one cycle. It also satisfies (2) for tuples. Indeed, for a fixed pair of directions in (2), recover the original state factor by factor from the two output labels. At each factor it is already known whether there is a carry. If the factor was advanced use (2) there, otherwise use the two different directions on an unchanged state. This gives a bijection for the full pair of labels.

**Transversal join.** Keep all points in the six specified groups, and restrict other groups as desired provided each block has size 17 through 33. In each block put a copy of $`B_v`$ of its surviving size $`v`$, relabelled so that a distinct window lists the points of the six specified groups in order. This collection covers exactly the pairs between groups, since the blocks partition the unordered cross pairs and each word gives both orientations at every lag. Cut in the middle of each specified window. On the left and right the group names at each position are fixed across blocks. For each cross comparison, before the change we see all combinations of the two labels once by the transversal property. After routing by $`P`$ we see all once by (2). The cutting rule gives a single circle with the same coverage.

This works for group size 25 with $`P_{25}`$ and up to 26 groups, and for every group size $`t\in\mathcal U`$ with 17 to $`\min(33,N(t))`$ groups. We can also use the argument when the individual circles already contain extra segments or letters. It needs one specified window per state with those exact six points in order. All other pairs are preserved in aggregate.

## 3. One attachment in a design of group size 25

Here all 26 groups of 25 are present. Call directions $`0,1,\ldots,5`$ the six fast directions and make the transversal join with $`P_{25}`$. We give an additional operation. Suppose another circle has a distinct window on the group at infinity, in the order of labels
```math
\Lambda=(1,4,12,13,17,18).
```
The circle may have other letters outside these 26 groups. We can attach it to the transversal circle, preserving their combined coverage and leaving a second prescribed window in block $`(0,0)`$ intact. That second window can list any six different directions disjoint from the fast directions.

All arithmetic below is in $`\mathbb F_{25}`$ with the preceding codes. For each $`t\ne0`$ use the block and direction list
```math
          k_t=(t^{-1},t^4),\qquad
          D_t=\big((\lambda t-t^5)^{-1}:\lambda\in\Lambda\big),\qquad\text{(3)}
```
where the inverse of zero as a direction denotes infinity. These are 24 different nonzero blocks. In each, request a distinct window with the six points in directions $`D_t`$, in that order, disjoint in positions from the window for the transversal join. In block zero request the second prescribed window, also disjoint from the fast window. All these requests are possible on $`B_{26}`$, by the finite test described next and, for block zero, by the two windows of $`B_{26}`$ with twelve different letters.

Here are details of the finite window test. For a requested list $`D`$, look at all rotations of $`B_v`$ by $`i=0,\ldots,v-1`$, and in each look at the first six positions and the six starting at $`j=6,\ldots,v(v-1)-6`$, indexing from zero. Require the equality pattern of the twelve entries to be exactly that of the concatenation $`(0,1,2,3,4,5,D)`$. That is, two entries agree if and only if the corresponding requests agree. The resulting partial bijection extends to a relabelling. This test passes for each $`D_t`$ at $`v=26`$. The disjoint windows survive the fast join without any change in their six letters.

Cut the joined transversal circle at the middles of the 24 windows from (3) and cut the additional circle at the middle of its specified window, calling the latter cut 0. The windows occupy disjoint positions. The permutation on the 25 cuts is
```math
Q(u+vT)=u+(4+2T)v+(3+4T)\qquad(u,v\in\mathbb F_5).
```
Its linear part has determinant 2. The two constants multiplying $`v`$ and added at the end have codes 14 and 23.

**Why these points work.** In column $`\lambda`$ of (3), write $`d=\lambda t-t^5`$. For $`d\ne0`$ the point is $`(1/d,\lambda/d)`$ since $`1/t+t^4/d=\lambda/d`$. When $`d=0`$ the point is $`(\infty,\lambda)`$, also the convention at cut 0. Thus each letter is a function of a linear form over $`\mathbb F_5`$, as fifth power is linear over that field. The six $`\lambda`$'s are the distinct fourth powers of nonzero elements (equivalently the six solutions of $`\lambda^6=1`$ by cyclicity, checked by squaring and cubing the displayed values), so each form has a one-dimensional kernel and any two kernels differ. Before the switch each pair of columns runs through a product of two five-letter sets. For completeness the finite check below verifies the required preservation on the actual letters, including the cases at infinity.

For $`t\ne0`$, form the six entries $`A[t,j]=(s,H_s(k_t))`$ with $`s=D_t[j]`$. Put $`A[0,j]=(\infty,\Lambda[j])`$. For each $`0\le b\le a\le2`$ the following two lists agree after sorting, and each has 25 distinct entries.
```math
 [(A[t,a], A[t,3+b]) : t\in\mathbb F_{25}],\qquad
 [(A[t,a], A[Q(t),3+b]) : t\in\mathbb F_{25}].
```
This is a finite check, repeated by the program. It proves (1).

**Connectivity.** The segment of each block after the fast join runs from just after its fast cut to just before the same cut, so the order of the other cuts is read from the cycle of $`P_{25}`$. Starting the block order at zero, retain the states $`k_t`$ and replace each by $`t`$. This gives the nontrivial cycle of $`S`$ as
```
17 21 11 14 23 1 2 8 16 22 18 5 12 15 3 6 4 24 19 10 9 13 7 20
```
and $`S(0)=0`$. The orbit of $`S\circ Q`$ is
```
0 1 19 24 7 13 10 22 14 3 11 21 9 4 18 6 16 2 17 8 12 5 20 23 15
```
and returns to zero. This proves the attachment claim by the cutting rule. The second prescribed window lies in an uncut portion of block zero.

## 4. Collections

A **collection** on $`v`$ letters is a finite family of circular words such that, for each $`d=1,2,3`$, the multiset of ordered pairs at forward distance $`d`$ over all the words is exactly the set of ordered pairs of different letters, each with multiplicity one. In particular there are no equal pairs at these distances. Each circle must also have a chosen window of six different letters, and the chosen windows of different circles must have no letter in common. Write $`C(v)`$ for the least number of circles in a collection, and $`C(v)=\infty`$ if there is none. Clearly $`C(0)=C(1)=0`$. By §1, $`C(v)=1`$ for $`17\le v\le33`$ and for every odd multiple of 243.

**Lemma 2.** Let $`t\in\mathcal U`$ and $`v=at+g_1+\dots+g_e`$, where $`a\ge17`$, $`0\le g_i\le t`$ and $`a+e\le\min(33,N(t))`$. Then
```math
C(v)\le1+a\,C(t)+\sum_i C(g_i).
```
All collections obtained by starting from the values above and using this lemma repeatedly satisfy $`6C+1\le v`$ for $`v\ge17`$, where $`C`$ is their number of circles.

*Proof.* If a required minimum is infinite the inequality is automatic. Otherwise take minimizing collections, or take the given input collections when bounding the size of a constructed collection. Use the transversal design with $`a`$ full groups and the $`e`$ indicated restrictions. Each block retains $`w`$ points with $`17\le a\le w\le a+e\le33`$. Put $`B_w`$ on it, assigning the first six letters in order to the points of six fixed full groups.

In one block also assign **every letter of the window starting at $`w`$ to a full group**. Respect any assignments already made. The union of the two windows has at most twelve distinct letters and there are at least seventeen full groups. Complete the bijection arbitrarily. Join using the first windows. The second window is disjoint in positions from the first and stays intact. Its six letters belong to different full groups because the block is transversal. Choose it for the joined circle.

In any group of size $`g`$ with $`b`$ input circles, disjointness gives $`6b\le g`$. In a full group $`g=t`$ is odd, so $`6b\le t-1`$. Rename the internal letters of each full group by a single bijection making the chosen windows avoid the one reserved point if present. No other group has a reserved point. Together the joined circle and the input circles give the asserted bound, since they supply the between-group and within-group pairs respectively.

If $`B`$ is the resulting number of circles, $`6B+1\le7+v-a\le v-10`$. The stated starting collections of order at least 17 also satisfy the required bound. $`\square`$

## 5. Assembly

**Lemma 3.** Let $`D\in\mathcal U`$ with $`N(D)\ge26`$, and put $`m=25D`$, $`c=C(m)<\infty`$.

(a) Let $`0\le r\le m`$ and $`k=\lfloor r/25\rfloor`$. If $`C(r)\le k`$ and $`k(D-c+1)\ge 25c+C(r)`$, there is a single circle at order $`n=25m+r`$.

(b) Let $`0\le r_1,r_2\le m`$ and $`k_i=\lfloor r_i/25\rfloor`$, $`c_i=C(r_i)\le k_i`$. Put $`A=24c+c_1+c_2`$. If
```math
k_1k_2\ge A+(c-1)\min(k_1,k_2)\quad\text{and}\quad k_1k_2\ge A+\max(0,c_2-1)\,k_1,
```
there is a single circle at order $`n=24m+r_1+r_2`$.

The same holds with $`C(\cdot)`$ replaced by any upper bounds that come from actual collections.

*Proof.* Use 26 groups, of which 25 or 24 are full (size $`m`$) and the others are cut down. View each group as $`D`$ fibres of 25 points. In a group of size $`r`$ keep $`k`$ complete fibres. If $`r-25k>0`$, then $`k<D`$ and we keep $`r-25k`$ points of one further fibre. Delete all other points. Use the design of group size $`D`$ on the fibres (slow blocks). Six full groups are the specified ones for the slow join. Inside every slow block use the design of group size 25 with 26 groups (fast blocks). Two points from different groups determine first their slow block and then their fast block in that slow block. So the fast directions can be assigned afresh in each slow block. The labels of the points in the fibres stay fixed.

*Choosing slow blocks for the attachments.* Put a collection on each group. Its circles must be attached one by one, each in its own slow block. We need the chosen blocks to be different, to have all 26 fibres complete, and, for circles belonging to the same group, to have different fibres in that group. Call a slow block *good* if its fibres in the cut-down groups are complete.

In case (a) there are $`kD`$ good blocks. First treat the cut-down group. It has $`C(r)\le k`$ circles, so give them different complete fibres and any block through each. Next treat the full groups in turn. When a circle of a full group is treated, at most $`25c+C(r)-1`$ blocks have been used. At most $`c-1`$ fibres of this group are excluded, and each of these lies in exactly $`k`$ good blocks, one for each complete fibre of the cut-down group. Since $`kD>25c+C(r)-1+(c-1)k`$, a good block remains.

In case (b) there are $`k_1k_2`$ good blocks. Any two fibres of different groups lie in exactly one slow block. Treat group 1 first. It has $`c_1\le k_1`$ circles. Give them different complete fibres, and give each a good block through its fibre. Then treat group 2. Each excluded fibre lies in $`k_1`$ good blocks, so the second inequality leaves a good block. Here $`c_2=0`$ needs nothing. Then treat the full groups. Each excluded fibre lies in at most $`\min(k_1,k_2)`$ good blocks, so the first inequality leaves one.

*Placing the windows.* For each attachment, name the six letters of the chosen window, in order, by the points with fast labels $`\Lambda=(1,4,12,13,17,18)`$ of its fibre. Different circles in the same group have windows with no common letter, and they use different fibres. So these requests fit together and extend to a bijection of the letters of each group with its points.

A chosen window guarantees length at least six. If an internal circle has length exactly six, it has just one cut in this operation. Its single segment has length six, so a walk of at most three steps still crosses at most one cut before and after routing. The same six comparisons and the same successor on cuts apply, with this cut fixed by the old successor.

*Fast blocks.* In a slow block with an attachment all fibres are complete. Give the group that owns the circle direction infinity. In the other slow blocks give direction infinity to any group outside the six specified slow groups. Give fast directions $`0,\dots,5`$ to six full groups that are not specified slow groups and do not have direction infinity. At least $`24-6-1=17`$ groups are available. Fast blocks have 24, 25 or 26 points. Use the field codes of §2 and the permutation $`P_{25}`$ from `p25.txt` for every fast join. Before this join prepare the block-zero windows described next and, in a slow block with an attachment, the 24 marked windows with the equality patterns of §3. Make the fast join before applying the attachment switch. In fast block $`(0,0)`$ use the two disjoint windows of $`B_v`$ with twelve different letters. One lists the six fast groups and is cut. The other lists the six specified slow groups, in order, and is kept. The two sets of groups are disjoint, so this is possible. If there is an attachment, all fast blocks have 26 points, and §3 attaches the circle and leaves the window in block $`(0,0)`$ uncut.

*Last join.* Now there is one circle per slow block. Its retained window lists the six specified slow groups, with the fibre labels of that slow block and fast label 0. The join permutation for $`D`$ makes all of them into one circle by §2. In every comparison across these cuts the fast labels are both zero, since $`H_s(0,0)=0`$ for every direction, and the two fibre labels run through all combinations once before and after the join. Thus (1) holds on the actual letters. Every two points that were kept, in different groups, lie together in exactly one slow block and there in exactly one fast block. Every pair inside a group is in its collection. So each ordered pair of different letters occurs exactly once at each distance. All switches preserve these multisets on the actual letters. There are no equal pairs, so counting positions at distance one gives length $`n(n-1)`$. $`\square`$

## 6. All orders from 1,700,000

The following finite computations use integer arithmetic only.

1. Compute membership in $`\mathcal U`$ and $`N(t)`$ for $`t\le\lfloor4\,000\,000/17\rfloor`$, and collection bounds through 4,000,000, using the seeds and Lemma 2. For $`t\le1500`$ allow all permitted extra groups after 17 full groups. For larger $`t`$ allow full groups and at most one remainder. The last missing bound is at 73,405 and $`100(\bar C(v)+1)\le v`$ throughout $`73\,406\le v\le4\,000\,000`$.
2. Verify a witness to Lemma 3 for every integer from 1,700,000 to 8,000,000 inclusive.
3. Put $`\mathcal V=\{q_1\cdots q_s:s\ge1,\ q_i\in Q,\ q_i\ge25\text{ for every }i\}`$. Starting at 12,000 the first member is 12,013, which is at most $`1.03\cdot12\,000`$. Through the first member at or above 300,000, each successive ratio is at most $`103/100`$. The exact maximum is $`13031/12947<10065/10000`$.

**Every interval $`[Y,1.03Y]`$ with $`Y\ge12\,000`$ meets $`\mathcal V`$.** Divide $`Y`$ by a power of 25 to land in $`[12\,000,300\,000)`$. Take the element of $`\mathcal V`$ found there and multiply back. The set $`\mathcal V`$ is closed under multiplication by 25. Every element $`t`$ of $`\mathcal V`$ has $`N(t)\ge26`$.

**The bound $`C(v)\le v/100-1`$ holds for all $`v\ge73\,406`$.** Let $`v>4\,000\,000`$ and suppose it holds for smaller values from 73,406 on. Since
```math
\frac{(v-73\,406)/17}{v/18}\ge1.03,
```
there is $`t\in\mathcal V`$ with $`v/18\le t\le(v-73\,406)/17`$. Put $`r=v-17t`$, so $`73\,406\le r\le t`$. Also $`t>222\,222`$. Lemma 2 with 17 full groups and one more group, 18 in all, gives
```math
C(v)\le1+17\Bigl(\frac t{100}-1\Bigr)+\frac r{100}-1=\frac v{100}-17 .
```
**All $`n>8\,000\,000`$.** Since $`\dfrac{(n-73\,406)/625}{n/650}\ge1.03`$, there is $`D\in\mathcal V`$ with $`n/650\le D\le(n-73\,406)/625`$. Put $`r=n-625D`$, so $`73\,406\le r\le25D`$, and $`k=\lfloor r/25\rfloor\ge2936`$. Then $`c=C(25D)\le D/4-1`$ and $`C(r)\le r/100-1\le k`$. Moreover
```math
k(D-c+1)\ge2936\cdot\tfrac34D>\tfrac{25}4D+\tfrac14D\ge25c+C(r).
```
Here the last step uses $`C(r)\le r/100-1\le D/4`$. Lemma 3(a) applies. Together with item 2 this proves the theorem. $`\square`$

## 7. Remarks

* **Below the threshold.** With these collection bounds the largest order missed by the tests of Lemma 3 is 1,697,375. They also cover every order from 1,168,537 to 1,560,650. Together with the odd multiples of 243 they cover 1,131,507 of the orders from 34 to 1,699,999. The first search for this statement tried the two cut-down groups in one order only. An independent check allowing both orders confirms it. A miss concerns the tests with these bounds only.
* **Two complete examples.** The program `checks/referee/circle.cpp` builds whole circles by this method, with literal cuts, at the orders $`17\,443=24\cdot675+606+637`$ and $`17\,540=25\cdot675+665`$. Their lengths are 304,240,806 and 307,634,060. It reads every position and finds every ordered pair of different letters exactly once at each distance. There the slow blocks are chosen by an explicit rule rather than by the counting in Lemma 3.
* **Open.** Nothing here says that smaller orders fail.

## 8. The finite inputs and their checks

| Input | Used in | Program |
|---|---|---|
| Rows of orders 17 to 33 and their windows | §1 | `checks/three_distances.py` |
| 65 disjoint distinct windows in the strong circle of order 27 | §1 | `checks/three_distances.py` |
| The table `p25.txt` and property (2) | §2 | `checks/three_distances.py` |
| 24 window patterns, six pair lists, order of the cuts | §3 | `checks/three_distances.py` |
| 71 parameter lists for Lemma 1 | §2 | `checks/join_parameters.py`, and separately `checks/referee/joins.cpp` |
| Bounds up to 4,000,000 and the range to 8,000,000 | §6 | `checks/referee/ranges.cpp` |
| The set $`\mathcal V`$ and its ratios | §6 | `checks/join_parameters.py`, and separately `checks/referee/ranges.cpp` |

A small part of this (the table for order 25 and the finite data of §3) is also checked in Lean, see [lean/README.md](lean/README.md). The theorem itself is not checked by Lean.
