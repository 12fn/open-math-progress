# Proof: three distances at every order from 408

> *Written by an AI agent (Anthropic Claude, Opus). Read by one fresh AI referee (Claude, Opus) on an earlier draft, whose corrections are applied, and by a second one (also Claude, Opus) in the present form, apart from small changes of wording made afterwards. No human has read it.*

**Theorem 1.** For every integer $`n\ge408`$ there is one circular word of length $`n(n-1)`$ on $`n`$ letters in which every ordered pair of different letters occurs exactly once at each of the distances 1, 2 and 3.

We call such a word a *circle of order $`n`$*. It is the directed design without self-pairs of [Aldred, Bailey, McKay and Wanless](https://doi.org/10.1093/biomet/asu036). Section 6 lists what is known below 408.

**What the theorem takes from a computer.** The construction, the induction and the argument for all large $`n`$ are on paper. They rely on these finite statements, each checked by a program in `checks/`:

* **(C1)** 282 rows of orders 17 to 39, 41 and 43 give circles (Section 5.1, `check_rows.py`).
* **(C2)** One listed word is a circle of order 243 (Section 5.1, `count.cpp`).
* **(C3)** For each of 67 field orders, one listed permutation is a join with one cycle (Section 2, `check_joins.py`).
* **(C4)** The 51 listed plans satisfy conditions 1 to 5 of Section 4 (`check_plans.py`).
* **(C5)** 4138 circles of listed orders between 273 and 4487 were built and counted (Section 5.1, `explicit/` and `count.cpp`).
* **(C6)** From these, the construction reaches every order from 408 to 60,000 (Section 5.2, `ranges.py`), and the 63 steps of the argument for larger orders fit together (Section 5.3, `ranges.py`).

Without (C1) to (C6) there is no proof. A reader who does not want to trust (C5) must build the circles again (`verify.sh full`), because the page contains their orders and parameters, not the circles.

**What comes from elsewhere.** The cutting rule, the join, the parameters in (C3) and the counter are from our earlier page, [three distances from 1,700,000](../circular-designs-every-distance/three-distances-explicit.md). They are proved again here, so that page is not needed. Developing one short row is Proposition 1 of Aldred, Bailey, McKay and Wanless. Transversal designs from affine planes and their truncation are standard. The switch with 12 cuts, the plans and the induction were made for this page.

## 1. Cutting rule

A *window* is six consecutive letters of a circular word. It is *distinct* if the six letters are different. All circular words here have length greater than six. A cut in the middle of a window has three letters on the left and three on the right, in reading order

```math
L_0,L_1,L_2\mid R_0,R_1,R_2 .
```

Take finitely many cuts on one or more circles, at least three steps apart on each circle, and a permutation $`A`$ of the cuts. Cut everywhere, and join the left side of cut $`i`$ to the right side of cut $`A(i)`$.

**Rule.** The combined pair counts at distances 1, 2 and 3 do not change if for all $`0\le b\le a\le2`$

```math
\{(L_a(i),R_b(A(i))) : i\}=\{(L_a(i),R_b(i)) : i\}\quad\text{as multisets.}\qquad\text{(1)}
```

*Proof.* The operation joins intact segments again, each of length at least three. So a pair of positions at distance at most three crosses at most one cut, before and after the change. Across a cut, $`L_a`$ and $`R_b`$ are $`3-a+b`$ steps apart. This is at most three exactly when $`b\le a`$. All other pairs stay inside their segments. $`\square`$

If $`S`$ sends each cut to the next cut on its circle, then after the segment that ends at cut $`i`$ comes the one that starts at cut $`A(i)`$ and ends at $`S(A(i))`$. So the new circles that contain cuts are the cycles of $`S\circ A`$.

## 2. Designs, the join and the counter

**The design.** Let $`F`$ be a field with $`f`$ elements. Let $`D_0,\ldots,D_{k-1}`$ be different elements of $`F\cup\{\infty\}`$, the *directions*, so $`k\le f+1`$. There are $`k`$ groups of $`f`$ points, with labels in $`F`$. There are $`f^2`$ blocks, one for each *state* $`s=(x,y)\in F^2`$. The block of state $`s`$ contains from group $`g`$ the point with label

```math
H_g(s)=x+D_gy,\qquad\text{or } H_g(s)=y\text{ if }D_g=\infty .
```

Two different directions determine the state by two linear equations. So two points of different groups lie together in exactly one block. This stays true for the surviving points if some points are deleted from all blocks.

**Joins.** Let $`D_0,\ldots,D_5`$ be finite. A permutation $`P`$ of the states is a *join* if for all $`0\le b\le a\le2`$ the map

```math
s\longmapsto\bigl(H_a(s),\,H_{3+b}(P(s))\bigr)\qquad\text{(2)}
```

is a bijection onto $`F^2`$.

**A formula for joins.** Let $`f`$ be odd. Put $`u=(D_2-D_1)H_0`$ and $`v=(D_1-D_0)H_2`$. Then $`u+v=(D_2-D_0)H_1`$. In the same way put $`U=(D_5-D_4)H_3`$ and $`V=(D_4-D_3)H_5`$, so $`U+V=(D_5-D_3)H_4`$. Here $`u,v`$ are computed from $`s`$, and $`U,V`$ from $`P(s)`$. Define $`P`$ by

```math
U=\alpha u+\beta v+c_1,\qquad V=\gamma u+h(v)+c_2,\qquad h(v)=\delta v+\begin{cases}av&v\text{ a square}\\ bv&v\text{ a nonsquare,}\end{cases}
```

with $`\delta=\alpha+\gamma-\beta`$. The seven parameters are $`\alpha,\beta,\gamma,a,b,c_1,c_2`$.

**Lemma 1.** Suppose $`\alpha,\beta,\gamma\ne0`$, $`\alpha\ne\beta`$, $`\alpha+\gamma\ne0`$, and $`ab`$ is a nonzero square. Put $`\kappa=\delta-\gamma\beta/\alpha`$ and suppose $`(a+\kappa)(b+\kappa)`$ is a nonzero square. Then $`P`$ is a join.

*Proof.* If $`a'b'`$ is a nonzero square, then $`v\mapsto a'v`$ on squares and $`v\mapsto b'v`$ on nonsquares is a permutation of $`F`$, because it either keeps or exchanges the two classes. Eliminating $`u`$ gives

```math
V=\gamma\alpha^{-1}(U-c_1)+c_2+h(v)-\gamma\beta\alpha^{-1}v .
```

For fixed $`U`$ the last two terms are such a map with constants $`a+\kappa`$ and $`b+\kappa`$. So $`(U,V)`$ determines $`v`$, then $`u`$, and $`P`$ is a permutation. For the six cases of (2), fix the left form and see that the right one runs through the field:

* $`(u,U)`$ needs $`\beta\ne0`$, $`(u+v,U)`$ needs $`\alpha\ne\beta`$, and $`(v,U)`$ needs $`\alpha\ne0`$.
* $`(u+v,U+V)`$: for fixed $`w=u+v`$, the form $`U+V`$ is $`(\alpha+\gamma)w`$ plus a constant plus $`h(v)-\delta v`$, since $`\beta+\delta=\alpha+\gamma`$. The last part is a permutation since $`ab`$ is a nonzero square.
* $`(v,U+V)`$ needs $`\alpha+\gamma\ne0`$, and $`(v,V)`$ needs $`\gamma\ne0`$. $`\square`$

**Computation (C3).** The file [joins.txt](checks/joins.txt) lists directions and parameters for 67 field orders. For each of them `check_joins.py` tests the conditions of Lemma 1, the six maps (2) directly, and that $`P`$ is a single cycle of length $`q^2`$. Let $`Q`$ be this set of orders:

17, 19, 23, 25, 27, 29, 31, 37, 41, 43, 47, 49, 53, 59, 61, 67, 71, 73, 79, 81, 83, 89, 97, 101, 103, 107, 109, 113, 121, 125, 127, 131, 137, 139, 149, 151, 157, 163, 167, 169, 173, 179, 181, 191, 193, 197, 199, 211, 223, 227, 229, 233, 239, 241, 243, 257, 269, 271, 281, 283, 293, 307, 311, 331, 359, 373, 379.

**Products.** Let $`t=q_0q_1\cdots q_s`$, with a join $`P_i`$ of one cycle for each factor. States and labels are now tuples, one entry per factor. In each factor the $`k`$ groups get different directions, and the first six are those of the join. This is a design as above with group size $`t`$, for every $`k\le\min_i(q_i+1)`$.

**The counter.** Start at the state whose entries are all zero. In each step apply $`P_0`$ to factor 0. Whenever a factor returns to its zero state, the next factor also makes a step. Counted along the cycles of the $`P_i`$, this is addition of 1 in a mixed number system, so it is one cycle through all $`t^2`$ states. It also satisfies (2) for tuples. Given the two labels in (2), recover the state factor by factor, beginning with factor 0. In each factor it is already known whether it made a step. If it did, use (2) for that factor. If not, use that two different directions determine the state.

**Slow state zero.** Consider the $`f^2`$ states whose entries in the factors $`1,\ldots,s`$ are all zero, where $`f=q_0`$. The counter meets them in its first $`f^2`$ steps, because only factor 0 moves until it returns to zero. This gives statement (3):

> (3) The counter meets these states in the cyclic order of $`P_0`$, and the points of their blocks have labels $`(x,0,\ldots,0)`$, where $`x`$ is the label in factor 0.

This concerns states only. It stays true when points are deleted from the design.

**Joining the blocks.** Suppose that the first six groups are complete, and that every block has a size for which there is a circle with a distinct window. Put such a circle on every block, with its letters named so that the window reads the points of the groups $`0,\ldots,5`$ in this order. Together these circles cover exactly the pairs from different groups, once at each distance. Cut all these windows in the middle and use the counter as the permutation. By the property of the design, before the change every combination of two labels occurs once in (1). By (2) the same holds afterwards. There is one cut on each circle and the counter is one cycle, so the result is one circle. We call it the *main circle*. It runs through the blocks in the order of the counter, and through each block from its cut once around to the same cut.

It remains to bring in the pairs inside the groups.

## 3. The switch with 12 cuts

Take twelve cuts $`0,\ldots,11`$ and

```text
A  = 3 6 9 0 7 10 1 4 11 2 5 8
L0 = 0 1 2 3 4 5 6 7 8 9 10 11      R0 = 0 1 2 0 3 4 1 3 5 2 4 5
L1 = 0 1 2 1 3 0 2 1 3 0 3 2        R1 = 0 1 2 3 1 2 3 0 2 3 0 1
L2 = 0 1 2 2 0 3 0 3 1 1 2 3        R2 = 0 0 0 1 1 1 2 2 2 3 3 3
```

If in each of the six places two cuts have the same letter whenever the table shows the same number, then (1) holds for $`A`$. This is a check of six lists of twelve pairs of numbers, and `check_joins.py` repeats it. The place $`L_0`$ is free: its letters need not be related.

This explains where the plans of the next section come from. In a plan, one or two of the twelve cuts lie on circles belonging to groups, and the others lie on blocks. "Same letter" then says that two blocks meet in a given group, so the line through two states has a prescribed direction. The proof does not depend on this explanation, because (1) is tested on the actual letters of every plan.

## 4. Attachment plans

Let $`K`$ be the set of orders that have a circle with a distinct window.

**Definition.** Let $`k=a+e`$. A *plan* $`\Pi(f,a,e)`$ consists of $`k`$ different directions over a field $`F`$ of order $`f`$, a join $`P`$ with one cycle for the first six, a list of cuts, and a permutation $`A`$ of the list. A cut is of one of two kinds.

* A *block cut* has a state $`s\in F^2`$ and six different groups $`g_0,\ldots,g_5`$. Its six letters are the points of block $`s`$ in these groups.
* A *group cut* has a group $`g`$ and six different labels in $`F`$. Its six letters are these points of group $`g`$.

The conditions are:

1. No state has two block cuts, there are fewer than $`f^2`$ block cuts, and each of the $`k`$ groups has exactly one group cut.
2. (1) holds for $`A`$ on the letters (group, label), over the whole list.
3. Order the block cuts by the position of their states on the cycle of $`P`$. Let $`S`$ send each block cut to the next one cyclically, and fix each group cut. Then $`S\circ A`$ has one cycle.
4. For each of the last $`e`$ groups, at most 17 of its points occur as letters of cuts.
5. For every size $`v=a,\ldots,a+e`$ and every block cut there is a known circle of order $`v`$ with two disjoint distinct windows $`W,W'`$ of this pattern: the $`j`$-th letter of $`W'`$ equals the $`i`$-th letter of $`W`$ if $`g_j=i\le5`$, and is not in $`W`$ if $`g_j\ge6`$. Also for every such $`v`$ there is a known circle with two disjoint windows whose twelve letters are different.

**Proposition 2.** Let $`\Pi(f,a,e)`$ be a plan with $`a\ge6`$. Let $`t=f`$, or $`t=fq_1\cdots q_s`$ with all $`q_i\in Q`$ and $`q_i+1\ge a+e`$. Suppose $`t\in K`$, and $`r_1,\ldots,r_e\in K`$ with $`17\le r_i\le t`$. Then

```math
at+r_1+\cdots+r_e\in K .
```

*Proof.* Take the design of Section 2 with group size $`t`$ and $`k=a+e`$ groups. Factor 0 is $`F`$ with the directions and the join of the plan. For the other factors take the listed joins and complete their six directions to $`k`$ different ones. This is possible since $`q_i+1\ge k`$. If $`t=f`$ there is no other factor.

*Reading the plan in this design.* A state $`s`$ of the plan now means the state $`(s,0,\ldots,0)`$, and a label $`x`$ means $`(x,0,\ldots,0)`$. By (3) the points of block $`(s,0,\ldots,0)`$ are the points of block $`s`$ with zeros added. So the letters of the plan are only renamed, one to one, and condition 2 still holds.

*Deleting points.* In group $`a+i-1`$ (for $`i=1,\ldots,e`$) keep $`r_i`$ points, among them all that occur in cuts. This is possible by condition 4, because $`r_i\ge17`$. Delete the others. The first $`a`$ groups stay complete. There are now $`at+\sum r_i`$ points, and the block sizes lie between $`a`$ and $`a+e`$.

*The main circle.* On every block put a known circle of its size $`v`$ from condition 5. If the block has a block cut, $`W`$ reads the points of the groups $`0,\ldots,5`$, and $`W'`$ reads the six letters of the cut. All of these points are present. The pattern in condition 5 says exactly that one naming of the letters does both. On the other blocks use the two windows with twelve different letters. Join all the blocks at the windows $`W`$ as in Section 2. The windows $`W'`$ are not touched.

*The group circles.* On every complete group put a circle of order $`t`$, and on group $`a+i-1`$ one of order $`r_i`$, each named so that a distinct window reads the six letters of its group cut. The main circle and these $`k`$ circles together cover every ordered pair of different letters once at each distance.

*The switch.* Now apply $`A`$ at the middles of the windows $`W'`$ of the cut blocks and of the chosen windows on the group circles. Cuts on the main circle are at least six steps apart, since they lie in the middle of disjoint windows. Each group circle has one cut and more than six letters. Condition 2 is (1), so the counts are kept. On the main circle the segment of each block contains its window $`W'`$, so these cuts are met in the order of the counter. By (3) this is the cyclic order of condition 3. The cut on a group circle is a fixed point of $`S`$.

*One circle.* The plan has at least one block cut. Indeed, if there were group cuts only, (1) for $`a=b=0`$ would force $`A`$ to be the identity, because the cuts lie in different groups, and $`S\circ A`$ would have $`k`$ cycles. So all circles, the main circle included, carry cuts, and by condition 3 the result is one circle.

*A distinct window.* By condition 1 some block has no block cut, and its window $`W'`$ survives. $`\square`$

**Computation (C4).** We found 51 plans by computer search:

| $`f`$ | $`(a,e)`$ | number |
|---|---|---|
| 19 | (17,1), (17,3) | 2 |
| 23 | (17,1), and (17,3), (19,3), (21,3) | 4 |
| 25 | (17,1), and $`(a,3)`$ for odd $`a`$ from 17 to 23 | 5 |
| 27 | (17,1), and $`(a,3)`$ for odd $`a`$ from 17 to 25 | 6 |
| 31 | (17,1), and $`(a,3)`$ for odd $`a`$ from 17 to 29 | 8 |
| 37 | (17,1), and $`(a,3)`$ for odd $`a`$ from 17 to 33 | 10 |
| 243 | $`(a,38-a)`$ for $`a=17,18,\ldots,30`$, and (31,5), (18,6) | 16 |

The folder `checks/plans/` has exactly these 51 plans, one file `f.a.e.txt` for each. `check_plans.py` tests conditions 1 to 5 for every file, and that each $`P`$ is a permutation with one cycle and satisfies (2). Numbers from the files: 90 to 190 block cuts per plan, always fewer than $`f^2`$, and at most 17 prescribed points in a cut-down group. For condition 5 it uses only the circles developed from the listed rows and the reverses of these circles, all of order 17 to 39. The reverses are needed: with the listed circles alone, condition 5 fails for 23 of the 51 plans.

The program stops with an error message if a map is not a permutation, or if a cycle is longer than $`f^2`$ steps. On request (`--self-test`) it damages three of the plans in ten ways each and confirms that all 30 are rejected.

## 5. Every order from 408

### 5.1 Orders with a circle to start from

**Rows (C1): 17 to 39, 41 and 43.** Let $`h=n-1`$ and let $`c_0,\ldots,c_{h-1}`$ be a row of numbers modulo $`h`$. *Developing* the row means to write $`(h,c_0+j,\ldots,c_{h-1}+j)`$ for $`j=0,\ldots,h-1`$ one after another, where the sums are taken modulo $`h`$ and $`h`$ is one more letter. The file [rows.txt](checks/rows.txt) has 282 rows. `check_rows.py` develops each one, counts all pairs at the three distances and finds a distinct window.

The reversed word of a circle is again a circle of the same order, because reversing turns the pair $`(x,y)`$ at distance $`j`$ into $`(y,x)`$ at distance $`j`$. It counts as a known circle too.

**Order 243 (C2).** The word is in [c243.txt](checks/c243.txt). `count.cpp` counts its pairs and finds a distinct window.

**4138 explicit orders (C5).** The files in [checks/logs/](checks/logs) list 4138 different orders: all from 408 to 4487 except 4486, and 59 orders from 273 to 398. Each line is the record of a circle that was built by a program, counted from the definition by the separate program `count.cpp`, and then not kept. It gives the order and the parameters. The circles are built as in Section 4, from a design with group size $`g`$ between 16 and 128 and circles of order $`g`$ on the groups, or of order $`g+1`$ if one more point is common to all groups. Three remarks:

* For 30 orders between 345 and 423 (`logs/E.txt`), the program `arc.cpp` deletes a scattered set of points, with $`g=19`$ or 23, such that every block and every group circle keeps at least 17 points.
* For $`g=64`$ and 128 there is no known single circle to start from, so two circles are used on each complete group and both are attached. For $`g=16`$ and 32 one circle per group is used, of order 17, 32 or 33.
* In some entries up to 7 further groups are cut down to a single point each. Such a group has no pairs inside and needs no circle.

These orders need no theory, since each finished circle is counted. `count.cpp` also looks for a distinct window. There is a reason why one exists: ten times the number of switches is below $`g^2`$, so some block is not cut a second time. `ranges.py` tests this inequality for every line.

### 5.2 Orders up to 60,000

**Computation (C6), first part.** `ranges.py` starts from the orders of 5.1 and applies Proposition 2 to these group sizes $`t`$, in increasing order (in a product the first factor is $`f`$):

    243, 19·19, 23·17, 23·19, 25·19, 23·23, 25·25, 27·27, 31·31, 37·37, 37·41, 37·43, 37·47

(`ranges.py` also tries the further sizes $`37D`$ of Section 5.3. They are not needed below 60,000. The first ten sizes reach every order from 408 to 49,284.)

For each $`t`$ it confirms that $`t`$ is already known to be in $`K`$. It takes the known orders in $`17,\ldots,t`$, which are final at this point because every new order is larger than $`17t`$. It forms all sums of $`e`$ of them and shifts by $`at`$, for each plan with $`a+e`$ at most the smallest factor plus 1. The result is the exact list of orders from 17 to 60,000 that are not reached. It is printed in Section 6. **No order from 408 on is missing.** `ranges_naive.py` repeats this in another way up to 24,000, with the same list.

The explicit orders are needed only up to 4487. The one gap there, $`4486=18\cdot243+5\cdot17+27`$, comes from the plan (243,18,6).

### 5.3 All larger orders

**Lemma 3.** Let $`t=37D`$ with $`D`$ a product of elements of $`Q`$. Let $`c`$ be one more than the smaller of 37 and the smallest factor of $`D`$, and let $`c'`$ be even with $`18\le c'\le\min(c,36)`$. Suppose $`t\ge1272`$ and all orders from 424 to $`t`$ are in $`K`$. Then all orders from $`17t+424`$ to $`c't`$ are in $`K`$.

*Proof.* Use Proposition 2 with $`f=37`$. The plan (17,1) gives $`17t+r`$ for $`424\le r\le t`$, the interval $`[17t+424,18t]`$. A plan $`(a,3)`$ gives $`at`$ plus all sums of three orders in $`[424,t]`$, the interval $`[at+1272,(a+3)t]`$. For $`a=17,19,\ldots,c'-3`$ each of these intervals begins no later than one step after the end of the previous one, since $`1272\le t`$. $`\square`$

Consider these $`D`$, with the largest $`c'`$ that Lemma 3 allows:

* $`D\in Q`$ with $`D\ge37`$, where $`c'=36`$: 37, 41, 43, 47, 49, 53, …, 373, 379.
* $`625=25\cdot25`$ with $`c'=26`$, $`729=27\cdot27`$ with $`c'=28`$, $`961=31\cdot31`$ with $`c'=32`$.
* $`1369=37\cdot37`$ with $`c'=36`$.

**Computation (C6), second part.** For any two neighbours $`D<D'`$ in this list of 64 numbers, with $`c'`$ the value that belongs to $`D`$,

```math
17D'<c'D\qquad\text{and}\qquad 37c'D+1\ge17\cdot37D'+424 .\qquad\text{(4)}
```

`ranges.py` tests these 63 steps. The largest value of $`17D'/(c'D)`$ is 0.800, from 729 to 961. By (4) the interval of $`37D'`$ begins no later than one step after the end of the interval of $`37D`$.

Now multiply all $`D`$ by $`37^j`$. The values $`c'`$ do not change, since $`37+1\ge36`$. The second inequality in (4) becomes $`37^{j+1}(c'D-17D')+1\ge424`$. Its left side grows with $`j`$, because $`c'D>17D'`$. As $`1369=37\cdot37`$ begins the next copy of the list, the intervals $`[17t+424,c't]`$ for all $`t=37\cdot D\cdot37^j`$, $`j\ge0`$, cover every integer from $`17\cdot1369+424=23\,697`$ on. (`tail_check.py` also lists the intervals up to $`10^{15}`$ and finds no hole.)

*Proof of Theorem 1.* By 5.2 all orders from 408 to 60,000 are in $`K`$. Let $`n>60\,000`$ and suppose all orders from 408 to $`n-1`$ are in $`K`$. By the last paragraph $`n`$ lies in $`[17t+424,c't]`$ for one of these $`t`$. Here $`t<n`$, so all orders from 424 to $`t`$ are in $`K`$, and $`t\ge1369>1272`$. Lemma 3 gives $`n\in K`$. $`\square`$

## 6. Orders without a circle on this page

Of the orders from 17 on, exactly these 306 are not reached. They are open as far as we know:

    40, 42, 44 to 242, 244 to 272, 274 to 288, 291 to 305, 308 to 322, 327 to 339, 382 to 390, 399 to 407

Orders 2 to 5 are impossible already for two distances, by the exhaustive search of Aldred, Bailey, McKay and Wanless. Orders 6, 7 and 8 are impossible by our own exhaustive computer searches on the [companion page](../circular-designs-every-distance/README.md#what-is-known-and-what-is-not). Orders 9 to 16 are open and were not studied here.

The gaps have a simple cause. All designs used here have at least 17 groups, of a size $`g\ge16`$, because we have no circle for block sizes below 17. That needs at least 272 points. Below 408 we could use only $`g=16`$, 17, 19 and 23, and each of them reaches only some orders.
