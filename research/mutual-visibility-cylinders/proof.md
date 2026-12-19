# Mutual visibility on cylinders

Danilo Korže and Aleksander Vesel, [*Mutual-visibility sets in Cartesian products of paths and cycles*, arXiv:2309.15201v1, p. 9](https://arxiv.org/pdf/2309.15201v1#page=9), state

> Conjecture 2.6. If $t\ge 12$, then $\mu(P_s\square C_t)=\min\{3s,2t\}$.

**Theorem.** The conjecture holds for every positive path order $s$. For $t\ge18$ the proof is a uniform construction. Section 5 includes an independent verification of the six smaller circumferences already reported in the paper.

## 1. Geometry and upper bound

Write vertices as $(a,c)$ with $0\le a<s$ and $0\le c<t$. A row is a copy of the cycle and a column is a copy of the path. Call the vertices of a set $M$ marks. Mutual visibility means that for each pair of marks some shortest path between them has no internal mark. The largest attainable size is $\mu$.

Each edge changes just one coordinate. Thus the distance is
$$
 |a-a'|+\min\{|c-c'|,t-|c-c'|\}.
$$
The two summands separately lower-bound the respective step counts, and taking the two corresponding shortest paths in succession attains the sum. In particular every shortest path is monotone in row number and follows a shortest arc in the column coordinate. Either arc is allowed for a tie.

In a column, three marks would block visibility between the extreme two. In a row with four marks in cyclic order, both arcs between the first and third go through another mark. Consequently
$$
 |M|\le \min\{3s,2t\}.
$$
This is also Proposition 2.1 of the paper.

## 2. A monotone path lemma

We give the full argument for the grid step. It will allow equal columns two rows apart.

Consider an integer rectangle $[0,X]\times[0,Y]$ with a set $B$ of obstacles excluding the origin. Suppose distinct obstacles differ by at least two in at least one coordinate. A cell is *reachable* if there is a path from the origin by positive unit steps along the axes, avoiding $B$ except possibly at the last cell. Thus one can enter an obstacle but cannot step out of it.

**Lemma.** If $(x,y)$ is unreachable, at least one of the following holds.
$$
\begin{array}{ll}
 (H)& (p,0),(r,y)\in B,\qquad p+2y\le r<x,\\
 (V)& (0,p),(x,r)\in B,\qquad p+2x\le r<y.
\end{array}
$$
In each alternative $p>0$, since the origin is free. When the two boundary lines coincide the witnesses may be the same obstacle.

**Proof.** Induct on $x+y$. On an axis, an unreachable cell has an earlier obstacle on the axis, which works as both witnesses. The origin is reachable.

Let $x,y>0$. Each predecessor $L=(x-1,y)$ and $D=(x,y-1)$ is either an obstacle or an unreachable free cell. Both cannot be obstacles. If $L$ is free and has (H), the same witnesses give (H) at $(x,y)$. Likewise (V) at a free $D$ propagates. After excluding these possibilities, a free $L$ must have (V), and a free $D$ must have (H). They cannot both be free, since their inequalities would give
$$
 y>1+2(x-1),\qquad x>1+2(y-1),
$$
forcing $y\ge2x$ and $x\ge2y$.

If $L$ is an obstacle, take (H) at $D$, say $(p,0),(r,y-1)\in B$ with $p+2(y-1)\le r<x$. Since $r\le x-1$ and $(r,y-1)$ differs from $L$ by one in the second coordinate, separation from $L$ forces $r+2\le x-1$. Thus $(p,0),L$ give (H). If $D$ is an obstacle, interchange the coordinates to get (V). This proves the lemma. $\square$

## 3. A sufficient condition on the cylinder

Suppose there is an integer $b\ge2$ with $4b>t$ such that

1. Two distinct marks in one row are at cyclic distance at least $b$.
2. Marks in consecutive rows are at cyclic column distance at least two.
3. Each column contains at most two marks. For every column with two, the closed interval of their row numbers contains a common number $m$, the same for all such columns.

Then $M$ is a mutual-visibility set.

Indeed, choose two marks. Unwrap one shortest column arc between them, orienting the pair so that the arc goes clockwise. Measure the row steps towards the other endpoint by $x$ and the clockwise steps by $y$. We get a rectangle from $(0,0)$ to $(X,Y)$ where $2Y\le t$. Put all marks in this rectangle except the origin into $B$. The arc has no repeated column, and conditions 1 and 2 imply the separation hypothesis of the lemma.

Alternative (H) for $(X,Y)$ would put another mark on each endpoint column. If $Y=0$, the starting mark, the mark at $p$ and the ending mark are three distinct marks in that column. If $Y>0$, the two intervals $[0,p]$ and $[r,X]$ are disjoint because $r\ge p+2Y$. They cannot both contain the image of $m$ under the same translation and possible reflection of row coordinates. This contradicts condition 3.

Alternative (V) would require $p\ge b$ and $Y-r\ge b$ by condition 1, since the corresponding arc lengths are at most half a turn. As $r\ge p$, this gives $Y\ge2b>t/2$. Both alternatives are impossible. A monotone path therefore reaches the ending mark and projects to a shortest path with no internal mark. $\square$

## 4. The construction for all $t\ge18$

Write
$$
 t=3b+e+f,\qquad b=\lfloor t/3\rfloor\ge6,\qquad
 (e,f)=(0,0),(1,0),(1,1)
$$
for remainders $0,1,2$, respectively. For $0\le i<b$ form two families of triples
$$
 A_i=(i+e,\ i+b+e+f,\ i+2b+e+f),\qquad
 B_i=(i,\ i+b+e,\ i+2b+e+f).
$$
Each triple is a row of marks at the displayed columns. All entries lie in $[0,t-1]$.

Use the following permutation $\pi$ of $0,\ldots,b-1$.

* List the odd indices in increasing order.
* Append $2,0$ if $b$ is even, or $0,2$ if $b$ is odd.
* Append the even indices at least four in decreasing order.

The first element is $1$ and the last is $4$. Consecutive absolute differences lie in $[2,b-2]$. Within the three pieces they are two, and the two joins give $b-3,b-2$ for even $b$, or $b-2,b-3$ for odd $b$.

Place the $A$ rows in **reverse** $\pi$ order, then an optional middle row, then the $B$ rows in order $b-1-\pi_0,\ldots,b-1-\pi_{b-1}$, then an optional last row. Number all rows from zero. Use the following choices, where a dash means no row is inserted.

| $t$ | Middle for $\lfloor2t/3\rfloor$ | Last for $\lfloor2t/3\rfloor$ | Middle for $\lceil2t/3\rceil$ | Last for $\lceil2t/3\rceil$ |
|---|---|---|---|---|
| $3b$ | — | — | — | — |
| $3b+1$ | — | — | $0,b$ | — |
| $3b+2$ | $0,b+1,2b+1$ | — | $0,b+1,2b+1$ | $b$ |

We verify the three conditions in Section 3 for both versions. We have $4b>t$.

**Within rows.** The three clockwise gaps of an $A$ row are $b+f,b,b+e$. Those of a $B$ row are $b+e,b+f,b$. The two-point middle row has gaps $b,2b+1$, and the three-point middle row has gaps $b+1,b,b+1$. This proves condition 1.

**Consecutive rows.** Within either family we compare a triple with a translate by $\delta$, after ordering their indices, where $2\le\delta\le b-2$. The original gaps are at least $b$. Each translated point lies between its original and the next original, at least two steps from both. Hence its distance to any original is at least two.

The two rows facing the middle are $A_1$ and $B_{b-2}$. If the middle is absent then $f=0$. In cyclic order their entries alternate as
$$
 1+e,\quad b-2,\quad b+1+e,\quad 2b-2+e,\quad
 2b+1+e,\quad t-2.
$$
The gaps, including the wrap, are $b-3-e,3+e,b-3,3,b-3,3+e$, all at least two.

With a middle row, $e=1$ and the facing rows are
$$
 (2,b+2+f,2b+2+f),\qquad (b-2,2b-1,t-2).
$$
The middle column $0$ is separated from both triples by at least two around the wrap. For $b+f$ the bounding entries in the first triple are $2,b+2+f$, and in the second they are $b-2,2b-1$. All four distances along these gaps are at least two. If $f=1$, the remaining middle column $2b+1$ is bounded by $b+3,2b+3$ and by $2b-1,t-2$, again with both margins at least two.

Finally, when the last singleton is used, the preceding row is $B_{b-5}=(b-5,2b-4,3b-3)$. Its gap containing column $b$ has margins $5,b-4$. This proves condition 2.

**Columns.** Within either family no column is repeated, since varying $i$ fills three disjoint blocks of length $b$. The omitted columns are

| $t$ | Absent from $A$ | Absent from $B$ |
|---|---|---|
| $3b$ | none | none |
| $3b+1$ | $0$ | $b$ |
| $3b+2$ | $0,b+1$ | $b,2b+1$ |

The middle and last rows use distinct omissions, so no column occurs more than twice. Any pair with one mark in each family spans row number $b$, whether or not the middle row is present. A pair using the middle row touches $b$. The singleton repeats a column in the first family, also spanning $b$. This proves condition 3 with $m=b$.

**Size and arbitrary height.** The shorter layout has $\lfloor2t/3\rfloor$ full rows. The taller one has $2t$ marks, including the extra two marks for remainder one or four for remainder two beyond the $6b$ in the two families. For $s\le\lfloor2t/3\rfloor$ take the first $s$ rows of the shorter layout. For $s\ge\lceil2t/3\rceil$ append empty rows to the taller one. These operations preserve visibility because shortest paths stay between their endpoint rows. This gives the required $\min\{3s,2t\}$ marks for every height. Together with Section 1 this proves the whole requested range. $\square$

## 5. Small circumferences and finite verification

For completeness we supply a separate finite proof for $12\le t\le17$. Each space-delimited group below is one row, starting at row zero. Slashes separate column numbers. These boards were obtained by running the supplied scout search and reversing the order of rows when needed to put a short row last.

```text
12  1/5/9 3/7/11 2/6/10 0/4/8 2/6/10 0/4/8 1/5/9 3/7/11
13  1/5/10 3/8/12 2/7/11 0/4/9 2/6/11 0/4/8 1/5/9 3/7/12 6/10
14  3/7/12 1/5/9 2/6/11 4/8/13 0/6/10 3/8/12 2/7/11 4/9/13 0/5/10 1
15  4/9/14 3/8/13 2/7/12 0/5/10 1/6/11 3/8/13 2/7/12 0/5/10 4/9/14 1/6/11
16  1/6/12 3/8/14 0/5/11 4/9/15 2/7/13 0/5/10 1/6/12 3/8/14 4/9/15 2/7/13 10/11
17  1/6/12 4/10/16 2/7/13 0/5/11 3/8/14 5/9/15 0/7/12 6/11/16 2/9/14 3/10/15 1/8/13 4
```

The [certificates](certificates.json) contain these boards and one path per unordered pair. The finite verification is as follows.

* For each $t$, check that there are $2t$ distinct marks with in-range columns and that the mark with zero-based index $i$ has row $\lfloor i/3\rfloor$.
* For each unordered pair $p,q$ in list order, take the low bit of its code to choose whether to interchange $p,q$. Discard this bit. Starting at $q$, read the remaining bits from least significant upwards, padding with zeros, for exactly the distance in Section 1. A one decrements the column modulo $t$. A zero takes one row step in the fixed direction from the row of $q$ towards the row of $p$ (use $-1$ if equal). Check all positions are in bounds, all internal positions unmarked and the final one $p$.
* An independent distance test starts breadth-first search at each mark, recording distances to other marks but never expanding them. This gives the least lengths with no internal mark, since the allowed intermediate vertices are precisely the unmarked ones. Check equality with the distances in Section 1.

All six boards pass, including all $\sum_{t=12}^{17}\binom{2t}{2}=2471$ certified paths. Run `python3 -B check.py` to reproduce the checks. The kernel verification in [Check.lean](lean/Check.lean) and [Small.lean](lean/Small.lean) proves visibility directly from the path data. It does not require the breadth-first search.

For any $s$, keep the marks in rows $0,\ldots,s-1$ and add empty rows as needed. As before, paths between retained marks stay within the retained rows, and their lengths are unchanged. The row sizes give exactly $\min\{3s,2t\}$ marks. This finishes the proof. $\square$
