# Indicated domination on the incidence graph of a finite projective plane

[Yu, Romaniello, Liu and Hao, arXiv:2611.38026v1, Question 5.3, p. 11](https://arxiv.org/pdf/2611.38026v1#page=11) ask

> For which projective planes $\Pi$ does $\gamma_i(H_\Pi)=q^2+q+2$? In particular, does $\gamma_i(H_q)=q^2+q+1$ hold for every prime power $q\ge 3$?

Here $H_q$ denotes the incidence graph of $\mathrm{PG}(2,q)$.

**Theorem.** Among finite projective planes of order $q\ge2$, exactly those of order two attain the larger value. For every plane of order $q\ge3$ the indicated domination number is $v=q^2+q+1$.

Use the rules on p. 2 of the paper. Dominator indicates an undominated vertex, Staller selects it or a neighbor, and the closed neighborhood of the selection becomes dominated. The gain counts newly dominated vertices. Dominator minimizes and Staller maximizes the number of turns. Staller can always select a point, forcing at least $v$ turns since all points must then be selected. We construct the upper bound for $q\ge3$. We use only the plane axioms, including $v$ objects per side, $q+1$ incidences per object and one common neighbor for each pair of distinct vertices on the same side. Any exchange of points and lines applies the argument in the dual plane. No self-duality is needed.

The main idea is to examine the two subsequences of Staller’s selections separately. A point selection of gain at least two must reach a new line. If Dominator can no longer force such a gain, the replies of gain one can themselves extend one of the subsequences. The following bound controls how long that extension can be.

## 1. A length bound with an equality obstruction

Write $C=(v+1)/2$. Call a list of points fresh if each has a line through it avoiding all earlier points. Such a line witnesses that step. The dual definition applies to a list of lines. The first $r$ points meet at least
```math
r(q+1)-\binom r2
```
lines, by counting at most $i-1$ old lines at point $i$. Equality means no three of the $r$ points are collinear. At $r=q$ this bound is $v-C+q$, and each further point meets at least one new line. Thus if $s\ge q$ points form a fresh list and $y$ lines avoid them, then $s+y\le C$ (also for any subset of the avoiding lines). In particular every fresh list has length at most $C$.

**Lemma.** For $q\ge4$ no fresh list has length $C$.

Indeed, equality requires the first $q$ points to have no collinear triple, and each further point must meet exactly one new line. The first $q+1$ therefore also have no collinear triple, since point $q+1$ joins the earlier $q$ by $q$ different lines. Call this set $K$. Point $q+2$ exists since $C\ge q+2$. It too meets exactly one new line. The other $q$ lines through it partition $K$ into one pair and $q-1$ singletons.

Recall the elementary tangent count for any such $(q+1)$-arc $K$. Each point of $K$ has a unique tangent (a line meeting $K$ just there). A secant meets $K$ in two points. At an outside point the number of tangents has the parity of $q+1$, by partitioning $K$ on its lines. For odd $q$, on any tangent the other $q$ tangents hit the $q$ outside points, each of which needs at least one other tangent. Thus no outside point has more than two tangents. For even $q$, on any secant the $q-1$ tangents at points off the secant hit the $q-1$ outside points, each of which needs at least one. Thus an outside point on a secant has just one tangent. Both conclusions exclude a point on a secant with $q-1$ tangents for $q\ge4$. This proves the lemma. We will also use the odd case at $q=3$, in dual form.

## 2. Steering the game

Let $S,T$ be selected points and lines, and $X,Y$ undominated points and lines. Use lower case for their cardinalities. Each selection is new. As soon as
```math
s+t+x+y\le v
```
Dominator finishes arbitrarily, since each turn removes at least one vertex. Until then we seek only indications forcing gain at least two. In such play both lists of selections are fresh, since each selection must newly dominate an opposite vertex. Put
```math
P=x+t,\qquad L=y+s.
```
While $s+t+x+y>v$ (over budget), $P+L\ge 2C$. If $P>C$, Dominator can use the point side as described below. If $L>C$, the dual option is available. When both are strict, either side works. If neither is strict, we have a **tie** $P=L=C$ and need only one more gain of at least two. Dominator can find an indication forcing gain at least two by checking the gains of all replies on the prescribed side. At order three the special choice in Section 3 takes priority when applicable.

**Reserves.** Throughout this play before and up to the first tie or budget stop,
```math
v-x-s-t\ge0,\qquad v-y-s-t\ge0.
```
To prove the first, the quantity is zero before the first line selection. At that selection it increases by the number of newly dominated points minus one, at least $\max(0,q-s)$ because at most $s$ points were already dominated and the gain is at least two. Further line selections never decrease it. A point selection decreases it only if the point was already dominated, in which case a line was indicated. Our strict rule then required $L>C$, hence $`s<q`$ by Section 1. Such decreases number at most $\max(0,q-s_0)$ where $s_0$ was the point count at the first line selection. This proves the claim and its dual. In particular, $X$ and $Y$ are both nonempty while over budget. For instance if $Y$ were empty, the first inequality would already give $s+t+x+y\le v$.

**Strict step.** Suppose $P>C$. Then $`t<q`$ by Section 1. Take a line $m\in Y$. It contains at least $q+1-t$ points of $X$ since it contains no selected point and each selected line meets it only once. For any of these points a gain-one reply must be an already dominated line meeting $X$ only in that point. Indeed selecting the point itself would also dominate $m$. If all admit such replies, append $q-t$ corresponding distinct lines to the line selections. They are fresh, witnessed by the respective points, and together cover only $q-t$ points of $X$. The length-$`q`$ bound gives $q+x-(q-t)\le C$, a contradiction. Thus some point forces gain at least two. This also justifies the dual rule. The reserve argument and this step apply inductively from the empty position.

**Tie.** At least one of $s,t$ is at most $q$. Otherwise just before the last selection both were already at least $q$, making either strict rule impossible. Suppose $t\le q$. Every $m\in Y$ contains a point of $X$. If all line indications have gain-one replies, these must be points each incident to just its indicated line of $Y$. Appending them to the point list gives a fresh list of length $s+y=C$. For $q\ge4$ the lemma forbids this. The other orientation is dual. This completes the strategy at all orders at least four.

## 3. Avoiding a stalled tie at order three

Here $v=13$, $C=7$. Call a tie stalled if no indication forces gain at least two. We first characterize the necessary geometry of such a tie, then specify the choice which prevents it. Work in the orientation $s\ge t$, so $t\le3$.

**First, $`y>t`$.** This is immediate if $`s<3`$, since $y=7-s$. Otherwise equality $y+s=7$ in Section 1 shows that the first three selected points form a triangle. Every later selected point meets just one line avoiding earlier points, and all lines avoiding the final point list are in $Y$. Thus each line in $T$ meets $S$. Moreover each point selection after the third must itself be undominated at selection, since at most one of its incident lines can be newly dominated.

At the prefix ending with the third point selection let $t_0$ lines have been selected. The number of dominated unselected points is at least $2t_0$. For $t_0=1$ the line contains at most two of the triangle points. For $t_0=2,3$ the lines cover at least $7,9$ points respectively, of which at most three are selected. The case zero is immediate. Each subsequent line selection meets an already selected point, since it meets final $S$ and its points become dominated as soon as the line is selected, precluding their later selection by the preceding paragraph. Thus the line is already dominated and must newly dominate at least two points. Later point selections do not decrease the count of dominated unselected points. Hence $v-x-s\ge2t$, giving $y-1=v-x-s-t\ge t$.

**Next, $`s=t=3`$.** If $`t\le2`$, some line $`m\in Y`$ meets the $`t`$ selected lines in distinct points. For $`t=2`$, at most two lines of $`Y`$ can pass through the intersection of the two selected lines, and $`y>2`$. For $`t=0,1`$ any $`m`$ works. At the $4-t$ other points of $`m`$, all undominated, take the gain-one reply lines. Together with $`T`$ these give four lines covering at most $`13-x+4-t=10`$ points. The four-line lower bound is ten, so no three are concurrent. But $`m`$ meets all four in distinct points. In the dual plane this is an outside point with four tangents to a four-arc, impossible by Section 1. Thus $`t=3`$, and $`y>3`$ forces $`s=3`$ as well.

**Geometry of the stall.** The three lines of $T$ form a triangle, by equality in the union bound. All of $S$ is on this triangle and each side meets $S$, by the two equalities in Section 1. Call the two nonvertex points of each side its interior points. The four points $X$ off the sides form a four-arc. Indeed each line other than a side meets the sides in two or three distinct points. Its intersection with $X$ then has size two or one. The four tangents to $X$ are precisely the lines meeting the sides in three distinct points. Every tangent must hit $S$, because each $X$ point lies on a line of $Y$ and its only possible gain-one reply is its unique tangent.

A triangle vertex is on no tangent to $X$. An interior point is on two tangents, since among its four lines one is its side and one joins it to the opposite vertex. Interior points on different sides are joined by a tangent. If all three points of $S$ are interior, there is one per side. Their three joining lines are distinct tangents since $S$ is a triangle. Thus the six tangent incidences cover only three tangents. If at most one point is interior, at most two tangents are covered. With two interior points they must lie on the same side to cover all four. This forces the third point of $S$ to be the opposite vertex, to meet both remaining sides.

**Choice just before the tie.** Apply the following rule and its dual. With three points and two lines selected, if a third line selection could produce the configuration just described with gain at least two, avoid that line. More precisely, the missing side cannot be the one containing two points of $S$. Its other two points would already lie on the two selected lines, leaving no new point. So the two present sides include the side containing two selected points and one side through the opposite selected vertex. They identify the missing side uniquely. It is the other line through that vertex avoiding the two remaining selected points, as there are exactly four lines through the vertex.

Indicate any of the four points off this prospective triangle. Such a point is currently undominated, and the point side is the required strict side since $s=3$ gives $L\le7$ and the predecessor used a strict rule. Selecting the point itself gains at least two since at most three of the four lines on it meet $S$ and no selected line contains it. Any secant of the four-arc through it gains at least two. Its tangent also contains an interior point of the missing side, which is currently undominated since it belongs neither to $S$ nor to either present side. Thus this indication forces gain at least two and precludes selecting the missing line. Equivalently, use this choice whenever the point side is strict at these counts and such a completion exists.

Any first stalled tie must have arisen by exactly such a last selection, in one of the two orientations. The rule prevents it. This finishes the order-three proof.

## 4. Order two

For completeness, Staller can select the first indication, say a point $p$, then a line $l$ avoiding $p$, selecting the indicated line itself or a suitable line through the indicated point. Six vertices remain undominated. For any remaining point $a$, the line $pa$ dominates only $a$ afresh, and for a remaining line $b$, the point $b\cap l$ dominates only $b$ afresh. Indeed $pa$ has just the three points $p,a,pa\cap l$, and dually for the point reply. These replies persist. Thus eight turns are forced, as in Theorem 2.2 of the source.

For the upper bound one may use Proposition 4.1. Explicitly, for the point-line incidence matrix $A$ the real block matrix with blocks $I,A,A^\top,qI$ has rank $v+1$ since $A^\top A=qI+J$ and the Schur complement is $-J$. The rows of indications and columns of selections in play order give a triangular submatrix with nonzero diagonal. This gives eight at order two and completes the classification.
