# No linear [22,4,17] code over the field of order seven

**Theorem.** Over $F=\mathbb F_7$ every linear code of length 22 and dimension four has minimum distance at most 16. This is attained. The least length at dimension four and minimum distance 17 is 23.

The source question is the row “17 22 0-1” of Table I of [Nomura and Maruta](https://omu.repo.nii.ac.jp/record/12240/files/2021000030.pdf#page=5), under $d,g,n$. Section I gives the interval convention. Here $g=17+3+1+1=22$, so the two alternatives are 22 and 23.

The upper bound below is a computer-assisted proof. Sections 1–4 give the reduction and the exact finite verification, using [check.cpp](check.cpp). Section 5 gives an alternative verification using [single.cpp](single.cpp). Either suffices. Neither needs [search.cpp](search.cpp). [Reproduction and trust boundary](RESULT.md).

## 1. Every triple of columns is independent

Suppose a rank-four generator matrix of length 22 has minimum nonzero word weight at least 17. Each nonzero linear functional applied to the columns gives a nonzero word, with at most five zero positions. Thus every vector hyperplane of $F^4$ contains at most five columns, counting positions. This includes any zero columns.

For any vector subspace $L$ of dimension two, write $t$ for the number of columns in $L$. The eight hyperplanes through $L$ correspond to the one-dimensional subspaces of the two-dimensional quotient. Each column outside $L$ belongs to exactly one. Therefore
$$
22+7t=8t+(22-t)\le 8\cdot5=40,
$$
so $t\le2$. A dependent triple would fit in some such $L$. This also rules out a zero column and proportional columns by adjoining other positions.

We may now regard the columns as distinct points of $\mathrm{PG}(3,7)$, with no three collinear and at most five per plane. Conversely, any 22 columns with the hyperplane bound automatically have rank four. In particular this argument applies to the predicate `Seven.Lift` in [lean/Projection.lean](lean/Projection.lean), with first columns $(0,0,0,1)^T,(0,0,1,0)^T$ and remaining rows $u,v,y,x$. Its inequality is exactly the hyperplane bound, including both leading columns.

## 2. A finite list of possible projections

Project from any column $P$, i.e. quotient by its vector span. The other 21 columns give distinct points in $\mathrm{PG}(2,7)$ since no three columns are dependent. Each line of the quotient lifts to a plane containing $P$, so it contains at most four projected points.

Pick any projected point $O$ and send it to $(0,0,1)^T$. Use directions $t=0,1,\ldots,6,\infty$ with
$$
D_t=(U_t,V_t)=(1,t)\quad(t\in F),\qquad D_\infty=(0,1).
$$
The other 20 points have unique representatives $(D_t,h)$ with $h\in H_t\subset F$. The group sizes $p_t=|H_t|$ sum to 20 and are at most three, by the lines through $O$. On lines missing $O$ the remaining condition is precisely
$$
\#\{t:A U_t+B V_t\in H_t\}\le4\qquad(A,B\in F).\qquad\text{(1)}
$$

**Direction normalization.** The deficits $3-p_t$ sum to four, so at least four groups are full. The invertible two-by-two matrices acting on the first two coordinates permute directions, with renormalization of the point representatives understood. In each orbit take the lexicographically greatest size vector among those with both end groups full. This is possible since two distinct directions are independent. The checker's `shapes` constructs all eight-tuples with entries 0 through 3 and sum 20 by base-four expansion. For an unprocessed tuple it applies every two-by-two matrix with entries 0 through 6 and nonzero determinant modulo seven, removes the resulting orbit, and takes the indicated maximum. The action is a group action, so all removed tuples reach the same maximum. This accounts also for the two inequivalent placements with four groups of size two.

**Height normalization in the plane.** By a transformation
$$
h\longmapsto \alpha h+\beta U_t+\gamma V_t,\qquad \alpha\ne0,
$$
send two chosen heights in group 0 to 0 and 1 and one in group $\infty$ to 0. Indeed $\alpha$ inverts the difference at 0, and the two translations are independent. No other normalization is assumed. Call the list with a particular size vector, these height requirements and (1) the catalogue for that vector.

**Checked finite cover.** The following are the catalogue sizes and numbers of representatives used. Digits follow the direction order above. The representatives cover the catalogues jointly. The coordinate changes may move $O$ and change the size vector.

| Sizes | Catalogue | Representatives |
|---|---:|---:|
| 33232223 | 16,056 | 38 |
| 33322223 | 17,757 | 18 |
| 33332213 | 20,016 | 10 |
| 33333113 | 22,140 | 0 |
| 33333203 | 25,290 | 0 |
| Total | 101,259 | 66 |

Here is how to verify this finite assertion, including that the supplied lists are exhaustive.

* [cert/cover](cert/cover) starts with the two counts (representatives first), then one word for each representative, then rows of the form `word index matrix`. Each word consists of eight dot-separated increasing digit strings for $H_t$, with an empty string allowed. $O$ is implicit. The zero-based index selects a representative. The nine digits are a row-major three-by-three matrix acting on column vectors, **from the representative to the listed word**. The checker tests nonsingularity and equality of the two 21-point sets after normalizing each point to first nonzero coordinate 1. It checks that representatives occur in the lists.
* Independently of these matrices, `PlaneCatalog::visit` chooses the heights in increasing order in each group, visiting groups $0,\infty,1,\ldots,6$. With $r$ still needed the next digit is at most $7-r$. The first two digits at 0 and first at infinity are forced as above. Each point is on the seven lines (1) whose parameter pair evaluates to that height. Incidence counters start at zero, increase on descent and decrease on return. A point is forbidden only if a counter it would increase is already four. This cannot remove a valid completion. Induction over the chosen digits now gives exactly all catalogue words.
* Each generated word must erase exactly one element from the supplied set. Duplicates are rejected before this test and the set must be empty afterwards. Thus the table and the projective cover can be checked without trusting a class count, a canonical form algorithm, or any assertion that the representatives are inequivalent.

## 3. Combining two projections

Take coordinates $(u,v,y,x)$ with $P=(0,0,0,1)$. A change of the three quotient coordinates lifts to an invertible change of the first three coordinates fixing $P$. By the cover and the **inverse** of the certified map, we can take the projection from $P$ to be one of the 66 representatives. Its point $O$ comes from some column $Q$. We are free to use this column even if it differs from the one used to normalize the initial projection. Scale its representative to $(0,0,1,x_Q)$ and subtract $x_Q y$ from $x$, obtaining $Q=(0,0,1,0)$.

The other columns now have the form
$$
(U_t,V_t,y,x),\qquad y\in Y_t,
$$
where $Y$ is the representative. Projecting from $Q$ deletes $y$ and takes $P$ to $(0,0,1)$. Consequently the $x$ values in each group are distinct, giving sets $X_t$ with **the same sizes in the same directions**. Equation (1) holds for $X$ too.

Use $x\mapsto\alpha x+\beta u+\gamma v$ to send the $x$ values paired with the first two increasing $y$ values at 0 to 0 and 1 respectively, and the one paired with the first $y$ at infinity to 0. This works by the same difference and translation argument. It preserves $P,Q$ projectively and leaves $Y$ unchanged. Therefore $X$ belongs to the complete catalogue for this very size vector. This time no projective equivalence reduction of $X$ is made.

It remains to consider the bijections $Y_t\to X_t$ with those three assignments fixed. Two necessary tests suffice.

1. If there are three points in one group, the three pairs $(y_i,x_i)$ must be noncollinear in the affine plane. Indeed the first two coordinates of each column are the same nonzero vector $D_t$, so a vector dependence is the same as affine dependence of the pairs. Reject when
   $$
   (x_2-x_0)(y_1-y_0)=(x_1-x_0)(y_2-y_0).
   $$
2. For $s=1,\ldots,6$ and $A,B\in F$, at most five of the 20 columns may satisfy
   $$
   x=A U_t+B V_t+s y.\qquad\text{(2)}
   $$
   These are planes missing both $P$ and $Q$. Each matched point contributes one hit to each of seven parameter pairs per slope. Multiple hits from the same group must all be counted.

## 4. Obstruction certificates and conclusion

For a fixed pair $Y,X$ let $E_k$ denote existence of bijections as above passing test 1 and test 2 for slopes $1,\ldots,k$. For $k=0$ only test 1 and the forced assignments apply. The predicates are nested. The certificate is the **least** $k\in\{0,\ldots,6\}$ for which $E_k$ fails. Even a nonminimal valid obstruction would rule out a code. Checking minimality additionally detects corrupt data.

[cert/lift](cert/lift) has one string per representative in order. Its digits correspond, in file order, to all words in the cover of the same shape. In [check.cpp](check.cpp), `Join::local` recursively assigns distinct indices into $X_t$ for successive sorted elements of $Y_t$. It enforces the three fixed images and the determinant test, giving exactly the possible local bijections, including the empty one for an empty group. `Join::exists` enumerates their product by depth-first recursion. At slope $s$ and a finite direction, it loops over $B$ and sets $A=x-sy-Bt$. At infinity it loops over $A$ and sets $B=x-sy$. The 49 counters per slope thus count exactly (2) on the current partial assignment. A branch is pruned only upon exceeding five, which cannot be repaired by adding points. The checker undoes all increments, including those of a failing group, before going to a sibling or returning success. Depth eight is success. Thus by induction this routine decides $E_k$ exactly.

For every digit $k$ the checker requires that $E_k$ be false and, if $k>0$, that $E_{k-1}$ be true. The [accepted run](logs/check.txt) gives

| $k$ | 0 | 1 | 2 | 3 | 4 | 5 | 6 |
|---|---:|---:|---:|---:|---:|---:|---:|
| Pairs | 275,502 | 353,373 | 488,045 | 12,952 | 42 | 0 | 0 |

This accounts for $38\cdot16056+18\cdot17757+10\cdot20016=1,129,914$ pairs. Every hypothetical code would induce a pair satisfying $E_6$. None does. This proves the exclusion, including the predicate `Seven.NoLift`.

## 5. Alternative verification by assigning heights

The [second verifier](single.cpp) reads just the header and the 66 representatives. It uses neither the direction profiles nor the second projection. The following supplies its independent coverage and pruning arguments.

Take $O$ as before, with any two full groups as the coordinate axes. The transformations
$$
(u,v,h)\mapsto (u/a,v/c,h+(b/a)u+(d/c)v),\qquad ac\ne0
$$
induce $h\mapsto ah+b$ on group 0 and $h\mapsto ch+d$ on group infinity after rescaling. Any triple normalizes to $\{0,1,2\}$ or $\{0,1,3\}$. Send two entries to 0 and 1. The third entry is in $\{2,3,4,5,6\}$. Inversion of the third value is obtained by exchanging its role with 1, and subtraction from 1 by swapping 0 and 1. These reduce 4 and 6 to 2, and 5 to 3. The verifier also checks this by trying all affine maps.

For each representative the program builds a set of achievable words by taking a point $o$ and a basis $p,q,o$ from two different four-secants through $o$. It tabulates coordinates by evaluating all nonzero coefficient triples in that basis, then applies the displayed transformations. Every word inserted in `covered` is therefore an invertible projective image. Completeness of this particular image generator is unnecessary. Separately `extend` tries both axis triples independently and every subset of size at most three in each of the six remaining groups with 14 points in total. For the 49 lines of (1), bit sets $S_j$ record those with at least $j$ hits. A group hits a subset $T$ of lines once each. Reject if $T\cap S_4\ne\varnothing$, else replace $S_j$ by $S_j\cup(T\cap S_{j-1})$ simultaneously, with $S_0$ universal. Each completed word is required to belong to `covered`.

For a representative let $v_i$ be its 21 fixed vectors including $O$. A lift consists of $(v_i,h_i)$ and $P$. Subtract a linear function from the heights to set to zero those at $O$, the first point at 0 and the last point at infinity, which are a basis. The second point at 0 now has nonzero height, since at height zero it would be collinear with $O$ and the first point at 0. Scale all heights to set this height to 1.

The direct recursion picks a point with the fewest available heights and branches on every available height. Besides the four forced assignments there are only two reasons to ban future heights.

* For two assigned points and nonzero $a,b$, if $v_k=a v_i+b v_j$, ban $h_k=a h_i+b h_j$ by triple independence.
* For each of the $7^3$ linear forms $L$ on three coordinates, count assignments with $h_i=L(v_i)$. At five, ban all remaining assignments on this plane. There are exactly 49 forms through any one assignment since $v_i\ne0$.

Bans are passed by value and plane counts are restored after each failed child. Every valid completion survives both rules. The separate computation exhausts these branches without reaching a full assignment for any representative, again excluding the code.

## 6. Sharpness and minimum length

Use the following rows over $F$, also in [cert/G](cert/G).

```text
05200051442532205621114
00520405142253210562311
00052440512225321056531
20005144053222562105453
```

They come from the five polynomial coefficient blocks in [Grassl's construction at length 23](https://www.codetables.de/BKLC/BKLC.php?q=7&n=23&k=4), with constant term first, simultaneous cyclic right shifts by 0 through 3 inside each length-five block, and deletion of the last two positions. Only the displayed matrix is needed.

The standalone verifier expands each integer 1 through 2400 into four base-seven digits, multiplies the corresponding row vector by the matrix modulo seven and counts nonzero entries. The length-23 counts at weights 17 through 23 are respectively 228, 360, 534, 540, 300, 342, 96. The first 22 positions have minimum 16. The positive minima imply injectivity and hence dimension four in both cases. [Lean](lean/Witness.lean) also proves both exact parameters, with message $(0,1,0,1)$ attaining both minima.

Finally, appending zero columns to a shorter generator preserves dimension and all weights. The exclusion thus rules out every length at most 22 at distance at least 17. Together with the witnesses this gives $n_7(4,17)=23$ and $d_7(22,4)=16$. $\square$
