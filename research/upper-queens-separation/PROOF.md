# How many pawns can a dense queen placement require?

**What is new and what is not.** The full odd board ($d=0$ below), with its value and its unique placement, is due to Doug Chatham. The lower bounds for $d=1,2$ follow from it by deleting corner queens. The optimality for $d=1,2$ and the lists of maximizers are the parts we claim as new, as far as we found. On even boards the general upper bound, and the upper bound for placements in $k$ rows or columns, were not found elsewhere. The lower bound for $d=0$ comes from Chatham's grid placed in a corner of the board, and for $d=1,2$ it is a short deduction from the same grid. The [README](README.md) has the references.

**Odd boards.** Put $B_k=(2k-1)^2-k^2=3k^2-4k+1$. For $k\ge2$ and $`d\in\{0,1,2\}`$,
```math
\boxed{S_Q(k^2-d,2k-1)=B_k-2d.}
```
On the one-square board the values for one queen and the empty set are zero.

## Question and conventions (citation)

R. Douglas Chatham, Gerd H. Fricke and R. Duane Skaggs, *The Queens Separation Problem*, Utilitas Mathematica **69** (2006), 129–141. Here is §5, open problem 4, p. 6 of the [1 December 2004 manuscript](https://plouffe.fr/OEIS/archive_in_pdf/queenssep.pdf#page=6), with line breaks joined and math typeset.

> Consider the upper Queens separation number $S_Q(m,n)$, which is the maximum number of Pawns required to separate some legal placement of $m$ Queens on an $n\times n$ board.

Pages 1–2 specify ordinary queen lines, blocking pieces and legality. We number rows and columns from 1. For a fixed queen set $Q$, let $p(Q)$ be the minimum number of distinct unoccupied squares on which to put pawns to prevent all queen-on-queen attacks. Pawns only obstruct lines. There is no condition on pawn attacks. We take “required” literally and maximize $p(Q)$ over legal $m$-sets $Q$. Maximizing pawns allowed, including redundant pawns, would trivially give $n^2-m$. The paper's lowercase $s_Q$ minimizes over placements and is a different question.

## Preliminaries (hand proof)

Along each row, column and diagonal, every open gap between consecutive queens must contain a pawn. This condition suffices since intervening pieces stop every longer attack. In particular a pair two steps apart forces its midpoint. Legality is precisely the absence of queens a king move apart. Such a pair is impossible to block, and otherwise filling all nonqueen squares works.

In one row or two consecutive rows all occupied columns are distinct and pairwise at least two apart. Thus a strip of this kind on a board of width $2k-1$ or $2k$ holds at most $k$ queens. Partitioning into $k$ strips gives capacity $k^2$ on either square, attained on the grid of odd rows and odd columns. At width $2k-1$, a strip of size $k$ uses exactly the odd columns, by the total span of its $k-1$ gaps.

## Witnesses (hand proof)

On the odd grid, every square off the grid is forced. A square with one even coordinate is a horizontal or vertical midpoint. A square with both coordinates even is the midpoint of **two** diagonal pairs. This gives $B_k$ forced squares. Delete the top left queen for $d=1$, and also the bottom right queen for $d=2$. At most two horizontal or vertical midpoints per deletion lose their pair. Every diagonal midpoint keeps a pair, even for $k=2$ when both deletions affect the same diagonal. So $p(Q)\ge B_k-2d$. These witnesses remain valid on every larger board since no original gap extends outside the original square.

For $k=2$ the matching upper bounds for three and two queens follow by putting one pawn per attacking pair, at most three and one respectively. The four-queen case follows from the grid uniqueness below. Henceforth take $k\ge3$ unless stated otherwise.

## Rigidity on odd squares (hand proof)

Single out any odd row and pair consecutive rows on each side. The $k$ strip sizes fall short of $k$ by a total of $d$. In particular every odd row contains at least $k-d$ queens. When $d=0$, each odd row is full, proving uniqueness of the grid for every $k$.

If any odd row has exactly $k-d$ queens, all the paired strips in that partition are full. Thus **outside this row all queens have odd column**. In particular if two such rows exist, every queen has odd column.

For $d=1$, some odd row must be short since the total is below $k^2$. If only one is short, each even row has a full odd neighbor and must be empty. If at least two are short, the preceding paragraph allows us to transpose so all queens lie in odd rows. Either way, after a possible transposition exactly one odd row contains $k-1$ queens and the others are full.

As a count check, the description with all queens on odd rows has $k\binom{k+1}{2}$ placements. Subtracting $0,1,\ldots,k-2$ from the increasing columns of the short row gives an arbitrary $(k-1)$-subset of $`\{1,\ldots,k+1\}`$. The transpose description intersects it in precisely $k^2$ grid deletions. Thus there are $2k\binom{k+1}{2}-k^2=k^3$ legal sets, including at $k=2$.

## Queens confined to odd rows or odd columns (hand proof)

Transpose as necessary to use only odd rows. Each of the $k$ odd rows is nonempty. With $m=k^2-d$, put one pawn in each consecutive horizontal gap, and fill all even rows. This works at cost
```math
m-k+(k-1)(2k-1)=B_k-d.
```
If all columns used are also odd, use instead one pawn per horizontal and vertical gap and fill the even-even squares. Each of the $k$ odd columns is nonempty as $`d<k`$. Every diagonal gap hits an even-even square on its first step. The cost is at most $2(m-k)+(k-1)^2=B_k-2d$.

Otherwise suppose a row $R$ uses an even column $c$. There is a choice of such a row adjacent in the odd-row list to a row using only odd columns. Indeed there are at most two short rows, at least one full row, and we can take a transition between the two kinds of column use. The queen at $c$ excludes $c-1,c+1$ in $R$. In the intervening even row remove all three pawns in columns $c-1,c,c+1$ from the construction of cost $B_k-d$. No attack can skip across any other even row, so only the two adjacent odd rows matter. At either removed odd column a vertical attack lacks an endpoint in $R$ and a diagonal attack would require an even column in the neighboring odd row. At $c$ a vertical attack lacks the opposite endpoint and a diagonal attack lacks its endpoint in $R$. Thus the cost is strictly below $B_k-2d$. This argument also works after transposing.

## Two vacancies with both parities in play (hand proof)

It remains to handle $d=2$ when some queen is in an even row and some queen is in an even column. At most one odd row has size $k-2$, since two such rows would force odd columns throughout by rigidity. Each even row has two odd neighbors, at least one of size $\ge k-1$. The two-row strip bound then allows at most one queen in that even row.

Let $e\ge1$ be the number of occupied even rows. There are $m-e$ queens on the $k$ odd rows, and each of these rows is nonempty, since it has at least $k-2\ge1$ queens. Block all horizontal gaps of those odd rows and fill every nonqueen square in even rows. This costs
```math
(m-e)-k+(k-1)(2k-1)-e=B_k-2-2e.
```
Every even row is now entirely occupied. An unblocked nonhorizontal pair can only consist of queens in two even rows at distance two. Any other nonhorizontal pair either has an intervening even row or is one step apart. There are at most $e-1$ pairs to repair since each occupied even row has just one queen and such rows must be consecutive in their occupied list. One pawn at each needed midpoint brings the cost to at most $B_k-3-e\le B_k-4$.

This proves the odd-board formula without exhaustive computation.

## All maximizing placements on odd boards (hand proof)

For $k\ge3$ there is a complete description. Start with the grid. For one vacancy delete any boundary queen. For two vacancies delete any two boundary queens except consecutive ones around the grid perimeter. These are exactly the maximizers. Writing $L=4k-4$, their counts for $d=0,1,2$ are respectively
```math
1,\qquad L,\qquad \binom{L}{2}-L.
```

**Excluding shifts.** The three-pawn removal above excludes every placement confined to odd rows or columns that is not on the grid.

In the mixed case the bound $B_k-3-e$ is strict for $e>1$. Apply the same argument to the transpose, so it remains to exclude exactly one queen in an even row and exactly one in an even column, possibly the same queen. At $e=1$ there are no repair pairs. We can remove one more pawn. Let $E$ be the sole even-row queen. If the even-column queen is at $(R,c)$ with $R$ odd, then $R$ has no queen in columns $c-1$ and $c+1$. Take a neighboring even row $r$ on the board. If $E$ lies in $r$, remove a pawn of $r$ in whichever of the columns $c-1,c+1$ does not contain $E$. Otherwise remove the pawn at $(r,h)$, where $h$ is one of $c-1,c+1$ chosen so that the ray from $(R,c)$ through $(r,h)$ does not contain $E$. At most one of the two choices is excluded. If the even-column queen itself occupies an even row, take that even row and either adjacent odd row. The latter has at most $k-1$ queens by the strip bound. Remove a pawn in the even row at an odd column missed by the chosen neighbor. In both cases the affected even row has at most one queen. All other even rows remain occupied throughout.

We check that the hole opens no attack. In the first case a vertical ray through the hole finds $(R,h)$ empty. The next square beyond it, if on the board, is in an even row and holds a pawn, since a queen there would be a king move from $(R,c)$. On a diagonal through the hole, the squares in the two adjacent odd rows have even column, so the only queen that can stand on them is $(R,c)$. An attack through the hole therefore either starts at $(R,c)$ and ends at an even-row queen, which must be $E$ and is excluded by the choice of $h$, or joins two even-row queens, and there is only one. In the second case the row of the hole contains the only queen that is in an even row or an even column. A vertical attack through the hole finds the odd column empty in the chosen neighbor and a pawn beyond it. A diagonal one would need an even-column queen in an adjacent odd row, or an even-row queen outside the row of the hole. This proves strictness for every mixed placement.

**Grid deletions.** Use the construction with one pawn per horizontal and vertical gap and all even-even squares filled. Two grid neighbors in the same row or column, two board steps apart, belong to some elementary grid square of side two. Deleting both destroys both diagonal pairs across its center. Omit that center pawn. A longer diagonal gap contains at least two even-even squares, so still has a blocker. This gives strictness for neighboring deletions.

If no deleted queens are such neighbors and there is an interior deletion, all four immediate grid neighbors of that deletion remain. The horizontal and vertical gaps across it can share a pawn at the deleted square, again giving strictness.

Finally, suppose all deletions are on the boundary and no two are consecutive on the perimeter. Each even-even square is still forced. To destroy both its diagonal pairs with two deletions one would have to remove adjacent vertices of the same elementary grid square. Two boundary vertices so adjacent are consecutive around the perimeter for $k\ge3$. The horizontal and vertical gaps are pairwise disjoint as sets of intervening squares. Indeed any horizontal-vertical intersection would have both coordinates odd and hence be a deleted grid point, which on the boundary cannot be interior to both gaps. None meets an even-even square. Thus at least $2(m-k)+(k-1)^2=B_k-2d$ pawns are needed. There are $L$ perimeter edges to exclude from the unordered pairs, proving the counts.

For $k=2$ the one-vacancy description still holds by the three-pawn removal for shifts. At two vacancies every legal aligned pair has cost one and every nonaligned pair has cost zero.

## Even boards, a sharp result for placements using the fewest rows (hand proof)

For $`k\ge3`$ the maximum of $`p(Q)`$ on a $`2k\times2k`$ board with $`k^2`$ queens **using just $`k`$ rows or just $`k`$ columns** is $`B_k`$. A row holds at most $`k`$ queens, so this is the fewest possible occupied rows or columns. No common choice of columns across the $`k`$ rows is assumed. The odd grid gives the lower bound.

Transpose to use $k$ rows. These rows each have $k$ queens, and no two occupied rows are adjacent by the strip bound. Their successive distances are two except for at most one distance of three, since their span is at most $2k-1$. Likewise, the queen columns in each occupied row have the form
```math
C_a=\{2j-1:1\le j\le a\}\ \cup\ \{2j:a<j\le k\},\qquad 0\le a\le k.
```
Indeed the $`j`$th column lies between $2j-1$ and $2j$ and the choices cannot switch from even back to odd. Put $k-1$ horizontal pawns on each occupied row, one in each gap. Each such row has a single remaining hole. In particular it has a pawn in at least one of columns $2a,2a+1$ for **every** $`1\le a<k`$. To see this, if the row's parameter equals $a$ then these are the two squares in its wide gap. Otherwise one is the midpoint of a gap of length two.

We spend at most $2k-1$ pawns per consecutive pair of occupied rows. If there is a distance-three pair, start with that pair. Otherwise start with just the top occupied row.

**Starting pair at distance three.** Reverse the order of the rows if needed so the upper and lower parameters satisfy $a\le b$ and put $h=b-a$. The rows have $k-h$ common queen columns. The number of cross-row diagonal pairs is at most
```math
\begin{cases}
2 & h=0,\\
h+1+\max(0,h-2) & h>0.
\end{cases}
```
Indeed a horizontal displacement of three requires opposite column parities. An odd upper column $2j-1$ and an even lower column $2l$ require $j\le a$, $l>b$, and $l=j+1$, possible only once when $a=b$. An even upper column $2j$ and an odd lower column $2l-1$ require $j>a$, $l\le b$, and either $l=j-1$ (at most $h+1$ choices) or $l=j+2$ (at most $\max(0,h-2)$ choices). Thus the total including vertical pairs is at most $k+2$ if $h=0$, $k+1$ if $h=1$, and $k+h-1$ otherwise. Each is at most $2k-1$ for $k\ge3$. Block each pair once.

**Adding a row at distance two.** Grow the processed interval outward on either side. Call the new outer occupied row $A$ and the closest already processed occupied row $D$. Fill their intervening row except for one square.

* For $A$ of type $C_0$ or $C_k$, omit the edge column 1 or $2k$, respectively. The only inward ray from $A$ through that hole runs off the board on its next step.
* For $A$ of type $C_a$ with $`0<a<k`$, omit either column $2a$ or $2a+1$. The first choice admits only a ray from column $2a-1$ toward column $2a+1$ of $D$. The second admits only a ray from column $2a+2$ toward column $2a$ of $D$. Choose the option aiming at a pawn, which exists by the horizontal construction.

Thus every ray from the new row toward any earlier row is stopped or leaves the board. This also rules out attacks skipping occupied rows. The total is at most
```math
k(k-1)+(k-1)(2k-1)=B_k.
```

For $k=2$ on side four the four corner queens need six pawns. Each side requires one, and the two diagonal gaps are disjoint from one another and from the sides. Six is an upper bound by counting pairs, even without a restriction on occupied rows. For three or two queens the corresponding pair bounds three and one are achieved on subsets of the corners. On side two at most one queen fits.

## A bound for unrestricted placements (hand proof)

For every legal placement of $m$ queens on a square of side $n\ge3$,
```math
p(Q)\le n^2-m-\left\lceil\frac{(n+1)^2-4m}{2}\right\rceil.
```
In particular for $k\ge2$, $0\le d\le2$,
```math
B_k-2d\le S_Q(k^2-d,2k)\le B_k+2k-2-d.
```
The lower bound uses the embedded witnesses. The upper bound leaves at least $2k+1+2d$ squares empty. Here “empty” excludes both queens and pawns.

Sweep from top to bottom. In a row $C$, fill all squares directly or diagonally one step below queens in the preceding row $P$. Also block horizontal gaps within $C$. This blocks every nonhorizontal attack on the first step from its upper queen. The last row needs only the horizontal rule, since no ray through it can reach a further row. The first row needs only that rule as well. Compare this sweep with its bottom-to-top version.

For each pair of adjacent rows, list their $t$ queen columns in order, labeling each $P$ or $C$. For $t>0$, count at either end the number of columns outside the list and between successive columns at distance $g$ count $g-2$. These numbers sum to
```math
E(P,C)=n+1-2t.
```
Count the empty squares that the sweep can leave in $C$ for this pair.

* In an end interval of length $s$ we can leave $s$ empty unless the nearest listed queen is in $P$, when we can leave $\max(0,s-1)$.
* In a gap of distance $g$ with labels $CC$, put one horizontal pawn, leaving $g-2$ empty. For mixed labels put one pawn next to the $P$ column, again leaving $g-2$. For $PP$ put pawns next to both endpoints, possibly coincident, leaving $\max(0,g-3)$.

The squares directly below $P$ queens are filled, so horizontal gaps across such columns are already blocked. This covers all requirements on $C$. Reversing the sweep interchanges the labels. The two counts together give at least $s$ per end interval and $g-2$ per gap, hence at least $E(P,C)$ empty squares in total for this interface. If $t=0$ each sweep can leave the entire receiving row empty, giving $2n\ge E=n+1$. Dropping requirements in a last row can only improve these counts.

Adjoin a fictitious empty row at each end to count the first row of each sweep. A boundary row with $s>0$ queens leaves $n+1-2s$ empty squares by the horizontal rule, exactly the outside interface's $E$. With $s=0$ it leaves $n$, one short. Recover this shortfall at the adjacent internal interface. If the neighbor has $t>0$ queens, the reverse traversal ending at the empty boundary row leaves all $n$ empty there, already exceeding $n+1-2t$ by at least one. If the neighbor is empty the internal contribution $2n$ has surplus $n-1$. The two boundary rows have distinct adjacent internal interfaces for $n\ge3$.

Over all $n+1$ interfaces each queen is counted twice. The two sweeps therefore leave at least $(n+1)^2-4m$ squares empty in total. Choosing the better sweep proves the bound.

## Exhaustive checks and finite results (exact computation outside Lean)

The hand proofs are independent of the programs. Entries show the maximum and, in parentheses, the number of legal placements. No symmetry reduction was used. Here $d=\lceil n/2\rceil^2-m$. A dash means no run.

| Side | $d=0$ | $d=1$ | $d=2$ |
|---:|---:|---:|---:|
| 1 | 0 (1) | 0 (1) | — |
| 2 | 0 (4) | 0 (1) | — |
| 3 | 5 (1) | 3 (8) | 1 (16) |
| 4 | 6 (79) | 3 (140) | 1 (78) |
| 5 | 16 (1) | 14 (27) | 12 (242) |
| 6 | 16 (3600) | 14 (21792) | 12 (51504) |
| 7 | 33 (1) | 31 (64) | 29 (1520) |
| 8 | 33 (281571) | 31 (4142000) | 29 (25952226) |
| 9 | 56 (1) | 54 (125) | 52 (6150) |
| 10 | 56 (32572756) | 54 (954010970) * | — |
| 11 | 85 (1) | 83 (216) | 81 (19040) |
| 13 | 120 (1) * | 118 (343) * | 116 (49196) * |
| 15 | 161 (1) * | 159 (512) * | 157 (111552) * |

Entries marked * come only from the referee's separate program [sq.cpp](audit/sq.cpp). That program also confirms all the other entries from side 3 on. On the odd sides 5 to 15 it compares every placement with the list of maximizers above and finds no mismatch ([odd.out](audit/odd.out), [even.out](audit/even.out), [even-10-24.out](audit/even-10-24.out)).

See [Python output](brute.out) and [C++ output](dense.out) for maximizing examples and counts.

**Why the computations are exhaustive.** [brute.py](brute.py) enumerates row subsets with no adjacent columns and rejects king conflicts with the preceding row. The pruning bounds apply the strip bound to the current and previous rows or to a partition of remaining rows. Every set has a unique row sequence. For each aligned queen pair the program walks the intervening squares, discarding pairs behind another queen. Each remaining gap is a set of possible pawn squares. The program takes the union of forced singletons, discards gaps already hit, then branches over every square of a shortest remaining gap, deleting all gaps it hits. Every solution must take a branch and every completed branch works. For the odd-board classification the program checks each placement against the predicted equality criterion after optimization. One pawn per remaining gap is an upper bound. If that plus forced pawns falls strictly below the best cost already seen, the placement cannot tie and is skipped.

[dense.cpp](dense.cpp) enumerates compatible row bit masks and traces rays to the nearest queen in each of four forward directions. It uses the same exact branching principle. It starts with the computed cost of a legal grid subset and counts ties only in the enumeration. Each nonempty line of $s$ queens contributes $s-1$ consecutive gaps, so $4m$ minus the number of occupied lines bounds the cost above. Pairing intersecting gaps without reusing a gap also saves one pawn per pair in the one-per-gap bound. Both shortcuts discard only strict losers. At the tested sizes at most 100 squares, 58 distinct lines and $4m\le100$ gaps fit the 128-bit board, 64-bit line mask and 100-entry gap arrays. The programs agree in totals, maxima and numbers of maximizers for all shared cases.

[tiny.py](tiny.py) uses every square subset of each admissible size through side four. It tests legality by filling all other squares, then tries pawn subsets in increasing size until direct ray tracing sees no attack. It compares both the legal lists and each individual minimum with the Python solver, including cases below the three target counts. [Output](tiny.out).

**Scope.** These computations suggest the odd formula continues to hold for unrestricted side $2k$ for $k\ge3$ at these three counts. The hand results for even boards do not prove this conjecture.
