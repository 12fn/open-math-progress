# Folding a NoGo chain

Write $s(e)$ for the least side of a square satisfying the conditions below, with value $2^{-e}$, for integral $e\ge0$.

**Theorem.** Such squares exist for every $e$. They satisfy
$$
  s(e)^2\ge e+4,\qquad
  s(0)\le4,\qquad
  s(e)\le\left\lceil\sqrt{53(e-1)}\right\rceil+21\quad(e\ge1).
$$
In particular $s(e)=\Theta(\sqrt e)$.

We use a square grid of intersections with orthogonal adjacency. In normal-play NoGo, Black (X, Left) and White (O, Right) place their own stones, with no passes or removals. A board is legal if every connected monochromatic component, called a group, has a neighboring vacancy, called a liberty. A move must leave a legal board. Whoever cannot move loses. A balanced board has equal numbers of stones of the two colors. We require an alternating history from empty with Black first. The value uses **both** sets of options at every position, regardless of the history.

## 1. Order and a lower bound

Use ordinary short-game order. Thus $G\ge H$ means that Left wins second in $G-H$, and exact equality requires both weak inequalities. Equivalently,
$$
 G\ge H\quad\Longleftrightarrow\quad
 (\text{no }G^R\le H)\ \text{and}\ (\text{no }H^L\ge G).
$$
Indeed these are exactly the two kinds of first moves for Right in the difference, tested for a losing position for Left. We use the dyadic order and addition facts justified in [the base proof, §1](base/proof.md). In particular for $u_i=2^{-i}$ the canonical games are
$$
 0=\{\mid\}, \qquad u_0=\{0\mid\},\qquad
 u_{i+1}=\{0\mid u_i\}.
$$

**Descent lemma.** In any short game with $G\ge u_{i+1}$ and $G\not\ge u_i$, some proper follower equals $u_i$. Moves in a follower sequence may be by either player.

Indeed $G\not\le0$ by comparison with $u_{i+1}$. Since the only Left option of $u_i$ is also zero, the failure at $u_i$ gives a Right move to $T\le u_i$. We have $T\not\le u_{i+1}$. If $T\ge u_i$ we have found the desired equality. Otherwise $T\not\le u_{i+1}$ must be witnessed by a Left move to some $Z\ge u_{i+1}$, because the only Right option of $u_{i+1}$ is $u_i$. Also $Z\not\ge u_i$ by $T\le u_i$. Repeat from $Z$. Each repetition descends two edges of the finite game tree, so the equality case must occur.

If $G=u_{i+1}$ then $G\not\ge u_i$ already follows from $G\le u_{i+1}$ and the canonical Right option. Starting from $u_e$ we obtain a sequence of at least $e$ placements ending at value $1$. This position has a Left option since it is not $\le0$. After that move at least one vacancy remains, as the placed stone's group must have a liberty. Thus there were at least $e+2$ vacancies initially. The argument allows arbitrary, even incomparable, intermediate games.

The empty board is isomorphic to its negative by exchanging colors, so cannot equal a positive number. Balance now requires at least two initial stones. This proves $s(e)^2\ge e+4$.

**Heredity.** Deleting any stone on a legal board preserves legality. Each surviving piece of its group contains a neighbor of the deleted stone, by following an old path toward that stone. The other groups retain their liberties. Consequently every subboard formed by keeping a subset of stones is legal. Interleaving the two equal color classes in any order within each class, Black first, reaches a legal balanced board. Another consequence is that an illegal single addition cannot become possible later. We use this observation from [the base proof, §4](base/proof.md) throughout.

## 2. The one imported chain value

Consider the colored graph game in which a player selects a vertex of their color and deletes it and all its neighbors. Equivalently the selected vertices must form an independent set. Components add as games.

For $n\ge1$ let $P_n$ have path
$$
  A_1-B_1-C_1-D_1-A_2-B_2-C_2-D_2-\cdots-A_n-B_n-C_n-D_n
$$
with a leaf $E_i$ at every $B_i$. The $A,B,C$ are Black and the $D,E$ White. Take $P_0=0$. The simultaneous induction in [the base proof, §2, equation (2)](base/proof.md) proves the exact equality
$$
 P_n=\tfrac12-2^{-(n+1)} .
$$
We import this abstract graph lemma. The layout below replaces the lattice construction of the base proof.

Let $H$ be the path $A-B-E$ with colors Black, Black, White. Its Left moves leave $-1$ and $0$, and its only Right move leaves $1$, so $H=1/2$. We will realize
$$
 H+(-P_n)=2^{-(n+1)}, \qquad n=e-1.
$$

The key feature of the layout is the separation between the two kinds of edges. For a pair of Black vertices we can enforce a conflict by one White group with just those two liberties. **This group can go around a corner.** A Black vertex that must conflict with a White vertex can instead use that vacancy as its sole liberty after play. Every edge of the chain can be built using these two rules.

## 3. Five-row tiles

We first describe both parts before the final color exchange. All unspecified cells are X. Here are the tiles, with their vacancies labeled on the right. The two drawings specify the same cells, with letters replacing dots only in the second drawing.

~~~text
 S    B    B*    D      F            S    B    B*    D      F

XXX  XOX  XOX  XXXXX  XXXXX         XXX  XOX  XOX  XXXXX  XXXXX
XXX  X.X  X.X  XOOOX  XOOXX         XXX  XEX  XEX  XOOOX  XOOXX
O.O  O.O  O.O  O...O  O..XX         OAO  OBO  OBO  OCDAO  OCDXX
OXO  OXO  OXO  OXOXO  OXOXX         OXO  OXO  OXO  OXOXO  OXOXX
OOO  OOX  OOO  OOXOO  OOXXX         OOO  OOX  OOO  OOXOO  OOXXX
~~~

The half uses $S\,B^*$ side by side. The chain in reading order uses
$$
 S\, (B\,D)^{n-1}\,B\,F .
$$
The initial $S$ contains $A_1$. The $i$th pair contains $B_i,E_i,C_i,D_i$ and, unless last, **also $A_{i+1}$**. A line break will always fall between $D$ and the next $B$ tiles. A reversed line reflects its entire contents horizontally, including the tiles.

### Reading the liberty constraints

Number tile rows 0 to 4. Call the X below each of $A,B,C$ its gate, and the O below each $D$ or above each $E$ its gate. For now assume the X stones other than gates are connected to a permanently vacant liberty. The layout in §4 will establish this and the stated connections between tiles.

* Each gate is a singleton with the labeled vacancy as sole liberty. For the lower gates the side neighbors in row 3 and the neighbor in row 4 are all of the opposite color. The gate over $E$ has X above and on both sides. Thus only the indicated color can play each vertex.
* The O stones in rows 2 to 4, excluding the gates under $D$, form the ends of the groups that join successive Black vacancies. In $S$ these stones connect around the bottom and touch $A$. In $B$ the left and right portions both touch $B$ and are separated by the X gate and the X at bottom right. In $B^*$ the two portions join along the bottom. In $D$ the two portions touch $C$ and $A$ respectively, separated by the middle column. In $F$ there is just the left portion touching $C$. These descriptions refer to the unreflected tiles.
* Across a horizontal join the facing O portions meet in rows 2 and 3. The turns below make precisely the same connections. Consequently each such group has just two liberties, either $A_i,B_i$ or $B_i,C_i$ (just $A,B$ in the half). No permitted stone can join it. This forbids filling both endpoints.
* An X played at $B$ joins its gate and has just $E$ available for a liberty. Its side neighbors are O. An X played at $C$ or at a noninitial $A$ similarly has just the neighboring $D$ available. The other neighbors apart from its gate are O. The initial $A$ in $S$ joins the live X background above it. Hence the other forbidden pairs are exactly $B_iE_i$, $C_iD_i$, and $D_iA_{i+1}$ where present.

These constraints suffice. For any independent set, gates whose sites are unplayed keep their liberties. The X plays have the liberties just described. An O at $E$ has the vacant $B$ and an O at $D$ has the vacant $C$. The O run above $C,D,A$ in tile $D$, or above $C,D$ in $F$, has the liberty $D$ until that move is played, when it joins the living group there. The O groups connecting pairs retain at least one liberty each. This accounts for all stones, including the background. In particular the initial board is legal, and the check works for sets of any size.

Thus the legal sets of added stones are exactly the independent sets with the indicated colors. Via heredity, every position in the game tree has exactly the options given by the graph deletion rule.

## 4. Folding inside the square

All indices start at zero. Let $s$ be the side and let
$$
 k=\left\lfloor(s-7)/8\right\rfloor,\qquad r=\lceil n/k\rceil .
$$
First take $n\ge1$. We will have $k\ge2$ and $8+6r<s$. Use a top panel of height 7 and a bottom panel of height $6r+1$, both of width $s$, with fully occupied padding between. Give each panel local row numbers. Start both in X, and **exchange colors in the entire bottom panel** once it has been drawn. Until that exchange the following instructions and checks are in the original colors.

**Top.** Place $S\,B^*$ starting at column 1, row 1. Put `.O` at columns 0 and 1 of row 0.

**Bottom.** Put `.O` at columns 0 and 1 of row $6r$. Place $S$ in columns 2 through 4 starting at row 1. Split the $n$ pairs into successive runs of $k$ pairs, with the last run possibly shorter. For run $j$ use rows $1+6j$ through $5+6j$. There are $k$ slots of width 8, with left columns $5+8a$, $0\le a<k$. Use slots from the left on even $j$ and from the right on odd $j$. Reflect each pair horizontally on odd $j$. Thus a short final run starts at the correct end. Unused slots remain X.

For each $j=0,\ldots,r-2$, add **seven O stones** in one column, from row $3+6j$ through row $9+6j$ inclusive. Use column $5+8k$ if $j$ is even and 4 if $j$ is odd. This joins the outgoing $D$ to the next $B$. The outgoing pair is always in a full run, and the incoming pair occupies the same end slot.

Here is a right turn in the original colors. It shows the last eight columns of slots, the turning column and one margin column. The lower pair shown is final. The vertical connection begins and ends at the level of the main vacancies.

~~~text
XOXXXXXX XX
X.XXOOOX XX
O.OO...O OX
OXOOXOXO OX
OOXOOXOO OX
XXXXXXXX OX
XXXXXXOX OX
XXOOXX.X OX
XX..OO.O OX
XXOXOOXO XX
XXXOOXOO XX
~~~

The space marks a column boundary and takes no cell.

### Separation and background

We verify that these instructions meet all the assumptions in §3.

1. A full run ends at column $4+8k$. The turning column to its right has at least one more column outside it since $8k+7\le s$. Column 4 is used for a turn only between runs starting with $j\ge1$, clear of $S$. All left turns have columns 0 and 1 free alongside. At each turn the vertical O segment meets the outer O portion of the outgoing tile and that of the incoming tile. On the incoming $B$ the first two rows at its outer edge are X. On the outgoing $D$ the upper O run is inset one column. The segment touches no other O group or vacancy. Consecutive turns use opposite sides, and turns on the same side have start rows at least 12 apart. Between the five-row runs there is a full separating row with just the one O of the turn. This excludes any extra vertical joins.
2. In each bottom-panel tile every nongate X has a vertical X path to the row above or below the tile. In particular the X stones alongside $E$ go up and the X below the gate of $D$ goes down. In $F$ the extra X columns also reach the exterior. These paths lie in the tile columns. The separating rows in those columns are X. The turn can split a separating row, but each piece reaches an outer margin. An unused slot or an X in a turning column outside its O segment also reaches the margins. For column 4 one uses the left margin beside it, with the initial $S$ treated as a tile. Both outside columns are clear of turns. The full first row of the bottom panel connects the two margins. At its bottom the special two cells occupy only columns 0 and 1, outside the tiles, and the remaining X run reaches the right margin. The top panel has no turn. Its upper X run goes to the right margin. In its $S$, the X stones directly below the special O reach column 0 horizontally. All other nongate X stones in the two top tiles can go vertically to a margin row. The two margins connect via the full last row. Thus in each panel the X neighbor of the corner vacancy belongs to this connected background.
3. At the special corner the O has just that vacancy as liberty. Its neighbor toward the interior of the panel is X (in the top panel this is the first row of $S$). X at the vacancy would capture the O, and O would leave its own group without a liberty. The corner is frozen and keeps the entire X background live. The vacancy and this singleton lie on the exterior edge of the square. The two facing edges of the panels at the padding are entirely background.

The bottom panel therefore realizes $P_n$ before color exchange. After exchange it realizes $-P_n$. Adding occupied padding attached only to the live backgrounds preserves the above check for every set of additions in both panels. The two move sets are independent and the game is their disjunctive sum.

## 5. Fitting and balancing

For $n=e-1\ge1$, take
$$
 t=\left\lceil\sqrt{53n}\right\rceil,\qquad
 s=t+20+\delta,\qquad
 \delta\in\{0,1\},\qquad s\equiv 5n+5\pmod 2 .
$$
We first establish some space bounds. Since $t\ge8$, we have $s\ge28$, $k\ge2$ and
$$
 t\le s-14\le 8k\le s-7,\qquad
 (r-1)k<n\le rk,\qquad 2r\le n+1.
$$
In particular $53(r-1)t\le 53\cdot8(r-1)k < 8\cdot53n\le 8t^2$, so
$53(r-1)<8t$. This gives $8+6r<s$ and the useful estimate
$$
\begin{aligned}
12rs
 &\le 12s+96(r-1)k+168(r-1)\\
 &\le 12s+96n+26(s-20),
\end{aligned}
$$
since $168\cdot8/53<26$. There are $p=s-8-6r$ padding rows.

Count the tiles in their original colors.

| Tile | Width | O | Vacancies |
|---|---:|---:|---:|
| $S$ | 3 | 7 | 1 |
| $B$ | 3 | 7 | 2 |
| $B^*$ | 3 | 8 | 2 |
| $D$ | 5 | 12 | 3 |
| $F$ | 5 | 7 | 2 |

The top panel has 16 O and 4 vacancies including the corner pair. Thus it has $7s-20$ X. The bottom panel after exchange has
$$
  7+7n+12(n-1)+7+7(r-1)+1=19n+3+7(r-1)
$$
X and $5n+1$ vacancies. The $r-1$ turns contribute the term $7(r-1)$. The total vacancy count is $h=5n+5$. Let $x$ be the current X count on both panels. We must add
$$
 L=(s^2-h)/2-x,\qquad 2L=s^2-43n-14s-14r+43
$$
X stones. This is integral by the parity choice. We have
$$
  s^2\ge53n+40s-400
$$
by squaring $s-20\ge\sqrt{53n}$. In particular $s^2\ge53n+20s$, so $2r\le n+1$ gives $2L\ge3n+6s+36>0$. To check capacity, use the earlier estimate on $12rs$ to get
$$
\begin{aligned}
 2(ps-L)
   &=s^2-2s-12rs+43n+14r-43\\
   &\ge (53n+40s-400)-2s-(38s+96n-520)+43n+14r-43\\
   &=77+14r>0 .
\end{aligned}
$$
Place X in the first $L$ padding cells in row-major order, top to bottom and left to right, and O in the rest. Each new X has a path straight up to the live X background. Each new O has a path straight down to the live O background. This proves balance while preserving the game. Heredity supplies the required history.

### Small exponents

For $e=1$, keep the same top panel, choose $s=21$ and use just the bottom row of the bottom panel, with a vacancy, one X, then 19 O. Of the 13 intervening rows fill the first 90 points with X in row-major order, the rest with O. Thus the row immediately above the bottom is entirely O. The bottom corner stays frozen, and both colors have 218 stones. Only $H$ contributes.

For $e=0$ use
~~~text
..XX
XOXX
XOXO
OOOO
~~~
There are seven stones of each color. The left X group has just the corner liberty. The right X group and the O group have just the other vacancy, so neither color can play there. Black alone can play at the corner, retaining the neighboring vacancy as a liberty. This leaves no moves, giving $1$.

This finishes the proof. Existence makes the minimum well defined. No search, certification of finite samples or asymptotic extrapolation enters the theorem.

## 6. Checks and their scope

### Lean

[Lower.lean](lean/Lower.lean) uses a board of type $(\mathrm{Fin}\ s\times\mathrm{Fin}\ s)\to\mathrm{Option}\ \mathrm{Bool}$. True is Black. Adjacency is Manhattan distance one. The test for legality quantifies over all nonempty monochromatic sets closed under adjacency in their color. These are precisely the nonempty unions of groups of that color. Testing them all is equivalent to testing each group. A move changes one vacancy to the designated color, preserves all other cells, and requires legality of the result.

The target game is either zero or $u_e$ with the options in §1. The predicate Loses on a board, target and player says that **all** options in board minus target fail to lose for the next player. A target move uses the opposite color because it is in the negated summand. Recursion terminates by vacancy count plus target rank. Exact is loss for both starters. The theorems vacancy_bound and area_bound check the lower bound directly under these definitions. The theorem reachable constructs a history of Black–White pairs by induction, using preservation of legality under stone deletion.

[Packing.lean](lean/Packing.lean) proves fit for all $n\ge1$. It uses $\lfloor\sqrt{53n-1}\rfloor+1=t$ and $\lfloor(n-1)/k\rfloor+1=r$. It verifies the slot and panel bounds and existence of the balanced fill from the count formulas of §5. This leaves tile counts, geometry, graph correspondence, and the imported chain evaluation as paper arguments.

### Exact graph recovery for finite boards

The literal boards in [cert](cert/) are arrays of strings. [check.py](check.py) checks geometry and balance, finds initial groups and liberties by flood fill, and tests each single addition for suicide and capture. Heredity rules out every failed single addition forever. The checker requires at most one playable color per vacancy. It also checks that no two possible same-color plays are adjacent or touch a common friendly group. Therefore in any set of additions every new group containing an added stone contains **just one** added stone. Otherwise some two consecutive added stones along a path would violate one of the tests.

For a playable point $v$, let $R_v$ be its merged group's liberties after just that play. If it is played as part of a set $T$, the group has liberties $R_v\setminus T$. Forbid $\{v\}\cup R_v$ as a subset of $T$. For every old group with no possible friendly extension, also forbid its full set of liberties. Any other old group, if unmerged, retains at least the point of a possible friendly extension. These tests are necessary and sufficient for legality. Sets containing a permanently unplayable point can be discarded.

The program records the forbidden pairs as graph edges and requires each remaining forbidden set to contain an edge. This checks the absence of additional higher-order constraints. Finally it walks the graph, checking colors, degrees, distinct vertices, all required edges and exhaustion of the vertices. The specified degrees leave no room for extra edges. The resulting graphs are a single Black vertex for $e=0$ and $H$ plus the color reverse of $P_{e-1}$ otherwise. This check uses the graph value lemma for its numerical interpretation.

### A direct check at the first turn

[replay.py](replay.py) checks [the 35 by 35 square](cert/e5.json) and [its strategy](cert/strategy.json) independently of graph recovery and any chain value. It replays setup in row-major order within each color, alternating Black first. On any board it tests legality by flooding each color from all its stones adjacent to vacancies. Every stone is reached exactly when each group has a liberty.

A strategy entry is $[x,o,k,c,w]$. The two masks mark added X and O stones on the original vacancies, indexed in row-major order from bit zero. The target is zero for $k=-1$, otherwise $u_k$. Color $c$ starts in board minus target. A null $w$ claims a loss and requires an earlier certified win for **every** move. Otherwise $w$ specifies one legal move to an earlier certified loss. Use $-1$ for the unique available number move, or a vacancy index for a board move. Induction on entry order verifies these claims. The checker requires losses for both starters at the original board with $k=5$, proving exact $1/32$. The generator uses the graph to find this strategy, but the replay checks options on the actual grid.

[tests.py](tests.py) compares each saved board with the generator, checks additional sizes, and tests rejection of damaged data. In particular the bend mutation moves one stone out of its vertical group while preserving balance. These regression tests supplement the proof.
