# Every dyadic rational occurs in two-dimensional NoGo

**Theorem.** For every integer $p$ and every nonnegative integer $e$, there
is a legal position of normal-play NoGo on a finite square grid with
equally many black and white stones and game value $p/2^e$. The position
is reachable by alternating play from the empty board, Black first.

This answers the denominator question in R. J. Nowakowski,
[*Unsolved problems in combinatorial games*, B12, p. 75](https://library.slmath.org/books/Book71/files/GONC6-04.pdf#page=21).
Black (X) is Left, white (O) is Right. Adjacency is orthogonal. A move
places a stone of one's own color on a vacancy. Afterward each connected
component of either color must have an adjacent vacancy. There are no
passes or removals, and inability to play loses. We use both players'
options at each position, as in ordinary game valuation.

The proof uses a chain of blocks. The value of the chain approaches
$1/2$ from below, with the gap halving at each step. A second chain with
colors exchanged subtracts its value. The proof is independent of the
finite certificates.

## 1. Short-game conventions and estimates

Here are the order facts used below, including how we handle options
which need not be numbers. In a sum, move in one summand. Negation
swaps the roles of the two players throughout. Write $G\ge H$ when
Left wins playing **second** in $G-H$. Write $G=H$ for the two weak
inequalities, and $G>H$ for $G\ge H$ and $G\not\le H$.

Copying in the other component wins second in $G-G$. A second-player
Left strategy against Right in each of two summands combines by answering
in the summand played in. A pair $H-H$ may also be cancelled in such a
test. To remove it from a winning strategy, play out any moves the
strategy makes there against copying replies until the strategy plays
in the remaining game. It must do so, since all games are finite and
each such copy is legal. These arguments give transitivity (combine
$G-H$ and $H-K$ and cancel), translation invariance in both directions,
and addition of inequalities. In particular one may replace equal
components inside sums. Exchanging players reverses the order.

By considering the first move and using determinacy of finite play,

```math
G\ge H\quad\Longleftrightarrow\quad
\text{no }G^R\le H\text{ and no }H^L\ge G.\qquad\text{(1)}
```

For example, after Right goes to $G^R-H$, Left loses moving first
precisely when Right wins second there, i.e. when $H\ge G^R$.
The other kind of move is in $-H$. Reversing the comparison gives the
test for $G\le H$. In particular a game with a Left move to a game
$\ge t$ cannot be $\le t$. The dual assertion holds for Right.

Use the canonical short games for dyadics. Zero is empty. A positive
integer has just its predecessor on the left and a negative integer
just its successor on the right. For $q$ of reduced denominator $d>1$
the two options are $q-1/d$ and $q+1/d$. These definitions terminate by
reducing the denominator, then the absolute integer. They respect
ordinary order. Indeed, for $`a<b`$, all $a^L$ are smaller than $b$ and
all $b^R$ larger than $a$, giving $a\le b$ by (1) and induction on the
sum of construction depths. Also $a^R\le b$ or $b^L\ge a$, since the
finer denominator gives a step no larger than the gap. For two integers
use the left step of $b$ if $b>0$ and otherwise the right step of $a$.
This rules out $a\ge b$ by the same induction.

Negation of a dyadic is clear by recursion. For addition, induct on
the same depth sum. The options of the game $a+b$ have ordinary values
by induction, strictly on the appropriate sides of the arithmetic sum
$z$. Whenever $z$ has a canonical left option, the game has a Left move
of value at least $z^L$. Use a summand of largest denominator if either
is nonintegral (the reduced denominator of $z$ divides that denominator),
or a positive summand if both are integers. The dual statement holds
for a canonical right option. Thus (1) proves equality with $z$.

Use $G\succeq r$ to mean $G>t$ for **every dyadic** $`t<r`$, and
$G\preceq r$ for $`G<t`$ for every dyadic $t>r$. Write $G\approx r$ for
both. These bounds add, by taking dyadics sufficiently close on the
indicated sides and adding the strict inequalities. In particular
$G\approx r$ allows infinitesimal differences. We will use three
immediate consequences of (1).

* A Right reply to a game $\preceq r$ rules out the preceding position
  being $\ge t$ for any $t>r$. A Left reply to a game $\succeq r$ rules
  out its being $\le t$ for any $`t<r`$.
* To prove $G\succeq r$, it suffices that no Right option is $\le t$
  for any $`t<r`$, and that there is a Left option $\succeq r$. Indeed,
  this Left option rules out both $G\le t$ and $G\le t^L$. The dual
  test proves $G\preceq r$.
* The game $`\ast=\{0\mid0\}`$ satisfies $\ast\approx 0$.

## 2. A colored path with leaves

In a graph of Left and Right vertices either player may select one
remaining vertex of their color. This deletes that vertex **and its
neighbors**, with no further deletions. Disconnected parts add. A block
$T$ is a path $A-B-C$ of three Left vertices with a Right leaf $E$
attached to $B$. A separator $D$ is one Right vertex. Juxtaposition
joins successive spine vertices by edges, never adding any edge to $E$.

Our main graph is $P_n=(TD)^n$, with $P_0=0$. For example its first
two blocks look as follows.

~~~text
  E       E
  |       |
A-B-C-D-A-B-C-D
~~~

We prove
```math
P_n=x_n,\qquad x_n=\tfrac12-2^{-(n+1)}.\qquad\text{(2)}
```

### End conditions

Start with $n\ge1$ blocks separated by single $D$'s. Choose the
following conditions independently at the two ends.

| Symbol | Change at that end |
|---|---|
| $F$ | Keep the full block. |
| $M$ | Remove just its outward Left vertex ($A$ at the left end, $C$ at the right). |
| $D$ | Keep the full block and append a terminal Right separator. |

Write $G_n(f,g)$ for the result. Reflection interchanges $f,g$.
In particular $P_n=G_n(F,D)$. Put $Z_n=G_n(M,D)$,
$U_n=G_n(M,M)$, $a_F=1/2$, $a_M=a_D=0$.

One other fragment is needed. For $k\ge1$, take $G_k(f,F)$ and append
$D-A$ at the right (a single Left vertex after the separator). This is
$H_f(k)$. In particular the left end retains condition $f$ even if
there is only one block. For $k=0$ the conventions are

```math
H_F(0)=1,\qquad H_M(0)=0,\qquad H_D(0)=\ast,
```

the games of a single Left vertex, no vertices, and a Right–Left edge.

We prove (2) simultaneously with

```math
\begin{aligned}
G_n(f,g)&\approx a_f+a_g &&(f,g\in\{F,M\}),\\
U_n&\not\le 0,\qquad Z_n=0,\\
H_f(n)&\succeq a_f &&(f\in\{F,M,D\}).
\end{aligned}\qquad\text{(3)}
```

At each $n$ prove the first line and the assertion about $U_n$, then
$Z_n$, then $P_n$, then the $H$ bounds. The $k=0$ conventions and
$P_0=0$ start the induction.

### What a move leaves

Orient the chain with end $f$ on the left. In the block under
consideration let $k$ be the number of earlier blocks and $j$ the number
of later blocks, so $k+j=n-1$. These are all the cuts.

* **Right at $`E`$** removes $`B`$ and leaves $`H_f(k)+H_g(j)`$.
* **Right at an internal $`D`$** between blocks $`i`$ and $`i+1`$ removes
  the flanking $`C,A`$ and leaves $`G_i(f,M)+G_{n-i}(M,g)`$.
  At a terminal $`D`$ the condition there simply changes to $`M`$.
* **Left at $`B`$** leaves $`I_f(k)+I_g(j)`$. Here $`I_f(k)=G_k(f,D)`$
  for $`k>0`$, since the preceding separator survives. At $`k=0`$ the
  value is $`0`$ for $`F,M`$ and $-1$ for $`D`$ (isolated separator).
  We need no value formula for $`I_D(k)`$ with $`k>0`$. Right can play
  its final separator to leave $`Z_k`$ by reflection.
* **Left at $`A`$** removes $`B`$ and the preceding separator if present,
  leaving the isolated Right leaf $`E`$. The result is
  ```math
  J_f(k)-1+H_g(j),\qquad
  J_f(0)=0,\quad J_f(k)=G_k(f,F)\quad(k>0).
  ```
  This move is absent when $k=0,f=M$. Left at $C$ uses the same
  formula after reflection.

For $j>0$, in $H_g(j)$ Right can play the separator just before the
single final Left vertex, leaving $G_j(g,M)$. This reply will be
used even when $H_g(j)$ is far from a number.

### Full and missing ends

First take $`f,g\in\{F,M\}`$ and $r=a_f+a_g$. For one block, $G_1(F,F)$
has Left options of value 0 and Right option 2, so equals 1.
$G_1(F,M)$ has Left options $-1,0$ and Right option 1, so equals
$1/2$. Finally $U_1=\ast$. These comparisons also follow directly
from (1).

For $n\ge2$, an internal $D$ move leaves a sum $\approx r$ by induction.
An $E$ move leaves a sum $\succeq r$. Thus no Right option is $\le t$
for $`t<r`$ and the internal $D$ provides an option $\preceq r$.

For Left, a $B$ move gives at most $r$, since $I_F(k)$ is $P_k$
and $I_M(k)=0$. For an $A$ move, $J_f(k)\preceq a_f+1/2$.
If $j>0$, Right can reply as above, giving an upper bound
$a_f+1/2-1+a_g=r-1/2$ in the sense of $\preceq$ on the result of
the reply. If $j=0$, $H_g(0)$ equals 1 for $F$ and 0 for $M$,
so the original option is $\preceq r$. Reflection handles $C$.
This excludes every Left option $\ge t$ for $t>r$.

If either end is full, orient it on the right and play $A$ of the
last block. The surviving $+1$ and $-1$ cancel, leaving
$G_{n-1}(f,F)\approx r$. With both ends missing, playing any $B$ gives exactly
zero and hence $U_n\not\le0$. These Left options and the internal $D$
option give both bounds by Section 1, as required.

### One missing end and one terminal separator

For $Z_n$ we check equality to zero directly. Each internal $D$ leaves
$U_i+Z_{n-i}$ with the missing end on the left, and the terminal $D$
leaves $U_n$. None is $\le0$. An $E$ option leaves
$H_M(k)+H_D(j)$. If $k>0$, Left can take the final single Left vertex
of $H_M(k)$, leaving $G_k(M,F)+H_D(j)>0$ by (3). If $k=0$ the first
component vanishes. The corresponding move in $H_D(j)$ gives $P_j$
for $j>0$, and for $j=0$ the edge has a Left move to zero.
So no Right option is $\le0$.

A $B$ option gives $0+I_D(j)$, either $-1$ or admitting a Right
reply to zero. For $A$ with $f=M$, one has $k>0$ and
$J_M(k)\approx 1/2$. Right replies in $H_D(j)$ to zero, using $Z_j$ if $j>0$ or
the edge if $j=0$. This leaves a negative game after the isolated
leaf is included. For the reflected move with $f=D$, $J_D(k)=P_k$.
If $j>0$ Right replies in $H_M(j)$ to $U_j\approx0$, again leaving
a negative game. If $j=0$ the option itself is $`P_k-1<0`$.
This excludes every Left option $\ge0$, proving $Z_n=0$.

### The exact chain value

For $P_n$, $n\ge1$, every separator move gives a game $\approx1/2$,
using $Z=0$ on the remaining side of an internal separator.
In particular the **first** separator gives exactly $G_1(F,M)=1/2$
plus zero. Each $E$ option is $\succeq1/2$. Thus no Right option
is $\le x_n$.

A $B$ option gives $P_k+I_D(j)$. When $j>0$ Right can reply to
$P_k$ and when $j=0$ the option itself is $P_k-1$. Both bounds
are strictly below $x_n$. For $A$ oriented with $f=F$,
$J_F(k)\preceq1$ and Right can reply in $H_D(j)$ to zero, giving
a result $\preceq0$. For the reflected move with $f=D$,
$J_D(k)=P_k$. If $j>0$ Right can reply in $H_F(j)$ to
$G_j(F,M)\approx1/2$, giving a result $\approx x_k-1/2$.
If $j=0$ the Left move gives precisely $P_{n-1}$. In the original
orientation this last move is $C$ of the first block. Consequently
no Left option is $\ge x_n$.

The canonical options of $x_n$ are $x_{n-1}$ and $1/2$. We have
exhibited those exact moves in $P_n$, so $P_n\not\le x_{n-1}$
and $P_n\not\ge1/2$. Together with the exclusions, (1) proves (2).

### Closing the induction on the auxiliary fragments

Prove $H_f(n)\succeq a_f$ for $F,M$ first and $D$ last. Left can
take the final single Left vertex to obtain $G_n(f,F)$, which is
$\succeq a_f$ (for $f=D$ use $P_n$). Fix a dyadic $`t<a_f`$.

* Right at the separator just before this single vertex leaves
  $G_n(f,M)\succeq a_f$, using $Z_n=0$ if $f=D$.
* An internal separator between blocks leaves
  $G_i(f,M)+H_M(n-i)\succeq a_f$. If $f=D$, playing the initial
  terminal separator leaves $H_M(n)\succeq0$.
* Playing an $E$ with $k$ earlier and $j$ later blocks leaves
  $H_f(k)$ and a fragment starting $C-D$, followed by the remaining
  $j$ blocks with their separators, and ending at the single Left
  vertex. Left plays that first $C$, deleting the following $D$.
  The reply gives $H_f(k)+H_F(j)\succeq a_f+1/2$. For $j=0$
  the path before the reply was just $C-D-A$.

Hence no Right option is $\le t$. The test in Section 1 completes
the induction. In particular the numbers in (2) are exact.

## 3. Realizing the chain on a square lattice

Use the following six rows of width $6n$, $n\ge1$. Each expression
in parentheses is repeated $n$ times. Rows are numbered 0 through 5,
columns from 0. The first character of both rows 2 and 3 is then
**changed from O to X**, only in the first copy.

~~~text
0   .O followed by (6n-2) copies of X
1   (XXXXXX)
2   (OXOXOO)
3   (OX.XOO)
4   (.O.O..)
5   (XOXOXO)
~~~

For example, the two-block panel **after** the change is

~~~text
.OXXXXXXXXXX
XXXXXXXXXXXX
XXOXOOOXOXOO
XX.XOOOX.XOO
.O.O...O.O..
XOXOXOXOXOXO
~~~

For now take all exterior sides as board edges. The dot in row 0
is frozen. X there would capture the O immediately to its right, and
O there would leave that group without a liberty. The X background
containing row 1 always has this liberty.
In each six-column block the four dots in row 4 are $A,B,C,D$ in
order. The dot in row 3 over $B$ is $E$.

Here is the complete liberty check. For any set of additional stones,
the resulting board is legal exactly when they select vertices of the
specified colors forming an independent set in the chain.

1. The row 5 stones under $A,B,C,D$ are isolated, each with just
   the dot above it as liberty. The O above $E$ in row 2 is likewise
   isolated with sole liberty $E$. Thus $A,B,C$ can only be X and
   $D,E$ only O. Using the wrong color strands the corresponding stone.
2. Each O in row 4 between $A,B$ or between $B,C$ forms a vertical
   two-stone group with the O directly below it. Its only liberties
   are the two flanking dots in row 4. This forbids $AB$ and $BC$.
   Once played, the X at $B$ joins its bottom stone and has only $E$
   as a possible liberty. The same holds for $C$ with $D$, and for
   each $A$ after the first with the preceding $D$. This forbids
   exactly the remaining edges required by the graph. The first $A$
   instead joins the permanently live X background.
3. Conversely, under these restrictions the isolated bottom stones
   and the O above $E$ retain their liberties until their point is played.
   Played X stones have the liberties just described. An O at $E$
   has $B$ vacant and an O at $D$ has at least $C$ vacant. The
   two-stone O groups have a vacancy by independence. The remaining
   O groups in rows 2 and 3 are above $C,D$ and, where present,
   the next $A$. Each has a liberty at $D$ if unplayed, and otherwise
   is joined to the live O there. All remaining X stones above row 4
   belong to the background. This accounts for every group.

In particular the initial position is legal. A move selects exactly
an unused vertex with no selected neighbor. Keeping track of selectable
vertices is exactly the deletion rule in Section 2, since occupied
points persist. The panel therefore has value $x_n$.

For the single-panel certificate of value $7/16$, use $n=3$.
Rows 0 through 5 have 57 X, 35 O and 16 vacancies in all
(the general counts are $19n,12n-1,5n+1$). Add 12 full rows above.
The first 119 points in column-major order from the top left are O,
the rest X. Each color in the padding is connected down to its own
color in row 0. The O padding only enlarges the group with the frozen
point as sole liberty. The count is now 154 of each color.
Section 4 gives a separate construction for general values.

## 4. Joining panels and balancing the square

An inverted panel exchanges X and O and has value $-x_n$. In the
description below, a panel's **background color** means the color
of its row 1.

Take $k\ge1$ pairs of panels in the order
positive length $n$, inverted length $m$, repeated $k$ times.
Here length counts blocks. Use either $n=m+1$ with $m\ge1$ or
$n=m=2$. Give each panel a full extra row of its background color
immediately above row 0. Call it the cap. Align all seven rows.
Between every two successive panels insert two occupied columns.
If their background colors are $b,c$ respectively, the two columns
read $bc$ in each row from the cap through row 4, and $bb$ in row 5.

The width so far is $W=6k(n+m)+2(2k-1)\ge20$. There are
$h=k(5n+5m+2)$ vacancies. If $W$ and $h$ have different parity
append one full column of the last background color at the far right,
including in row 5. Denote the new width by $N$ (otherwise $N=W$).

We check the boundaries explicitly.

* Each cap connects to its own background and there are no new
  vacancies. Around each frozen hole all additional neighbors are
  of the background color. Its opposing singleton still has just this
  liberty. Thus the hole stays frozen and the background stays live.
* At the right of a panel of background $b$ the adjacent extra
  column is entirely $b$. The last bottom stone of that panel is
  of the opposite color, so is still isolated. The terminal $D$
  still has to be of that opposite color, and its neighboring $C$
  still depends on $D$. The adjacent column of $b$ is permanently
  live through the cap.
* At the left of the next panel the added neighbor of the first $A$
  has its own background color $c$ and is connected to that live
  background. The adjacent bottom stone in the gap has color $b$,
  so the bottom stone under this $A$, of color $c$, stays isolated.
  The two bottom stones of the gap join the live column of $b$.
  The optional far-right column has the same effect as the first
  column of a gap on the panel to its left.

Thus each vacancy retains exactly the constraints verified in Section 3.
In particular none of the groups with a required single or paired liberty
acquires a new route to safety. The panels give the disjunctive sum
$k(x_n-x_m)$.


Complete the square with $s=N-7$ rows above the caps. If there are
currently $b_X$ stones of color X, put
```math
L=(N^2-h)/2-b_X
```
X stones in the first $L$ places of the padding in column-major order,
top to bottom within columns, left to right. Fill the rest with O.
The count is integral by parity. Each color needs at least
$N^2/2-7N\ge s$ additional stones, since at most $7N-h$ stones of
either color were present. Thus the leftmost padding column is entirely
X and the rightmost entirely O. Each added stone is connected
horizontally to the corresponding outer column, which meets a cap of
its own color. Both padding colors therefore have permanent liberties,
and the caps separate them from all constrained groups. The board is
balanced and its game is unchanged.

For $p>0$ replace $(p,e)$ by $(2p,e+1)$ as necessary until $e\ge3$.
Set $k=p$, $n=e-1$, $m=e-2$. The resulting value is
```math
k(x_n-x_m)=k(2^{-(m+1)}-2^{-(n+1)})=p/2^e.
```
For a negative numerator exchange the two colors of the board for
the corresponding positive number. For zero take $n=m=2$, $k=1$.
In particular $k=1,n=3,m=2$ gives a $33\times33$ square of value
$7/16-6/16=1/16$. The construction is implemented by
$\texttt{dyadic}(p,e)$ in [generate.py](generate.py).

Finally, deleting a stone on a legal board preserves legality. Every
surviving fragment of its group contains a neighbor of the deleted
stone (follow a path to it in the original group). All other groups
keep their liberties. Hence every subset of the stones is legal,
so any alternating order of the two equal color classes, Black first,
reaches the stated position. This observation also appears in
[Burke, Davies and Tennenhouse, §2, p. 7](https://arxiv.org/pdf/2611.33127#page=7).
This proves the theorem. In particular the reduced denominators on
two-dimensional boards are unbounded.

## 5. Independent finite checks

The argument above does not require software. The following describes
precisely what the additional certificates prove.

### Direct board comparisons

[check.py](check.py) checks [the small square](cert/small.json) and
[the three-block square](cert/chain.json). Each history is a list of
zero-based row-major points. The checker replays it from empty with the
majority color first, X first for a tie. It tests legality by spreading
from all stones next to a vacancy along edges of the same color. A whole
group is reached exactly when it has a liberty.

Each strategy entry is an array of four fields. The word fills the
initial vacancies in row-major order. The integer gives $16q$ for a
canonical dyadic $q$ in $[0,1]$. The side X asks whether $G\le q$,
the side O whether $q\le G$. A null last field affirms the inequality
and must have *all* challenges refuted earlier. Any other last field
refutes the inequality and specifies one earlier affirmed challenge,
either a zero-based index in the word or the string “q” for a number
move. On the X side the challenges are $q\le G^L$ and $q^R\le G$.
On the O side they are $G^R\le q$ and $G\le q^L$. All are generated
by the checker. Induction on file order using (1) proves every entry.
The two root inequalities must both be affirmed. The file-generating
program instead searches for second-player wins in a difference
using bit sets and tests only groups affected by a move.

### Reconstructing the abstract game from the board

[graph_check.py](graph_check.py) checks the three-block square and
[the unit fraction square](cert/unit.json). It tests the original
components and liberties, color counts, every possible single action
and every pair of legal single actions. Construct the compatibility
graph with the single actions as vertices and legal pairs as edges.
By the deletion argument every legal set of added stones is a clique.
The converse is tested by verifying legality of every maximal clique,
since every clique extends to a maximal one and legality is hereditary.

The enumeration branches on a vertex among the candidates adjacent
to all chosen vertices. After including it, intersect the remaining
candidates and previously skipped vertices with its neighborhood.
After that branch, skip it. Every maximal extension uses some candidate
unless the current clique is already maximal or an earlier skipped
vertex is needed. In particular for each maximal clique, following
its vertices and skipping all others reaches a leaf with neither
candidates nor compatible skipped vertices. These are exactly the
leaves tested.

The resulting game is therefore the independent-set game on the
complement graph. The checker compares its shape with Section 2
and splits it into connected components. For each component it
evaluates play in the component minus the stated number by recursive
win/loss with both starters. Each move removes a closed neighborhood
or moves to a canonical number option. Both starts must lose.
Consequently the sum of the stated values is the board value. There
is no assumption of pairwise sufficiency for NoGo in general.

A separate Lean kernel computation for the small square is described
in [lean/faithfulness.md](lean/faithfulness.md).

