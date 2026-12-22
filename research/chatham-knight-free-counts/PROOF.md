# Two questions on knight-free chessboards

Both questions admit exact answers for every positive height and width.
The arguments below are **hand proofs**. The program checks in the last
section are independent tests, with no role in the deductions.

## Source and conventions (citation)

Doug Chatham, [*How many mutually non-attacking, non-knight pieces can we
place on an m × n chessboard?*](https://reference-global.com/download/article/10.2478/rmm-2026-0002.pdf),
*Recreational Mathematics Magazine* 13 (22), 2026, pp. 21–30,
DOI 10.2478/rmm-2026-0002, §5, [p. 29](https://reference-global.com/download/article/10.2478/rmm-2026-0002.pdf#page=9),
items 2 and 3 (line breaks normalized) asks

> 2. As mentioned in Section 4, given that the knight-free capacity of an m × n board is c, how many ways are there to place c pieces on the board so that no piece attacks another? Also, how many of those arrangements include pieces other than pawns?
> 3. What is the maximum number of mutually non-attacking (non-knight) pieces if the pawns are all the same color?

We follow §§1 and 4 (pp. 21–22, 26–29). Rows increase downwards from
1 to m, columns to the right from 1 to n. One piece at most per square.
White pawns attack one row up and one column sideways in either direction,
black pawns one row down and one column sideways. Bishops attack on
diagonals, rooks along rows and columns, queens in both ways, kings at
Chebyshev distance one. An attack in either direction, even between like
colours, is forbidden. There is no promotion or restriction on starting
squares. A line attack would already hit the first occupied square on the
ray, so intervening pieces cannot rescue a placement.

In item 2 we count knight-free arrangements, as in §4. The board is fixed.
The six labels are white pawn, black pawn, bishop, rook, queen and king. Only pawns have a colour
choice, as confirmed by the six choices on one square on p. 26. No pieces
of the same type are distinguished. Allowing knights in the arrangements,
quotienting by reflections or distinguishing colours of non-pawns would
change the question. In item 3 fixing white gives the same maximum as
fixing black by reversing the rows and exchanging pawn colours.

## 1. One pawn colour (hand proof)

The maximum is
```math
F(m,n)=\max\{n\lceil m/2\rceil,\ m\lceil n/2\rceil\}.
```
Fill all odd rows or all odd columns with white pawns for the two lower
bounds. Replace each king, queen and bishop by a white pawn. This can
only delete attacks. Keep rooks. Each rook has its row and column to
itself. Two white pawns cannot be unit diagonal neighbours, since the
lower one would attack the upper one.

The upper bound uses only a relaxation of the rules, namely these two
conditions. A rook is alone in its row and in its column, and no two
pawns are unit diagonal neighbours. Transposing the board preserves both.
Full legality need not survive transposition. A white pawn at (1,2) and a
rook at (2,1) are legal, but after transposing the pawn attacks the rook.
In what follows the placements are those after replacement. Without rooks the
maximum is the independence number of the direct product of two paths, which is
known (Jha and Klavžar, *Ars Combinatoria* 50 (1998) 53–63, Theorem 3.3 in the
authors' preprint). The argument here covers rooks as well.

Take two consecutive parallel lines of length s. A rook leaves at most
s pieces, one on its own line and at most s−1 on the other. Without
rooks, alternating between the lines as the position advances gives two
disjoint paths of length s in vertices. Consecutive vertices cannot both
be occupied. Each path holds at most ⌈s/2⌉ pieces by pairing successive
vertices. For odd s, attaining this requires occupying precisely the odd
positions, since the necessary separating gaps use all the other vertices.
Thus the strip bound is 2⌈s/2⌉. For odd s equality forces white pawns
on both lines at every odd position and emptiness elsewhere.

This also checks the thin boards directly. A single line of length s
holds s pawns and has only s squares. On a 2 by s or s by 2 board the
rook case gives at most s and the two paths give at most 2⌈s/2⌉.
Filling both squares at odd positions attains the latter, including
s = 1, 2. These are exactly F.

Pair rows when m is even, obtaining at most m⌈n/2⌉, and pair columns
when n is even to get the transposed bound. For two odd sides take
m ≥ n by symmetry. Removing two rows while m > n costs at most n+1,
exactly the decrease in F = m(n+1)/2. It remains to bound an odd square.

For side s ≥ 3 remove the last two columns and then the first two rows
of the remaining rectangle. The bounds are s+1 and s−1. Equality in
both would put white pawns at (3,s−1) and (2,s−2), a forbidden pair.
For s = 3 these are (3,2) and (2,1), including the one-position strip.
Thus the cost is at most 2s−1, exactly
$s(s+1)/2-(s-2)(s-1)/2$. Induct from the single square.

## 2. Counting with both pawn colours

### Formulas and notation (hand results proved below)

Write $m=3a+r$, $0\le r\le2$, $k=2a+r$, and
$b=\lfloor n/2\rfloor$. Let C be capacity, A the number of
arrangements at capacity and N the number containing a non-pawn.

* On a single square $(C,A,N)=(1,6,4)$. On any other single line
  of length s the triple is $(s,3^s,3^s-2^s)$. All squares are filled
  and only bishops and either pawn can occur.
* For m = 2 and n ≥ 2 the triple is $(2n,1,0)$. Every square has
  an occupied unit diagonal neighbour, row mate and column mate. Only
  outward pawns work.
* In what follows m ≥ 3, n ≥ 2. For **odd n**, N = 0.
  At m = 3, $C=2n+1$ and $A=2\cdot4^{b+1}$.
  For m ≥ 4,
  ```math
  C=kn+2-r,\qquad
  A=\sum_d M_m(d)\,2^{(b+1)(m-2-3d)}.
  ```
  At n = 3 sum over $0\le d\le\lfloor(m-2)/3\rfloor$.
  At n ≥ 5 take just $d=m-2a-2$.
  To obtain $M_m(d)$, list the even and odd members of
  $`\{3,\ldots,m-2\}\setminus\{4,m-3\}`$ separately in order.
  For list lengths e and o put
  ```math
  f(l,0)=1,\quad f(l,j)=\binom{l-2(j-1)}j\quad(j>0),\qquad
  M_m(d)=\sum_{j=0}^d f(e,j) f(o,d-j).
  ```
  A top argument smaller than the bottom gives zero.
* For **even n**, $C=kn,\ A=(P+E)^2,\ N=A-P^2$.
  P counts pawn-only choices on one checkerboard colour, E additional
  choices on that colour involving a bishop.

| r | P | E at b = 1 | E at b ≥ 2 |
|---|---|---|---|
| 2 | 1 | 0 | 0 |
| 1 | $(ab+1)2^b$ | $a+1$ | 0 |
| 0 | formula below | $5\binom{a+1}2$ | 4 if a = 1 or b = 2, otherwise 0 |

For r = 0 put $G=\sum_{j=1}^{b-1}4^j$ and
$H=\sum_{j=1}^{b-1}(j-1)4^j$, with empty sums zero. Then
```math
P=4^b\left[a+\binom a2 b^2-(a-1)\binom{b-1}2\right]
+a+1+2aG+(a-1)H.                                      \tag{1}
```
The geometric sums are $(4^b-4)/3$ and $((3b-7)4^b+16)/9$
respectively, as follows by taking successive differences.

### Seven rows in particular (hand specialization)

| width | C | A | N |
|---|---|---|---|
| 1 | 7 | 2187 | 2059 |
| 2 | 10 | 81 | 45 |
| 3 | 16 | 1056 | 0 |
| even n ≥ 4 | $5n$ | $(n+1)^2 2^n$ | 0 |
| odd n ≥ 5 | $5n+1$ | $2\cdot4^{(n+1)/2}$ | 0 |

Here a = 2, r = 1. The odd-width list is {3,5}, giving one empty
selection and two singleton selections. At width three this gives
$4^5+2\cdot4^2$, and at larger odd widths only singletons survive.

**Citation and comparison.** These capacities agree with Chatham,
Proposition 4 (p. 26). Section 4 gives the thin boards, Proposition 5
the even-width r = 2 case, and Propositions 6–8 the odd-width totals
for heights 3, 4, 6 (pp. 27–28). Proposition 9 (p. 29) gives two
construction families on seven rows. Its printed piece count $8b+4$
does not match those constructions or Proposition 4. The four-row part
has $6b+4$ pieces and the other occupied rows add $4b+2$, giving
$10b+6$. We count at this capacity. The arguments below rederive
the needed bounds and do not assume completeness of those constructions.

### 2.1. Two columns and the capacity principle (hand proof)

Restricting to any subrectangle preserves legality. In particular, if
a partition's individual upper bounds sum to an attained total, every
part must attain its own bound.

In an m by 2 strip a rook or queen leaves at most m pieces. Otherwise
consider the two checkerboard colours separately. Each follows a zigzag
with one square in each row. Three consecutive occupied sites on one
zigzag are impossible. The middle piece would attack at least one
neighbour, even if it were a pawn. Group the rows into $a$ triples and
$r$ final rows. Thus each zigzag holds at most k, and the strip at most
2k, which exceeds m. Filling the first two rows of each triple with
white then black pawns and filling the remainder similarly attains the
bound for two columns and for every even width by repetition.

In an optimal even-width board each successive disjoint pair of columns
is therefore full to its bound. Each zigzag has two occupied sites per
triple and all remaining sites occupied. A king anywhere in a triple
would leave at most three pieces in that 3 by 2 rectangle, since it
excludes the other three sites of a 2 by 2 square containing it.
Four are needed. In the remainder a king would have an occupied
horizontal neighbour. Thus only pawns and bishops remain. They attack
solely within one checkerboard colour. Left-right reflection exchanges
the colours and preserves pawn directions at even width. Hence their
counts multiply to give the squares in the formulas.

### 2.2. Three columns (hand proof)

For m ≥ 4 the bound will be 2m+2. A rook or queen leaves at most
$1+2(m-1)$, so exclude them in studying that bound and equality.
Let $x_i$ record whether either outside square of row i is occupied
and $y_i$ whether its centre is occupied, both as zero-one variables.
With rooks and queens excluded, no occupied site can have unit diagonal neighbours
both above and below. Thus for $`1<i<m`$
```math
y_i=1\implies x_{i-1}x_{i+1}=0,\qquad
x_i=1\implies y_{i-1}y_{i+1}=0.                              \tag{2}
```
Every occupied internal centre needs a zero of x next to it. Each zero
can serve at most two centres. If $`D=\{i:x_i=0\}`$ has d members,
the piece count is at most
```math
2(m-d)+2+2d=2m+2.
```
Equality requires both outside squares at every row outside D and
both end centres. Each zero must serve two **internal** centres,
each served exactly once. Consequently the occupied centres are exactly
```math
Y=\{1,m\}\cup\bigcup_{i\in D}\{i-1,i+1\}.
```
Here are all conditions on D.

1. Its elements lie between 3 and m−2. Two cannot differ by 2, since
   the intervening centre would then have two adjacent zeros.
2. Neither 4 nor m−3 can occur. For instance 4 would give centres
   1 and 3 on either side of the occupied outside row 2.
3. Two elements cannot differ by 4. The two centres between them
   would flank an occupied outside row midway between the elements.

Conversely these conditions suffice. Every occupied internal centre has one
missing and one occupied adjacent outside row. An end centre has an
occupied outside row next to it. Two occupied centres at distance two
must be the neighbours of a single member of D. Indeed the alternative
sources would be two members at distance four, an excluded member
4 or m−3 with an end centre, or two end centres (impossible for m ≥ 4).
So (2) holds. Choose each pawn to face away from any occupied diagonal
neighbour, freely if there is none. This proves attainability, including
D empty. Within either parity list the allowed indices must be at least
three places apart, since only endpoints were deleted from the lists
of consecutive numbers of that parity. Subtracting $2(h-1)$ from the
h-th chosen index bijects j such indices with ordinary j-subsets of
a list of length $l-2(j-1)$. This proves the formula for $M_m(d)$.

Every occupied centre has a unit diagonal neighbour, hence is a forced pawn.
An outside square with such a neighbour is also forced. An outside
square without one cannot be a bishop. There is a row two away in
at least one direction, and it cannot be missing since then the
intervening centre would be occupied. The other outside column at
that distance blocks a bishop. Nor can it be a king. In the end rows
the centre is occupied, and in an internal row the two vertically
adjacent sites cannot both be absent by the distance-two exclusion
on D. Each of the $2+2d$ centres forces one distinct adjacent outside
row by (2). Exactly $m-d-(2+2d)=m-2-3d$ outside rows therefore have
two pawn choices per outside square. This proves the width-three count.

For m = 3, a rook or queen leaves at most five pieces. On one checkerboard
colour the outside rows 1 and 3 together with centre 2 contribute at
most four. Occupying centre 2 would lower that to at most three by
(2). On the other colour the two sites in outside row 2 and centres
1, 3 contribute at most three, since occupying both centres excludes
both outside sites. Equality at seven requires full outside columns
and just one end centre. The centre and outside row 2 are forced
pawns. The corner squares each allow either pawn but have a vertical
neighbour and a bishop diagonal to another occupied corner. Thus
each of the two patterns has four independent binary choices.

### 2.3. Odd widths greater than three (hand proof)

Partition into one triple of columns beginning at any odd column
and pairs on both sides. For m ≥ 4 this bounds the total by
$2m+2+(b-1)2k=kn+2-r$. To see it is attained, repeat the three-column
pattern, identifying the last column with the next first column.
All odd columns have the same outside rows, all even columns the same
centres. A pair contributes $(m-d)+(2+2d)=m+2+d$. Choose
$d=2k-m-2=m-2a-2$, using $`D=\{3,6,\ldots,3d\}`$ (empty if d = 0).
Indeed d is nonnegative, the last element when present is m−6, m−4
or m−2 for r = 0, 1 or 2 respectively, and the spacing rules hold.
The pawn directions are consistent since the neighbouring occupancy
seen on either side is identical. Pawn attacks reach only one column
away.

Conversely, every such triple in an optimum is tight. Consecutive
triples share an entire outside column, which determines D and hence
Y. They all give the same pattern, and each extra pair must contribute
2k, forcing the displayed d. The free choices number two at each
of $(b+1)(m-2-3d)$ sites. This proves the odd-width formula.

For m = 3 the same partition gives $7+4(b-1)$, attained by repeating
either three-column pattern. Even columns must use the same end
centre throughout, since switching would give a shared middle-row
pawn diagonal neighbours both above and below. The two end sites of
each odd column have independent pawn directions. This gives the
stated $2\cdot4^{b+1}$.

### 2.4. Even widths, pawn arrangements (hand proof)

Use one checkerboard colour, the one containing the top left corner.
Each of the b pairs of columns contributes a zigzag as in §2.1.
In each group of three rows, in order from the top, write its shape as

| symbol | top, middle, bottom of the zigzag |
|---|---|
| T | white, black, empty |
| X | occupied, empty, occupied |
| L | empty, white, black |

Two consecutive occupied sites force the upper pawn white and the lower
black. Three in a row are forbidden. Thus within a strip the groups
have the form
```math
T^t X^{u-t} L^{a-u},\qquad 0\le t\le u\le a.
```
In fact L can only be followed by L, and X cannot be followed by T.
All the indicated strings work before considering the remaining rows.
Consecutive X groups force the bottom of the first white and the top
of the next black. With no remaining rows the only free sites are
the first top and last bottom of a nonempty X run, both binary.
For r = 2 the last two sites must be occupied, so every preceding
group is T. This gives one arrangement, without any free site.

Here is the exact rule for neighbours when r = 0. Going from a pair
of columns to the next on its right,
```math
\begin{array}{ll}
t &\text{stays or moves one step from even to odd},\\
u &\text{stays or moves one step from odd to even}.
\end{array}                                                   \tag{3}
```
Keep $0\le t\le u\le a$ in every pair. All free sites stay free.

To verify this, call the two touching columns the seam. In odd-numbered
groups h the left strip has only the middle site on the seam and the
right strip has the top and bottom sites there. If the left group is X
there is no occupied middle. If it is T its black middle forbids a
bottom on the right, forcing T there. If it is L its white middle
forces L there. The matching labels are compatible. For even h
interchange left and right. Thus unequal groups must have X on the
left in odd groups and X on the right in even groups.

Write primes for the next strip. If $`t<t'`$, groups t+1 through t'
differ with T on the right, so all must be odd. There can be just one,
and t is even. If $t>t'$ the differing groups must be even, again
a single step from even t. Similarly $`u<u'`$ requires X on the right
in even group u+1, and $u>u'$ requires X on the left in odd group u.
Conversely these steps give just the allowed differences. A T facing L
would require both boundaries to cross the same group index in the
same direction, impossible by the opposite parity rules.

We must also check diagonal neighbours straddling **both** a seam and
a group boundary. For h odd the only such contact is bottom right in
group h to top left in group h+1, where right and left refer to strips.
If both sites are occupied then $`t'<h`$ and $u\ge h+1$. Rule (3)
implies $`t<h`$ (t = h could not decrease) and $u'\ge h+1$
(u = h+1 could not decrease). Thus both strips have X in both
groups. The touching sites are already forced white above and black
below. For h even the contact is bottom left to top right. Then
$`t<h,\ u'\ge h+1`$, so $`t'<h`$ (t = h−1 could not increase) and
$u\ge h+1$ (u = h could not increase). Again the upper site is
already white and the lower black. This proves sufficiency and independence of all the
binary choices. Nonadjacent strips cannot interact by pawn attacks.

For r = 1 the last site is occupied, excluding any L. For purposes
of counting pawns append an empty row and a row of white pawns on
the chosen checkerboard colour. This creates a final X in every strip,
with bottom label fixed. It adds no attacks and deleting those rows
inverts the operation on this restricted family. Apply (3) with
a+1 groups and u fixed at a+1. The only free label per strip is the
first X top, possibly the actual last row. The boundary t in [0,a]
can stay throughout (a+1 choices), or move once across one of the a
edges, in its unique direction from even to odd, at one of b−1 seams.
This gives $(ab+1)2^b$.

### 2.5. Evaluating the two-boundary count for r = 0 (hand proof)

For clarity a direct recurrence equivalent to (1) starts at b = 1
with weight 4 at each $`t<u`$ and 1 at each $t=u$. To add a strip,
sum the weights of allowed predecessors from (3), multiplying by
4 at a strict destination and 1 at equality. Sum the final weights.
We now evaluate this recurrence.

Each coordinate changes at most once. Let $z=b-1$. First count
position sequences with $`t<u`$ throughout. Start strictly ordered
and temporarily ignore future order. At vertex i of the path
$0,\ldots,a$ write $d_i$ for its degree. An even starting t has
$1+zd_t$ possibilities, an odd t just one. For u interchange
even and odd. Multiplying and summing over starting pairs gives
```math
\binom{a+1}2 + (a^2+\epsilon)z
+\left(\binom a2+\lceil a/2\rceil\right) z^2,
\qquad \epsilon=a\bmod 2.
```
Indeed each edge with even endpoint i and odd endpoint j contributes
$(a-i)+j$ to the linear coefficient, with j−i alternating +1,−1.
The quadratic coefficient counts ordered edge pairs with even endpoint
of the first strictly smaller than the odd endpoint of the second.
For distinct edges exactly one ordering works, including edges sharing
an endpoint. Of repeated edges just those with even lower endpoint work.

A violation of strict order requires adjacent starting positions i,i+1
with i even. A gap of two would require both positions to move inward,
impossible at equal parity. Larger gaps cannot close. For each of the
$\lceil a/2\rceil$ such adjacent pairs subtract $2z+z^2$
for one inward move with the other fixed, or both moving inward
(including simultaneous exchange). There is one more correction.
One coordinate may move inward and the other outward **later**,
giving temporary equality. Across these adjacent pairs there are
a−1 choices of outward direction in total. Count one left move
for each even start i > 0 and one right move for each i+1 < a.
This sums to a−1. Subtract $(a-1)\binom z2$.
The result simplifies to
```math
a+\binom a2 b^2-(a-1)\binom{b-1}2 .
```
These paths have weight $4^b$.

It remains to add paths with at least one equality and no reversal.

* Constant equality gives a+1 paths of weight 1. Equality cannot
  change directly to a different equality, since only one coordinate
  can move at coincident positions.
* An initial block of equality can end by moving t down from an even
  positive value or u up from an odd value below a. There are
  $2\lfloor a/2\rfloor$ choices. A terminal block can start by either
  inward move from an adjacent pair i,i+1 with **even lower endpoint** i, giving $2\lceil a/2\rceil$
  choices. In each case a specified number j of strict strips from
  1 to b−1 fixes the move time and gives weight $4^j$. Together
  these contribute $2aG$.
* Internal equality requires an inward move followed by an outward
  move of the other coordinate. There are the a−1 directions counted
  above. With j strict strips there are j−1 positive splits into
  initial and final strict blocks. This gives $(a-1)H$.
  There cannot be another meeting since both moves have been used.

This proves (1).

### 2.6. Bishops at even widths (hand proof)

Replacing every bishop by either pawn preserves legality, since each
pawn attack is a bishop attack. Thus all occupancy restrictions above
still apply. Only sites with free pawn direction can hold a bishop.

For b = 1 the only diagonals in the board are unit diagonals. Every
free site can independently take a third label. When r = 1 this adds
one choice per t. When r = 0 it replaces 4 choices by 9 at each of
the $\binom{a+1}2$ strict pairs. For r = 2 there is no free site.

Assume b ≥ 2. First consider an X in a full three-row group. If its
top and bottom face a seam, the adjacent strip must also have X there
by the within-group rule in §2.4. Its opposite endpoint, two columns
and two rows away, prevents either endpoint being a bishop. Thus such
a bishop must be on the outside edge of the board.

Reflect horizontally as necessary so this edge is column 1. This may
exchange checkerboard colours, but the within-group rule is geometric
and applies on either colour. For a bishop at the top of X in group h,
the next strip cannot have X or L there, because its bottom in column
3 would be attacked at distance two. So it has T. If h > 1 its
previous group is also T, with occupied middle in column 3 two rows
above the bishop. Hence h = 1 and the bishop is at (1,1).

For r = 1 a free site in a full group can only be the first X top.
The corner just obtained attacks (4,4), occupied since the next
strip has no L and row 4 starts a group or is the last row.
It remains to rule out a bishop in the final single row. Take any
adjacent strip. Its last full group is T or X. In T its middle,
two rows above, is two columns away from the bishop. In X its bottom
is a unit diagonal neighbour if the bishop faces the seam, and
otherwise its top is three rows and three columns away. This
exhausts r = 1.

For r = 0 a free bottom of X reduces to a top by vertical reflection
and exchanging pawn directions. Hence all bishops are corners. Fix a
bishop at (1,1), so the chosen checkerboard colour now contains that
corner. The first two strips start with X and T.
If a ≥ 2 the attack on (4,4) forces group 2 of strip 2 to be L,
so $(t',u')=(1,1)$. By (3) the first strip has $(t,u)=(0,1)$,
since u cannot change to an odd value. If a = 1 these same pairs
are automatic. If a ≥ 2 and b ≥ 3, the bishop also attacks (5,5).
Keeping that site empty requires group 2 of strip 3 to be X (its middle must be empty).
But its bottom at (6,6) is then occupied, a contradiction.

The remaining corner arrangements really exist.

* When b = 2 the strips are X followed by L's, and T followed by L's,
  respectively. The corner ray meets only empty sites (2,2), (3,3)
  and, if present, (4,4).
* When a = 1 the first X is followed horizontally only by T's,
  since (1,1) as a boundary pair cannot change in [0,1]. The ray
  ends after (3,3).

In each case the only other free site is (3,1). Either pawn works,
and it cannot be a bishop because (1,3) is occupied. Each checkerboard
colour contains precisely two corners for even n. Reflections, with
pawn exchange under row reversal, give two choices at each possible
bishop corner, with no double counting. Thus E = 4 in precisely the
specified b ≥ 2 cases. This completes the count.

## 3. Checks (exact computation outside Lean, unnecessary for the proofs)

Run sequentially with Python 3.10 or later, with assertions enabled.

    python3 count.py 7 5
    python3 brute.py
    python3 check.py

For boards whose totals exceed 4,300 digits, Python needs a larger
printing limit, for example `python3 -X int_max_str_digits=10000 count.py 1 9013`.

* `count.py` evaluates the formulas using integers and binomial
  coefficients. Its printed one-colour capacity is for item 3.
* `brute.py` generates all six attack masks directly from coordinates.
  It searches occupancy sets down to the predicted maximum, including
  all larger sizes. A partial set can be discarded if any site has
  no possible type, or if it cannot reach the target or current best.
  At a complete set the choices multiply because the victim's type
  does not affect whether a piece attacks. For item 3 it omits black
  pawns. It checks the one-colour capacity at 25 sizes through 5 by 5
  and both counts and capacity at 47 sizes for item 2, including
  widths 1 through 5 at height 7. The numeric output columns are
  m, n, C, A, N.
* `check.py` compares all 49 entries of Chatham's Table 1 (p. 27).
  Its independent pawn optimization by whole rows retains the current
  occupied mask and which sites have an occupied upper diagonal
  neighbour. A new row settles all directions in the current row.
  This checks C and A−N for heights 1–30 and widths 1–8.
  A different transfer tests A on heights 2–15 at even widths 2–14,
  assuming only the tight zigzags and allowed types from §2.1. It
  generates all such local labels and propagates diagonal rays both
  from bishops and from all sites to test incoming bishops. It uses
  neither (3) nor the corner classification.

These tests passed. No Lean verification is claimed.
