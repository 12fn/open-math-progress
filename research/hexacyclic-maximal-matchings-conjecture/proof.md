# The two extrema for cyclic hexagon words

## 1. Question and answer

Hanlin Chen, Guihua Huang and Sijia Lei, [*The Maximal Matching Polynomial
of Hexacyclic Systems*](https://match.pmf.kg.ac.rs/electronic_versions/Match97/n2/match97n2_621-638.pdf#page=17),
MATCH Commun. Math. Comput. Chem. **97** (2027), 621–638, DOI
[10.46793/match.97-2.14426](https://doi.org/10.46793/match.97-2.14426),
p. 637, Conjecture 3.1 ([CC BY 4.0](https://creativecommons.org/licenses/by/4.0/), math typeset here).

> Among all hexacyclic systems with $h\ge 5$ hexagons, the linear hexacyclic system $F_{\alpha\alpha\ldots\alpha}$ attains the maximum number of maximal matchings and the helical hexacyclic system $F_{\beta\beta\ldots\beta}$ attains the minimum number of maximal matchings, respectively.

Use $A,B,C$ for $\alpha,\beta,\gamma$. Write $z(w)=\zeta(F_w)$
for the total number of inclusion-maximal matchings. All rankings compare
words of the **same** length. In lists of representatives allow all cyclic
rotations and simultaneous interchange of B and C.

**Theorem 1.** For every $h\ge5$ the unique maximizing word is $A^h$.
For $h\ge6$ the only minimizing words are $B^h,C^h$. At $h=5$
the minimizing words are exactly the orbit of $B^3C^2$. In particular
$$
                z(BBBCC)=813<826=z(BBBBB).
$$
Thus the maximum assertion holds, the minimum assertion fails, and 6 is
the sharp lower cutoff for the helical minimum.

Section 2 alone gives the refutation. Sections 3–5 prove the full theorem
by elementary matrix identities and finite integer comparisons. Section 6
gives the second distinct values, and Section 7 records two consequences.

## 2. Construction and direct counterexample

Use the cyclic sequence of 6-cycles on [pp. 624–625](https://match.pmf.kg.ac.rs/electronic_versions/Match97/n2/match97n2_621-638.pdf#page=4).
Place the rungs $u_i v_i$ for $0\le i<h$ in cyclic order on a
cylinder, with all $u_i$ on one boundary and all $v_i$ on the other.
Between rungs $i$ and $j=i+1\pmod h$ join like endpoints by paths
whose lengths are given below. Each path has its own internal vertices.

| Letter at position $i+1$ | Top | Bottom |
|---|---:|---:|
| A | 2 | 2 |
| B | 1 | 3 |
| C | 3 | 1 |

This is a cylindrical strip of six-edge cells. For instance start with
$[0,h]\times[0,1]$ with the vertical sides identified, use vertical
rungs at the integers and subdivide the two horizontal sides of each
unit strip as specified. Each cell has two rungs and four perimeter edges.
Consecutive cells share just their common rung, and only rung endpoints
are on two cells. Equivalently the strip can be drawn as an annulus.
The lengths are also distances in the full graph. A path going around
the other way must cross at least $h-1\ge4$ strips. A path changing
sides and returning needs two rungs and at least one perimeter edge.
The path staying on the given side has the stated length.

Conversely, in the paper's cyclic construction the two disjoint shared
edges of a cell leave two perimeter paths of positive lengths summing to
four. The two perimeters fix their pairing. This gives precisely the three
possibilities above. The construction uses the cyclic graph convention,
including the arbitrary-length helices specifically allowed on p. 624,
the cut to an open chain there, and the $4h$ vertices in Theorem 2.3.
There are no extra identifications, contacts or edges.

No embedding in a hexagonal lattice is required. The source describes
hexacyclic systems as embedded in a planar hexagonal lattice or on a
cylindrical lattice (p. 624). A hexagonal lattice is bipartite, in the
plane and when rolled up into a cylinder. The all-B graph at length five
has perimeters of lengths 5 and 15, and BBBCC has perimeters of lengths
9 and 11, so neither graph lies in either lattice. That strict reading
would exclude the conjecture's own candidate $`B^h`$ at every odd $`h`$,
since one of its perimeters has length $`h`$. The source calls the
helical type valid for arbitrary $`h`$ (p. 624), and its trace formula
covers every word, so we take the class to be all cyclic words. We make
no extremal claim for the subclass of systems embedded in a planar or
cylindrical hexagonal lattice.

For explicit labels let $u_i=i, v_i=i+h, x_i=2h+2i,y_i=x_i+1$.
The internal vertices on a length-three path in forward order are
$x_i,y_i$. For A put $x_i$ on top and $y_i$ below.
The files `certificates/BBBCC.json` and `certificates/BBBBB.json`
use this labeling and give all 25 edges of each graph.

A matching is maximal iff no edge has both ends uncovered. The following
enumeration starts at $(0,\varnothing,\varnothing)$ for edges numbered
from 0. Here $U$ is the set of covered vertices and $S$ the selected
edge indices.

```text
visit(k,U,S)
    if every edge intersects U, record S
    for i from k to the last edge index
        if edge i is disjoint from U
            visit(i+1, U union endpoints(i), S union {i})
```

Every node is a matching, and every matching is reached once, by its
unique increasing sequence of indices. Testing **all** edges at a node
makes the test independent of the order. `python3 check/graph.py` gives
the following complete histogram, including verification of every listed
matching mask. All omitted sizes have count zero.

| Word | 7 | 8 | 9 | 10 | Total |
|---|---:|---:|---:|---:|---:|
| BBBCC | 59 | 455 | 288 | 11 | 813 |
| BBBBB | 50 | 485 | 280 | 11 | 826 |

The deficit of 30 at size eight exceeds the gains of 9 and 8. The Lean
proof in `lean/Five.lean` independently proves the strict comparison
using finite sets of edges and the no-extension definition of maximality.

## 3. An eight-state count

Here is a self-contained transfer argument. Orient both perimeters in
the order of the rungs. Label a vertex by one of three statuses.

* M means matched from behind or by its rung.
* U means unmatched.
* R means matched on the forward perimeter edge.

At a rung use the ordered pair (top, bottom). Omit UU because the rung
would be addable. Use the order MM, MU, MR, UM, UR, RM, RU, RR.
Along a path in the absence of a selected rung at its destination the
single-step matrix, with source indexing rows, is
$$
 H=\begin{pmatrix}0&1&1\\0&0&1\\1&0&0\end{pmatrix}.
$$
Indeed R forces M. The other two do not select the edge, so M permits
U or R and U permits only R. This both enforces the matching condition
and forbids adjacent exposed vertices.

For top length $t$, define an eight by eight matrix
$$
 L_t[(i,j),(k,l)]=(H^t)_{ik}(H^{4-t})_{jl},\qquad
 T_t=L_t(I+E_{RR,MM}),
$$
where $E_{a,b}$ has its only 1 at row $a$, column $b$.
The restriction to eight states is only at the two ends. The extra
summand counts selecting the **right** rung. Both vertices must have
no incoming selected edge and both become M. Such incoming choices are
exactly those that could provisionally put both vertices in R, since R
and a selected rung both cover the vertex without an incoming edge.
Only the MM column receives the extra term. The actual right state then
prevents either vertex from selecting a forward edge.

Use $A=T_2,B=T_1,C=T_3$ also for the letter matrices and $M(w)$
for the ordered product, with empty product $I$. Then
$$
                           z(w)=\mathrm{tr}\, M(w).
$$
In fact, fixing the state on the initial rung and returning to it
counts all compatible tile choices. Every perimeter edge and every rung
belongs to exactly one decision. The choices glue to a matching with
no adjacent exposed vertices. Conversely a maximal matching determines
all statuses and tile choices uniquely, including which summand was used
at MM. Summing over the fixed starting rung's states introduces no factor
of the length.

Let $P$ exchange the two coordinates of a state. Then
$P^2=I,\ PAP=A,\ PBP=C$. Put $D=BP$, an auxiliary matrix.
All these matrices are nonnegative with no zero row, as one also checks
from the displayed formulas. The same property holds for their products,
since a row of a product is a nonnegative combination containing a
positive multiple of at least one nonzero row.

## 4. Finite comparison lemma

Write $X\succ Y$ when **every** entry of $X-Y$ is strictly positive.
If a factor of a cyclic word is replaced by one having smaller matrix
in this sense, its trace strictly decreases. Indeed use cyclicity of
trace to put the factor first. For the remaining product $R$, the
difference is $\sum_{i,j}(X-Y)_{ij}R_{ji}>0$, also when $R=I$.

In the following table $*$ is any of A,B,C, $+$ is B or C, and
$?$ is B or D. Each position varies independently. For every indicated
choice of flanks $u,v$,
$$
                  M(upv)\succ M(uqv).
$$
The margin is the minimum difference over all entries and all choices.
The last column gives one pair attaining it.

| Row | $u$ | $p$ | $q$ | $v$ | Pairs | Margin | Attaining flanks |
|---:|---|---|---|---|---:|---:|---|
| 1 | `***` | AA | BB | `***` | 729 | 12 | AAB, BAA |
| 2 | `***` | AA | BC | `****` | 2187 | 34 | AAB, CACC |
| 3 | `**A` | A | B | `A**` | 81 | 13 | ABA, ABA |
| 4 | `****` | ABA | BBB | `****` | 6561 | 447 | AAAC, CAAA |
| 5 | `**++` | AB | BB | `+****` | 5832 | 18 | ABBC, CBBAA |
| 6 | `????` | DD | BB | `?????` | 512 | 44 | DDDD, DDDDB |
| 7 | `???B` | D | B | `B????` | 128 | 84 | DBBB, BBBDB |

Rows 1–5 also hold after interchanging B and C throughout by conjugation
with $P$. No row uses more than eleven letters, counting the flanks.

For short words the complete extrema are as follows. Representatives
in the last column use the symmetries in Section 1.

| $h$ | Words | Minimum | Maximum | All minimizers up to symmetry |
|---:|---:|---:|---:|---|
|5|243|813|1055|BBBCC|
|6|729|3036|4210|$B^6$|
|7|2187|11677|16931|$B^7$|
|8|6561|44503|68105|$B^8$|
|9|19683|169285|273734|$B^9$|
|10|59049|645840|1100103|$B^{10}$|

In each row only $A^h$ maximizes.

**Verification of the finite lemma.** The following are exhaustive
bounded arithmetic instructions for both tables. Use ordinary integer
products with inner sum over the eight states of Section 3.

```text
For each row (U,p,q,V) of the first table
    m = infinity
    for u in the Cartesian expansion of U
        for v in the Cartesian expansion of V
            X = M(u) (M(p)-M(q)) M(v)
            m = min(m, all 64 entries of X)
    report m

For h from 5 through 10
    start an empty dictionary of lists
    for w in the h-fold Cartesian power of {A,B,C}
        append w to the list with key sum_i M(w)[i,i]
    sort the distinct keys and read the outside keys and their entire lists
```

The generator uses the formula for $H$ above. Independently,
`python3 check/bounds.py` builds each tile by trying all subsets of the
four perimeter edges and right rung. It requires selected degree at most
one everywhere, exactly the R indicators at the left, exactly the M
indicators at the right, and no edge between exposed vertices. This is
the local rule proved in Section 3. It checks the matrices, computes both
products separately in every comparison, and checks every short trace
by splitting the word in half and summing $X_{ij}Y_{ji}$.
It verifies the entire extremizer lists including ties. The integer data
are in `certificates/{matrices,local,short}.txt`. This finishes the finite
part of Theorem 1.

## 5. Proof for all remaining lengths

Fix $h\ge11$. Every comparison window fits in a cyclic word without
using any position twice.

**Maximum.** If two angular letters (B or C) are adjacent, change them
to AA using row 1 or 2, with interchange if necessary. This strictly
increases the trace. If there are angular letters but no adjacent ones,
one is flanked by A on both sides. Row 3 strictly increases the trace
by changing it to A. Hence only the all-A word can maximize.

**Removing A for the minimum.** An AA can be changed to BB by row 1.
In the absence of AA, any two A's at distance two give ABA or ACA,
reducible by row 4. If neither pattern occurs and an A remains,
the two positions on each side of it are angular. After interchanging
B and C if necessary, the A is followed by B. Row 5 changes this AB
to BB. Thus every word containing A admits a strict decrease.

**Removing changes of orientation.** For a B,C word write its letters
as $P^{e_i} B P^{e_i}$, with $e_i=0$ at B and $e_i=1$ at C.
Cycling the initial power of $P$ to the end gives
$$
             z(w)=\mathrm{tr}\,\prod_{i=1}^{h}
                    (B P^{e_i\mathbin{\mathrm{xor}} e_{i+1}}),
             \qquad e_{h+1}=e_1.
$$
Thus each change of letter contributes D in place of B. Work temporarily
with **all** B,D words. If there is a DD, replace it by BB using row 6.
Otherwise any D has B neighbors and can be replaced by B using row 7.
These steps strictly decrease the trace and terminate at $B^h$.
The intermediate words need not encode rings. The strict comparison of
the two endpoints is all that is required. A B,C word has no change
exactly when it is constant. This proves Theorem 1. $\square$

## 6. Second distinct values

**Theorem 2.** Up to the symmetries of Section 1, the second-largest
value is attained exactly by $A^{h-1}B$ for every $h\ge5$.
The complete list for the second-smallest value is

| Length | Representative |
|---|---|
| 5 | $AB^4$ |
| 6 or 8 | $B^3C^{h-3}$ |
| 7 or any $h\ge9$ | $B^{h-1}C$ |

Here “second” refers to the next distinct numerical value. For lengths
5 through 10, reading the next keys in the short enumeration gives

| $h$ | Second smallest | Second largest |
|---:|---:|---:|
|5|817|953|
|6|3118|3858|
|7|11850|15510|
|8|45264|62290|
|9|172417|250333|
|10|657201|1006222|

The full lists in `short.txt` are checked against the specified orbits.
For the rest of the proof assume $h\ge11$. We use four further
comparisons, with margins computed exactly as in Section 4 for these
fixed flanks.

| Both flanks | Larger middle | Smaller middle | Margin |
|---|---|---|---:|
| AAA | AB | BB | 24 |
| AAA | AB | BC | 33 |
| BBB | ABA | BBC | 306 |
| BBBBB | A | C | 942 |

**Upper end.** With at least two angular letters, an increasing move
in Section 5 leaves at least one angular letter unless the only two
were adjacent and both removed. In that case use the first two extra
comparisons (and interchange) to leave just one. Hence the only possible
second maximizers have one angular letter. All are equivalent.

**Lower end, A present.** The decreasing move from Section 5 suffices
unless it would give a constant angular word. If replacing AA by BB
would do that, use CC instead, by row 1 with interchange. If replacing
ABA by BBB would do it, the rest consists of B's, so change ABA to BBC
by the third extra comparison. If replacing AB by BB would do it, change
the sole A to C by the fourth. The interchanged cases follow too.
Thus an A always permits a decrease to a word still above the minimum.

**Lower end, no A.** A B,D word arises from a B,C word precisely when
its D count is even. To see sufficiency choose the starting orientation
and reverse it after each D. Even parity gives consistency on return.
With at least four D's one may delete two changes while retaining a
positive even number. For an adjacent pair use row 6. If all D's are
isolated use row 7 twice, since removing one leaves the others isolated.
Only the final trace needs to correspond to a B,C word. It remains to
compare configurations with exactly two changes.

These configurations have traces
$\mathrm{tr}(D B^p D B^q)$, with $p+q=h-2$. We show that if
$p,q\ge1$ this is strictly larger than
$\mathrm{tr}(DD B^{p+q})$. Define
$$
 f(X,Y)=\mathrm{tr}(D X D Y)-\mathrm{tr}(D D X Y),
 \qquad L=B^8.
$$
For powers of B the expression is symmetric in its arguments by cyclicity
and commutation of the powers. Put the shorter exponent first. The
following finite table gives the minimum of $f$ in each family.
Each matrix unit index runs independently over all eight states.

| $X$ | $Y$ | Range | Minimum |
|---|---|---|---:|
| $B^p$ | $B^q$ | $1\le p\le q\le15,\ p+q\ge9$ | 768 |
| $B^p$ | $L E_{ij} L$ | $1\le p\le15$ | 7055544 |
| $L E_{ij} L$ | $L E_{kl} L$ | all indices | 98341742893133 |

For reproducibility, enumerate the displayed ranges and take the two
traces in the definition. Equivalently the second row reads entry
$(j,i)$ of $L(D B^p D-DD B^p)L$, and the last reads
$$
 (LDL)_{li}(LDL)_{jk}-(LDDL)_{li}(LL)_{jk}.
$$
These identities follow by inserting the single nonzero entries and
cycling the trace. `check/bounds.py` verifies these and the preceding
four margins against `certificates/runner.txt`.

For every exponent $r\ge16$,
$$
                B^r=\sum_{i,j}(B^{r-16})_{ij} L E_{ij} L
$$
with nonnegative coefficients, at least one positive. Bilinearity
and the positive entries of the table now give the strict inequality
in all cases, including when both exponents are arbitrarily large.
Thus the two D's must be adjacent for second place. This means a run
of a single letter and an opposite run of length $h-1$. All such
words have the same trace and this completes the proof. $\square$

## 7. Two consequences

**Bounded departures from the extremizers.** Let $h\ge11$. At the
$k$-th distinct value counting down from the maximum, the number of
angular letters is at most $2(k-1)$. Counting up from the minimum,
the number of A's plus the number of cyclic neighboring pairs BC or CB
is at most $2(k-1)$.

Indeed at the upper end every increasing move removes at most two angular
letters. At the lower end the A-removal moves change only A's, at most
two at once. Every already adjacent BC or CB stays a change. After
removing the A's, group the reductions of D's in pairs as in Section 6,
also allowing the last pair to disappear. Each such pair gives a strict
decrease between two realizable values. Thus starting with $a$ A's and
$s$ neighboring angular changes requires at least $(a+s)/2$ strictly
decreasing steps to reach the bottom by this procedure. A word of rank
$k$ permits at most $k-1$ such steps in either respective direction.

**Uniform stability near unit weight.** There is an open interval of
positive real $x$ containing 1, independent of $h$, on which both
theorems still hold for the ranking by the polynomial
$Z(F_w,x)=\sum_S x^{|S|}$, summed over maximal matchings. To see this,
weight each local choice of the four perimeter edges and right rung by
$x^{\#\text{ selected in that tile}}$. The same bijection gives the
trace identity. The matrices are polynomial, have unchanged support at
positive weights, and have the same swap symmetry. All comparisons in
the two proofs reduce to finitely many **strict** polynomial inequalities
at 1. For the short lengths, ties within each of the four listed orbits
persist by symmetry, and all separations from competing words are strict.
Take the intersection of neighborhoods preserving these finitely many
signs. All long-word arguments use only those signs, nonnegativity,
nonvanishing rows and the same algebraic identities. This proves the
claim without estimating the endpoints.
