# Almost alternating diagrams and an obstruction from marked plane graphs

## 1. Claim and conventions

For each prime nonalternating knot in the KnotInfo census through 13 crossings, the two numbers in `results.tsv` are its Turaev genus and dealternating number. They coincide in this range. The rows with value one are exactly the almost alternating knots. The negative part is a computer-assisted proof. Below we reduce the quantifier over diagrams of **arbitrary** crossing number to a terminating finite calculation and specify its verification. The first two examples only need Sections 1–2.

We take the standard knot census, including its identifications, primeness and crossing numbers, as input, as in Hoste–Thistlethwaite–Weeks, *The first 1,701,936 knots*, and [KnotInfo](https://knotinfo.org). Mirror and orientation choices do not affect the three answers. We use the census of prime knots up to mirror, not links or a census of connected sums.

Write $N$ for the number of crossings and $s_A,s_B$ for the numbers of circuits in the two uniform smoothings. Turaev's construction caps these circles and puts one saddle at each crossing. Thus for a connected diagram
```math
g(D)=(2+N-s_A-s_B)/2.
```
The minimum $g_T$ is zero exactly for alternating knots. Indeed the link has an alternating projection on its Turaev surface, and a closed genus-zero surface in the three-sphere is a standard sphere. Conversely an alternating projection has the checkerboard regions for the two sets of caps. A crossing change exchanges the smoothings there, changing each circuit count by one in absolute value. Hence $g_T\leq\operatorname{dalt}$, the minimum number of changes needed to make a **diagram** alternating, minimized over diagrams. On a nonalternating knot, almost alternating means exactly $\operatorname{dalt}=1$. We do not compute the alternation number, which allows isotopy after the changes.

An additional nonalternation check takes the input PD with $n$ crossings. The two state counts sum to at most $n$ in every row. In the Kauffman bracket the greatest possible degree is $n+2s_A-2$ and the least is $-n-2s_B+2$, by switching one smoothing at a time. The Jones span in $t=A^{-4}$ is thus at most $n-1$. The alternating span theorem of Kauffman, Murasugi and Thistlethwaite gives span equal to crossing number for alternating knots. This contradicts the input crossing number if the knot is alternating.

## 2. Constructive proof

Number crossings from zero in PD order. The four ports in a row, cyclically ordered, are numbered $4v+r$ at crossing $v$, with $r=0,1,2,3$. Odd ports are over. Write $o$ for the opposite port (xor 2), $\rho$ for the next one cyclically at that crossing. Read arc labels $1,\ldots,2n$ cyclically. At visit $i$ the incoming label is $i+1$ and the outgoing label is the next one. Store only the **outgoing port** $w_i$. A word has one representative of each opposite pair. Its edges pair
```math
w_i \longleftrightarrow o(w_{i+1}).
```
This is a connected map since the word is one circuit. With edge involution $E$, the cycles of $\rho E$ are face boundaries. The oriented ribbon map capped along these cycles is spherical precisely when there are $n+2$ cycles, by Euler's formula. The map determines the projection up to orientation-preserving homeomorphism of the sphere (extend over the faces). Cyclic shifts or reversal with $o$ applied to every entry change only the reading of the knot.

The verifier `verify.py` derives the initial word directly from the PD. It rediscovers a face supporting each step in the longer word, or the first word for equal lengths. All maps are checked, including the endpoint. Here are the exact local rules.

* A monogon gives a curl. For a bigon on distinct vertices the two departure ports in its face cycle must have different parity. Then the strand on one side is above at both crossings and the other below at both. Delete the one or two vertices and their visits, compressing surviving vertex indices in order. This joins the exterior strands straight through the emptied disk. Insertion is checked by deletion in reverse.
* A triangular face must have three different vertices. Each side has the departure parity at its first end and the **opposite** of the next departure parity at its other end. If the three departures have the same parity, the three strands form a cyclic height relation. Otherwise one side is above at both ends, one below at both and the third is intermediate. In this case perform type III by interchanging the two adjacent visits on each side. These pairs are disjoint since consecutive ports at a corner belong to different strands. In the disk the three arcs are in a total height order, so the top arc can pass across the crossing of the other two. This reverses the order of the two intersections on each arc without changing the local oriented crossing of any pair. Thus the outgoing port names travel with the visits, exactly as in the swap rule.

The face disk enlarged over its corners and very short exterior stubs is a Reidemeister disk. Other coincidences outside the disk do not affect this argument. The checker accepts a subset of legal moves, sufficient for the given witnesses. It never uses an invariant match to authorize a step.

Here are compact witnesses independent of any search parameters. Start with these words, in knot order 370 then 488.
    
    2 17 6 1 11 34 15 26 18 5 22 41 27 10 30 45 35 14 38 21 42 37 46 29
    2 17 6 1 10 29 14 37 18 5 23 42 27 46 30 9 35 22 38 13 43 26 47 34

Each row gives the three face departures, the three starting indices of the adjacent swaps and a final cyclic shift to the right. `I i` inserts 49,50 before index $i$. All indices are zero based.

    12n_370                     12n_488
     1 10 29   3 13 23   1       1  9 34   3 15 23   1
     1 33 46   5 16 23   1       1 28 47   5 14 23   1
     2 45 13   0 18  7  23      29  0 27   6 23 14   1
    29 16 27   1  8 13   0       1 28 43   7 14 23   1
    I 8                          6  9 21   6 20 13   0
     2 16 51   0  9  7  25      I 15
                                 6 28 51   7 16 14   0

Each input has 14 faces, with state counts $(5,5)$ for 370 and $(6,4)$ for 488. The resulting PD codes, one row per parenthesis, are

    (1 9 2 8)(3 13 4 12)(17 4 18 5)(19 6 20 7)(9 1 10 26)
    (13 23 14 22)(11 16 12 17)(15 3 16 2)(5 18 6 19)(21 25 22 24)
    (23 15 24 14)(25 21 26 20)(10 8 11 7)

    (1 11 2 10)(9 17 10 16)(7 25 8 24)(11 1 12 26)(13 7 14 6)
    (23 14 24 15)(3 20 4 21)(17 9 18 8)(5 22 6 23)(25 13 26 12)
    (19 2 20 3)(21 4 22 5)(18 16 19 15)

At each endpoint the parity of $w_i$ agrees with that of $i$ except at the two visits to crossing 12. Switch this last crossing. The uniform state counts **before** the switch are $(8,5)$ and $(9,4)$, so in both cases $g(D)=(15-13)/2=1$. The lower bound of Section 1 gives all three conclusions. The explicit checks for these examples are also kernel-checked in Lean, with scope explained in `lean/faithfulness.md`.

For the whole census the witnesses are lists of words in `certs.jsonl`. The endpoint codes and switch sets in `ends.jsonl` are checked against the last word by rotating each row to put the incoming underpass first. Alternation requires $w_i\bmod 2$, xor the switch indicator and $i\bmod 2$, to be constant around the circuit. The unswitched states are obtained by pairing positions 01 and 23 for $A$, 12 and 30 for $B$, and counting components on the arc labels. This proves the upper bounds in the table.

The independent program `independent.py` reads only the two sets of PD codes and switch sets. It uses Regina to compare Jones polynomials, to read a Dowker code, and to test actual crossing changes and alternation. For a single switch it tests every crossing. It also asks SnapPy for a positive-orientation exterior isometry extending over the meridian fillings. This geometric test is numerical corroboration. No step of the proof assumes its success, or completeness of either invariant.

## 3. Initial exclusions and grading conventions

For a row $(a,b,c,d)$ of the input PD the sign is positive if $b-d=1$ modulo $2n$, negative if $d-b=1$. Let $n_+,n_-$ count signs. We use the bracket normalized by $(-A^3)^{-w}$ with writhe $w=n_+-n_-$, circle value 1 and extra-circle factor $-A^2-A^{-2}$. Put $x=t^{1/2}=A^{-2}$. We store the minimum $x$ exponent and coefficients of $J$ in steps of two (including zeros). The bracket is independently evaluated by `bounds.py` on the rows requiring it.

In ordinary unreduced Khovanov homology a state with $r$ B-resolutions has degrees
```math
i=r-n_-,\qquad j=r+n_+-2n_-+\sum\deg(\text{labels}),\qquad \delta=2i-j.
```
The labels $1,X$ have degrees $1,-1$. The graded Euler characteristic is $(x+x^{-1})J$. In `homology.py` the differential adds one B-resolution at vertex $v$ with sign $`(-1)^{\#\text{ earlier B's}}`$. Merge by multiplication in $\mathbb Q[X]/(X^2)$ and split by $1\mapsto1\otimes X+X\otimes1$, $X\mapsto X\otimes X$. The checker encodes a circle by its set of arc labels and an enhancement by the union of the $X$ circles. It constructs both adjacent matrices in the requested quantum degree. Subtracting their rational ranks from the dimension of the middle space gives the homology rank. Integer cross multiplication at equal pivots, and division of a column by a common factor, implement Gaussian elimination with no numerical approximations. Positive ranks imply integral support.

Here are three tests for $g_T\ge 2$, given nonalternation.

1. **Jones.** If neither end has coefficient of absolute value one, apply [Dasbach–Lowrance, Theorem 1.3](https://arxiv.org/pdf/1604.03501). This is also a consequence of the argument below.
2. **Extremal.** Apply [Dasbach–Lowrance, Theorems 1.3 and 3.4 and Corollary 3.6](https://arxiv.org/pdf/1812.11387) (DL below). For genus one one of the two extreme quantum groups is a single $\mathbb Z$, on $\delta_{\min}+2$ at the bottom or $\delta_{\max}-2$ at the top. A single such group forces a unit at that end of $J$ by Euler characteristic. The four rows 13n_588, 1907, 2492, 2533 have nonunit bottom, so only the top is possible. At quantum grading one above the highest $x$ exponent (necessarily the top in that case), the checker exhibits a nonzero cell and also a cell with $\delta$ at least four greater. This is impossible. These are DL Example 5.3.
3. **Width.** On 13n_3663, 4587, 4639, 5016 the two certified cells differ by at least six in $\delta$. The width $(\delta_{\max}-\delta_{\min})/2+1$ is at most $g_T+2$ by the Khovanov width bound of Manturov and Champanerkar–Kofman–Stoltzfus (see also DL). Hence the claim.

## 4. Reducing genus one to a marked graph

Suppose now that a prime nonalternating knot $K$ has genus one. By [Armond–Lowrance, Corollary 1.3](https://arxiv.org/pdf/1507.02771) a sequence of Conway mutations takes it to an almost alternating knot $K'$. Mutation preserves the number of components in this setting since each allowed double transposition on the four ends preserves each pairing. We use the Jones and Kauffman polynomial invariances explained in Section 8, and the bigraded mod-two Khovanov invariance of [Bloom, Corollary 2](https://arxiv.org/pdf/0903.3746). We never assume crossing number or rational Khovanov invariance under mutation.

We recall why $K'$ is prime. The two-fold branched cover is unchanged by mutation. On the torus over the four-point sphere, written as the quotient map by $z\mapsto-z$, the three rotations lift to translations by the nonzero half periods (choose the lift), isotopic to the identity. The branched double cover of a prime knot is irreducible. Indeed by the equivariant sphere theorem a reducing sphere can be chosen invariant or disjoint from its translate. In the disjoint case it projects to a sphere missing the knot, and the ball on the side without the knot lifts to balls. An invariant free sphere would give an embedded projective plane in $S^3$, impossible. In the remaining case the involution on the sphere has two fixed points (its fixed set in the ambient manifold is the branch circle, which cannot lie on the sphere since then the quotient disk would bound the knot). The quotient sphere meets the knot twice. By primeness one side is a trivial arc in a ball and lifts to a ball. This rules out an essential sphere. Conversely a connected sum of two nontrivial knots gives a connected sum of their branched covers, neither $S^3$ by the Smith conjecture theorem. Thus $K'$ cannot be composite.

$K'$ is also nonalternating. Suppose it were alternating. It is prime and nontrivial, so its crossing number is the span of its Jones polynomial, which is the span for $K$ and is at most twelve by the strict bound in Section 1. The Kauffman polynomial is also unchanged by mutation. We evaluated it at $(3,5)$ and $(1/3,5)$ modulo $2^{64}$ for the 256 knots treated here and for every prime alternating knot through thirteen crossings, using the KnotInfo polynomials (`mutants.py`). No value for one of the 256 knots occurs for an alternating knot. This covers mirror images. So $K'$ is not alternating.

Use a minimum-crossing almost alternating diagram of $K'$, with distinguished crossing $e$. It is reduced, since removing a nugatory crossing preserves alternation of the switched diagram, and a nugatory dealternator would give an alternating knot. By DL Definition 1.1 and the proof of Theorem 3.4, after possibly mirroring it is A-almost alternating. In particular the two opposite regions of each color at $e$ are distinct, neither pair shares another crossing, and the two white regions have no common neighbor via ordinary crossings. Here white is chosen so that the A-resolution **joins** the white regions at $e$. At ordinary crossings the A-resolution joins black regions, by alternation after switching $e$.

Form the black checkerboard plane multigraph $G$, with a vertex for each black region and an edge at each crossing. Let $v=|V(G)|$, label the black endpoints of $e$ by 0 and 1, and call these the terminals. Write $H=G-e$, $m=|E(H)|$, $N=m+1$. Let $U$ be the white dual of $G$ with the dual marked edge removed and denote its two marked vertices by $u,u'$. The following conditions are necessary.

* $G$ and its dual have neither loops nor bridges by reducedness (these correspond to nugatory crossings). $H$ is connected and has no edge between the terminals. Thus $v\ge3$.
* Every nonempty proper cut of $H$ has size at least two, and a cut separating 0 from 1 has size at least three. For nonseparating cuts use bridgelessness of $G$. For separating cuts take a minimal separating subset. Its union with $e$ is a bond of $G$, dual to a simple cycle through the mark, and $U$ has no $u,u'$ path of length one or two.
* The simple support of $G$ is biconnected. Otherwise at a cut vertex take a sector cutting off a nonempty portion without the mark and meeting the rest just there. To see this, the half-edge sets of components after deletion of the vertex are noninterlacing by planarity. Start the cyclic order inside the component towards the mark and take an innermost other component. A curve through the vertex in the bounding gaps separates it off. In the medial projection this gives a two-point connected sum. On the side without the mark the diagram is alternating and reduced, since each edge still lies in a cycle and there are no loops. It has crossings and is nontrivial by the alternating span theorem. The other summand would have to be trivial by primeness, making $K'$ alternating.

### Forcing the number of black vertices

The all-A circles are the white regions with $u,u'$ joined. Equivalently they bound a regular neighborhood of $H$, so $s_A=m-v+2$. The minimum quantum group over $\mathbb F_2$ is one-dimensional in
```math
i_0=1-n_-,\qquad j_0=2-s_A+n_+-2n_-=v+1-3n_-.
```
Here the signs count the crossings of this possibly mirrored mutant. This is the extremal calculation of DL Theorem 4.4. We give details for the coefficients we need.

In the white graph let $T$ consist of the ordinary edges resolved B. If the mark is A, the circle count is $s_A+|T|-2r'$ where $r'$ is the graphic rank of $T$ after identifying $u,u'$. If it is B, the count is $s_A+1+|T|-2r$ with the rank before identification. This follows by thickening the chosen white edges and counting boundary curves, including isolated vertices. In each case the minimum unshifted quantum degree is $-s_A$ plus twice the respective rank. Rank zero occurs only for $T$ empty. Rank one occurs in both cases for exactly the nonempty subsets of a single parallel class, since identification creates neither a loop nor a new parallelism.

At $-s_A$ the two all-$`X`$ states cancel by the split at the mark. At $2-s_A$ filter the subcomplex $T\ne\varnothing$ by decreasing threshold on $|T|$ (retain $|T|\ge h$). Each associated graded piece is a sum of two-term isomorphisms via the marked split on all-$`X`$ states, since $r=r'=1$. This subcomplex is acyclic. In the quotient $T=\varnothing$ exactly one circle has label 1. Splitting the merged circle gives an injection with cokernel of dimension one in B-degree one. The unaffected choices map to distinct basis vectors, and the remaining vector maps to the sum of the two new choices. This proves the formula, also over $\mathbb Q$ for the mutant. Hence if $a$ is the lowest exponent of $x$ in its normalized Jones polynomial, $j_0=a-1$ and the first coefficient is a unit.

Any positive rational rank of the corresponding original at $j_0$ persists mod two by universal coefficients. Mirror duality reverses both gradings over $\mathbb Q$ (dualize the cube). Thus **any one** such cell forces $i_0$ by Bloom, and two distinct such cells rule out that side. In particular
```math
\boxed{v=j_0+2-3i_0}.
```
The checker `force.py` tries both ends, reversing coefficients and negating the degrees for the mirror. For each unit end it checks the recorded cell or cells in `allcells.json` by direct rank calculation. It discards impossible $`v<3`$ and aborts if any required $v>11$. This bound of eleven belongs only to the present inputs.

## 5. A polynomial and two cheap constraints

For fixed $v$ we must still deal with **unbounded parallel multiplicities** in $H$. We derive a comparison that uses no bound on the number of crossings.

Let $P$ be the normalized Jones polynomial with the all-A leading monomial factored out, i.e. divide by
```math
(-A^3)^{-w}A^{N+2s_A-2}(-1)^{s_A-1}.
```
The exponent of $t$ in this monomial is $(v-3n_-)/2$. In a state omit $d$ ordinary black edges (resolve them B) and include the mark if $p=1$ (also B). The black spanning subgraph, with $k'$ components including isolated vertices, has
$m-d+p-v+2k'$ boundary circles by Euler characteristic. Its contribution to $P$ is
```math
(-1)^{p-d} t^{d+1-k'}(1+t)^{m-d+p-v+2k'-1}.
```
Indeed the change from the all-A bracket weight is $A^{-2(d+p)}$ and one factors $-A^2$ out of each extra circle.

Compress the ordinary parallel classes to simple edges $i$ of multiplicity $\ell_i$. Put $z_i=(-t)^{\ell_i}$. For a subset $S$ of simple edges let
```math
W_S=\prod_{i\notin S} z_i\prod_{i\in S}(1-z_i).
```
This groups the ordinary-edge factors, since an omitted copy contributes $-t$ and a present copy contributes $1+t$. All choices in a nonempty bundle have total weight $1-z_i$. Write $k$ for the number of components **before** adding the mark. With $p=1$ it drops by one just if the terminals are separated. Adding the two marked choices gives
```math
R=t^{-1}(1+t)^{v-1}P=\sum_S W_S f(S),
```
```math
f(S)=
\begin{cases}
-t^{1-k}(1+t)^{2k-2} & 0,1\text{ together},\\
t^{-k}(1+t)^{2k-3} & 0,1\text{ separated}.
\end{cases}
```
In particular $t^vR$ has a polynomial expression with nonnegative exponents, multilinear in the $z_i$.

**Coefficient lemma.** In $U$ sum $r-1$ over parallel classes of size $r$ and add the number of length-three paths from $u$ to $u'$ in the simplified $U$. Call the result $L$. Then
```math
R=-1-Lt+O(t^2).
```

To prove this use the individual-copy version of the sum and let $T$ be the omitted set, $d=|T|$. Since $\sum W_S=1$, compute $R+1$ using $f+1$. Terms with $k=1$ vanish identically. For $k\ge2$ every component needs at least two cut edges, and the two terminal components in the separated case each need at least three. Summing degrees gives $d\ge k$ together, $d\ge k+1$ separated. An edge omitted within a component only increases $d$. Thus the constant vanishes in $R+1$, and only equality gives linear terms.

By graphic duality the rank of $T$ in the full white graph is
$d+1-k+\epsilon$, where $\epsilon=1$ in the separated case and 0 otherwise. Indeed the complement in $G$ has $k-\epsilon$ components. Also the dual marked edge is spanned by $T$ exactly when $\epsilon=1$, by the same rank formula after adjoining that edge.

* Together and $d=k$ means rank one, precisely a subset of at least two edges from one white parallel class. Such a set cannot span the mark. Its contribution is $-(-1)^d$. Summing over a class gives $-(r-1)$.
* Separated and $d=k+1$ means rank three and spanning the mark. There must be a length-three path, since shorter paths are forbidden. There is no room in the rank for extra edges except on its four vertices. Chords are excluded by the same distance condition, so the only freedom is to take a nonempty subset of the parallel copies of each of its edges. Conversely all these choices work, since $d\ge3$ forces $k\ge2$. Their summed contribution is $(-1)^3=-1$ per simplified path by the binomial theorem.

This proves the lemma. In particular if $c_0,c_1,\ldots$ are the Jones coefficients in ascending order on the chosen side and $J_{\rm rel}=\sum c_i t^i$, then
```math
L=v-1+c_0 c_1,\qquad t^vR=-c_0 t^v(1+t)^{v-1}J_{\rm rel}.
```
Here $P$ starts with $-t$ and $|c_0|=1$.

**Opposite end.** Let $b$ be the number of common neighbors of 0 and 1 in the simple support. If $b\ne1$ then
```math
m=\operatorname{span}_t J+2.
```
In fact repeat the expansion after mirroring and exchanging colors. Now ordinary cuts have size at least two, also for separating cuts, since the original black mark has no parallel. Thus $d\ge k$. Together contributes nothing to the constant of $R+1$, and separated equality now gives rank two spanning the mark in the opposite dual. These sets are nonempty choices on both edges of a length-two path, by absence of mark parallels. Each path contributes $+1$, so the opposite constant of $R$ is $-1+b$. If nonzero, both actual Jones ends lie exactly one step inward from their all-A and all-B estimates. The two raw least exponents (one for the mirror) sum to $(v+(N+2-v)-3N)/2=1-N$ by Euler's formula. The span is therefore $N-3$. This is also consistent with the end formulas of [Lowrance–Spyropoulos, Theorem 3.1](https://nyjm.albany.edu/j/2017/23-71v.pdf). We impose **no** such bound when $b=1$.

**Cut interpretation.** White parallel pairs are precisely the two-edge cuts of $H$ not separating the terminals. A length-three path corresponds to a three-edge cut separating them, up to white parallel copies. Indeed the dual cycles are bonds, and a separating three-cut is minimal by the cut lower bound. These statements include the mark in the full graph when passing from a separating cut to a bond. Two black edges parallel to each other cannot form an ordinary nonseparating two-cut, since this would make their simple edge a bridge of the biconnected support.

Increasing multiplicities cannot increase $L$. In the dual this subdivides ordinary edges if the new copies are drawn next to the old ones. Subdivision can only destroy parallelisms and cannot create a new path of length three since no shorter path was available. The cut description proves independence from embedding.

There are at least $L$ independent binary cut vectors of the specified types in $G$ (retain the mark for separating cuts). Within each white parallel class take pairs consisting of a fixed edge and each other edge. In addition choose one representative per simplified length-three path and close it by the mark. After collapsing classes linearly over $\mathbb F_2$ these latter cycles are independent. Each has a private middle edge, since the two white neighborhoods are disjoint and that edge cannot be incident to a marked vertex. The first vectors are independent and vanish upon collapse. Duality proves the assertion. Equivalently the corresponding shore indicators with one prescribed vertex outside are independent, since $G$ is connected. In particular $L\le v-1$.


## 6. Exhausting the simple supports

The following gives the completeness argument for `supportcheck.cpp`. For each forced $v$ let the goal be the minimum $L$ among its targets and the limit be the maximum of $\operatorname{span}_t J+2$. Bounds using these extrema relax each individual test.

1. Delete the two terminals. Generate simple graphs on the remaining $v-2$ vertices inductively by adjoining a vertex with every subset of the preceding vertices as neighbors. The planar simple graph edge bound $3n-6$ for $n\ge3$ applies also to every intermediate induced graph. At any deduplication the stored integer is the actual edge set in some vertex order, so equality can only identify isomorphic graphs. The labeling routine selects vertices by degree and adjacency to the ordered prefix and tries ties. It treats the unordered marked pair first when present. Completeness needs only that the displayed labeling is a permutation. Extending any representative by all subsets covers every extension up to isomorphism.
2. Reinsert the terminals with their mutual marked edge and every possible pair of nonempty neighbor sets $a,b'$ in the interior, ordered by cardinality by symmetry. Impose simple minimum degree two, the planar edge bound and connectivity after each single vertex deletion (including the terminals). If the common-neighbor count is different from one, the ordinary simple edge count cannot exceed the limit.
3. For exactly one common neighbor, a counted separating cut uses at least one edge on the two-edge path through that neighbor. Therefore each of the independent shores of Section 5 restricts to an interior shore with at most two interior cut edges. Projection to the interior loses at most one dimension since one terminal's bit was fixed. Enumerate all interior subsets $h$ with cut size $d_h\le2$ and take their binary rank. Reject if rank plus one is below goal. Also count possible full shores. When the terminals are together outside, require $h\ne\varnothing$ and $d_h+|h\cap a|+|h\cap b'|\le2$. When the first terminal is inside and the second outside require $d_h+|a\setminus h|+|h\cap b'|\le3$. These are upper bounds on the number available, since weights can only increase cut sizes. The preliminary skip on an interior graph requires failure of both the rank bound and the edge limit even with just two attachments.
4. On the full support list all nontrivial shores with terminal 0 outside by binary reflected Gray code (bit flipped at step $i$ is the trailing-zero index of $i$). Omit the mark when forming ordinary cut masks. Count nonseparating pairs and separating singletons, pairs and triples. Fewer than goal is impossible. Start ordinary multiplicities at one. Every separating singleton must have weight at least three. For each separating pair not yet covered, branch on raising either member to two. Every admissible assignment dominates a resulting vector componentwise, since one member must be raised. A singleton cut cannot occur in another separating cut of simple size two here. Indeed its symmetric difference with such a pair containing it would be a nonseparating singleton. The same argument for a separating triple would leave two edges, but such a triple with a tripled member is already overweight. A cut mask determines a unique shore with 0 outside by connectivity. Prune by total weight above the limit only when the common-neighbor count differs from one.
5. Each resulting lower vector satisfies both cut constraints. Calculate its $L$ using nonseparating pairs of weight two and separating masks of weight three. For the former, every pair in a white parallel class occurs, so taking the smallest index paired with each member gives its representative. For the latter, retain once each set of representatives. The multiplicity of an edge within a cut is fixed by the vector. A class with several copies in the **black** graph cannot have a member in a white parallel pair, because every cut using one must use them all, which would force a bridge in the simple graph. Thus the mask representation loses no path distinctions. By monotonicity it is safe to discard vectors scoring below goal.

All arguments need only be correct for planar inputs. Superfluous nonplanar graphs can remain. The outputs `supports3` through `supports11` are sorted distinct strings of digits 0 to 3 in lexicographic vertex-pair order omitting 01. Each describes absence or a positive lower bound, **not** an upper bound. The generator's internal bit order is by larger endpoint first. In contrast, `big.cpp` reads the printed order and uses that order for all survivor masks.

## 7. Exhausting multiplicities by congruences

For each lower vector $b_i$ write $\ell_i=b_i+d_i$, $d_i\ge0$. Evaluate the Section 5 identity at $t=-32$ modulo $2^{128}$. We use $t^vR$ to avoid division. A necessary equality now has left side
```math
\sum_{I} A_I\prod_{i\in I}32^{d_i}.
```
The constant term here refers to variables $32^{d_i}$, not to $t$.

`big.cpp` first computes the value $t^vf(S)$ for every absence mask by recursive merging of connected components, keeping all vertices of a component marked with the same bit set and restoring the sets on return. To interpolate the multilinear expression, in each coordinate the coefficient of $z_i$ is the absent value minus the present value. Multiply that difference by $32^{b_i}$ to absorb the lower bound. This is exactly the successive array difference loop. Reordering the variables to put cut edges first does not change the test. Each target uses the right hand side in Section 5 with its own $c_0$, coefficients, score and length bound.

In a node, some $d_i$ have been fixed by substitution. Those still free have lower bounds $h_i=n+1$ before the pivot and $n$ from the pivot on. Start at $n=0$, pivot zero. For current coefficients compute
```math
p=\min\big(\{128\}\cup\{\nu_2(A_I)+5\sum_{i\in I}h_i:I\ne\varnothing,\ A_I\ne0\}\big).
```
The low $p$ bits must agree with $A_\varnothing$. Drop targets that fail this, exceed their allowed minimum total, or cannot attain their required score. At $p=128$ emit all still possible targets and stop the branch. If there are free variables the row must be treated as a family, even if its printed minimum is large. Otherwise recurse on fixing the pivot to $n$ (substitute $32^n$ and remove it) and on increasing its minimum to $n+1$ (advance the pivot). At the end of a sweep advance $n$ and reset the pivot. These branches cover all assignments by induction. After 26 complete sweeps even a single free variable makes a nonconstant term zero, so the recursion is finite. No claim that congruence implies polynomial equality is needed.

The total passed down is the minimum possible sum of weights. The variable named `loss` is an **upper** bound for attainable $L$. In each original white parallel class only unchanged members can still form pairs, giving at most their count minus one, truncated at zero. A surviving simplified length-three path must have all its edges outside nonsingleton white classes unchanged. For edges in those classes the bound optimistically allows any representative, whether or not one survives. This also covers paths traversing a black bundle of two or three edges, all forced together by a cut. These conditions can change only when an increment first becomes positive. Recalculating on that sweep suffices.

The support masks fit in 64 bits ($\binom{11}{2}=55$). Ordinary simple edges number at most 26 under the planar count bound, within the signed 32-bit masks used in the generator. The polynomial stage aborts above 22 variables. Coefficients use unsigned 128-bit wraparound. Shifts for fixing a variable use $5n\le125$ because otherwise the terminal test already applies. The cap 999 in the unbounded case is inactive since $`22(3+26)<999`$. Valuations are taken only for nonzero residues. There are no floating-point pruning rules.

## 8. Checking surviving marked graphs

The survivor format is the word `survivor`, knot/side, decimal support mask, number of free variables, then ordinary multiplicities in increasing occupied-bit order. The checker `medial.py` allows an unresolved outcome. It will not exclude a planar family with free variables or a diagram too large for the skein code.

`rotations.py` supplies untrusted witnesses. A nonplanarity witness is a subgraph whose degree-two vertices suppress to $K_5$ or $K_{3,3}$, checked by edge membership and explicit suppression. For a positive embedding, put the mark first and expand each bundle in opposite orders at the ends. At one endpoint of each edge assign ports 0,1 and at the other 2,3. At each vertex join the second port of each pair to the first port of the next pair in cyclic order. This is the alternating medial diagram with one checkerboard region around each vertex. Reverse the over/under information on the mark. The program checks every slot and independently counts the faces of the medial rotation system to verify that the embedding is spherical. The corner pairs give precisely the intended black regions. A global choice of the opposite crossing convention would mirror the diagram.

Only one embedding is needed. By [Cheng and Gao, *Mutation on Knots and Whitney's 2-Isomorphism Theorem*, Section 3 and Theorem 4.1](https://actamath.cjoe.ac.cn/Jwk_sxxb_en/EN/article/downloadArticleFile.do?attachType=PDF&id=21993), plane realizations of the same biconnected signed planar graph are related by the embedding twists, which on the diagrams give isotopies and mutations. In particular starting with a knot every embedding gives a knot. Geometrically one reflects a disk meeting the rest at two vertices, which on the medial diagram rotates a two-string tangle about an in-plane axis, reversing crossing heights as well as the planar orientation. This keeps the edge signs. The theorem applies to the graph with the full parallel bundles and the one exceptional sign. We use the implication from isomorphic signed graphs, with no alternating hypothesis on the knot.

For clarity, the skein invariances used here follow by expanding a four-end tangle in the bracket or the regular-isotopy Kauffman skein. For the bracket the two crossing-free pairings suffice. For Kauffman, order and direct the two traversals and then the closed components, choose basepoints, and switch the first under-encounters to make the diagram descending. Each switch by the skein relation also gives terms with fewer crossings. Descending components separate by height and straighten in order, up to framing twists, to unknotted arcs and unlinked circles. For the two arcs this gives either planar pairing or the crossing pairing with one overpass, and the other overpass can be expressed by the same skein relation. Thus the two planar pairings and one crossing suffice. Each is fixed by all three allowed half-turns, since a planar reflection in this operation also interchanges heights. Framing and circle coefficients are scalars. On a knot a mutation either reverses both internal strand directions relative to the transported orientation or neither, because the endpoint permutation preserves the two incoming ends as a set or sends them to their complement. Therefore writhe normalization is unchanged.

The two short C++ evaluators use the unoriented relation
```math
\Lambda(D_+)+\Lambda(D_-)=z(\Lambda(D_0)+\Lambda(D_\infty)).
```
Normalize the unknot to one, positive and negative curls by $a^{\pm1}$, and extra circles by $\Delta=(a+a^{-1})/z-1$. At $(a,z)=(1,3)$ this gives the Brandt–Lickorish–Millett–Ho $Q$ specialization. If it agrees, evaluate the Kauffman polynomial at $(3,5)$ and $(1/3,5)$, multiplying by $a^{-w}$ for the initial knot. Compare both mirror choices. All evaluations are modulo $2^{64}$ where 3 and 5 are units. In all three tests $\Delta=-1/3$, so the empty link is assigned $-3$. A discrepancy suffices.

More explicitly, traverse successive components starting at the least unused port. At each crossing first encountered under, accumulate the two smoothed values times $z$ with the running sign, switch the crossing and negate the running sign. The final descending diagram is an unlink with value $a^{w_{\rm desc}}\Delta^{c-1}$ on $c$ components. In the port convention of `kauffman.cpp` the descending crossing contributes $a$ if the second incoming port follows the first cyclically and $a^{-1}$ otherwise (reversing this convention just exchanges the two evaluations). The original sign is reversed from this when the first visit was under. Smoothing splices the adjacent port pairs and multiplies by $\Delta$ whenever a closed component disappears. The recursion thus implements the skein relation by induction on crossing number, with a finite traversal at each level. For a link with several components a writhe convention would require attention to orientations. Only knot inputs need to agree, and internal smoothings use the regular-isotopy invariant without ambient normalization.

## 9. Logical conclusion

For each two-switch row outside Section 3, if genus one were possible, one of the two sides forced in Section 4 would have a graph appearing above a lower vector of Section 6. Its weights would give a surviving residue in Section 7 and its embedding could not be rejected in Section 8. This implication uses no bound on the number of moves in any isotopy and no assumption that similar invariants identify a knot. The full replay in the accompanying computation tests the negation of that necessary condition, reporting inconclusive rows explicitly. Combined with the certified upper bounds it yields the table. Exact run totals and reproduction commands are in `README.md`.

## 10. A small worked exclusion independent of the large enumeration

For 11n_118 the ordinary Jones polynomial in ascending steps of two in $x$ starts at exponent 4 with coefficients $(2,-2,3,-4,4,-3,2,-1)$. Only the mirror can be the A side. The original has nonzero rational homology at $(7,19)$, so the mirrored data force $v=-19+2+21=4$. In this case one can dispense with the support and cut pruning completely. Label the four vertices, fix the mark and give all five other pairs arbitrary nonnegative multiplicities. Zero means absent. Evaluate the formula for $t^4R$ at $t=-16$ modulo $2^{64}$. Each weight $16^h$ has the same residue zero for all $h\ge16$. The target is $t^4(1+t)^3$ times the reversed coefficient polynomial since the first mirrored coefficient is $-1$.

The standalone check in `eleven.py` verifies the Jones and homology inputs directly. It computes 32 values of $t^4f$ by Boolean transitive closure. Taking each coordinate in turn, replace adjacent absent/present entries $a,b$ by $16^h a+(1-16^h)b$ for each $h=0,\ldots,16$. None of the $17^5=1,419,857$ leaves has the required residue. This gives an especially short exclusion of genus one, including diagrams of any size. The two-switch witness in the main file completes this case.

## 11. Three entries from Jablan's list

The two examples in DL Example 6.2 can now be read unconditionally. The nonunit high coefficient rules out one side in each. For 12n_809, $(j_0,i_0)=(-5,-4)$ gives $v=9$ and $L=7$. For 12n_835, $(-13,-7)$ gives $v=10$ and $L=8$. Neither has any surviving vector after Sections 6–7. The certified endpoints have 14 and 16 crossings, respectively, and the last two crossings in each suffice as switches. Both knots therefore have genus and dealternating number two.

For 12n_749 both sides have unit coefficients. The possible $(v,L)$ pairs are $(7,6)$ and $(8,6)$. The latter has no survivor. The first has fourteen planar comparisons that agree at $Q(3)$. For the original knot the two residues of Section 8 are $29604446001$ and $13538775315096203921$. For each of these candidates they are $228446001$ and $7359604373556109969$. The sets are disjoint. This illustrates why stopping with a single polynomial evaluation would give a weaker result. All side choices can be audited in `sides.tsv`.
