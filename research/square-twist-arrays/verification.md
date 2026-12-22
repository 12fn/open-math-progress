# Reproduction and certificate conventions

Run `bash verify.sh` from the page folder with Python 3.10 or later and `diff`. The main checks use only the standard library, integers and exact fractions. No network or Lean installation is needed. The script enables assertions. Set `PYTHON` to choose an interpreter.

For individual commands enter [checks/](checks/) first. Run `python3 -B check.py` for the mesh examples and strip certificate, or `python3 -B stripcheck.py` for the certificate alone. The script compares the former with [checks.txt](checks/checks.txt). It also compares the output of `python3 -B findstrip.py` with [strip.txt](checks/strip.txt) without changing either file.

The paper proofs of Theorems 1–4 do not require these programs. The sufficiency claim of Proposition 5 uses only the 32 rows in [strip.txt](checks/strip.txt) and the standalone checker. No Lean formalization is claimed.

## Generic mesh checker

[exact.py](checks/exact.py) has no formulas for twist geometry or the proposed orders. Its inputs are counterclockwise convex polygons of the **original** sheet, a root face, and a signed bit index per crease. The mesh generators give the intended sheets explicitly.

* [arrays.py](checks/arrays.py) builds the alternating array from the four rotated corners at each center. Q indices give the southwest grid index of the interstice, with $`-1`$ possible. D indices label twists starting at the bottom left. H(i,j) and V(i,j) start at twist (i,j) and go right or up, allowing the starting coordinate $`-1`$ for left or bottom stubs.
* [uniform.py](checks/uniform.py) constructs a skew finite array with all twists of the same handedness. Its command parameters in the output are k,s with $`\ell=s+1`$.
* [triangular.py](checks/triangular.py) constructs three complete hexagons and all incident pleats and triangles. Its output parameters are triangle side and longitudinal run. The transverse width is $`\sqrt{3}`$. Coordinates (x,y) represent $`(x,y\sqrt{3})`$ in this test. Fractions stay rational in the basis because a vector perpendicular to (x,y) in metric diag(1,M) can be taken as $`(-My,x)`$. This vector has squared norm M times that of the input. Mapping an edge and its perpendicular with the required parity thus fixes the entire isometry in either metric.
* [mixed.py](checks/mixed.py) realizes mixed handedness by summing transverse shifts and choosing the minimal row and column origins for the spacing bound of the appendix.

The checker verifies convexity, incidence orientation, the boundary walk and agreement of all paths in the face adjacency graph. It reflects along each shared segment, starting at the root. It then cuts all image segments at proper intersections and collinear overlap endpoints. On each open piece, a midpoint displaced by a formal infinitesimal in either normal direction gives the exact face set on that side. Half-plane signs are evaluated as pairs of constant and linear coefficients. Every bounded open region touches such a segment, and the unbounded region contains no paper. Equal sets can be merged for transitivity, while all line constraints are collected before merging.

One variable compares each overlapping unordered pair. Write $`X<Y`$ for a literal. A common triple forbids both cyclic orders. For a turning pair X,Y and a continuing Z, the two comparisons with Z must agree. For two turning pairs on the same side, the number of true comparisons across the pairs must be even. In a total order the two excluded arrangements up to within-pair labeling are precisely the alternating ones. No independent through variable is needed, since one comparison is used throughout each convex pair intersection. The checker implements all these requirements and fixes the order at every crease using its signed bit. The complete binary search in `witness` simplifies clauses forced by units and splits both ways on an unassigned comparison when necessary. A failed search thus excludes *all* orders, including ones differing by region.

The proposed orders are generated separately in the mesh modules. The checker enumerates signs of the incident pleats in each face set, verifies an exact permutation, and reduces the comparison truth tables by deleting irrelevant bits. Repeated occurrences must agree as Boolean functions. Every clause is then verified over every assignment to the union of its input bits. This covers all global words simultaneously for each mesh. For close boundary cuts the comparison functions computed on a larger sheet are checked on a separately constructed shorter sheet. Directly rebuilding from visible faces alone can lose sign information.

The output field `cells` counts distinct nonempty active face sets, `pairs` and `trip` count simultaneous pairs and triples, `tort` and `tt` count distinct taco-tortilla and same-side taco-taco constraints. Local word counts are summed over active sets. In particular these counts are not numbers of whole-sheet assignments. The contact test has 28 same-side coincident-turn constraints, and the short-gap obstruction has one. The short-gap search uses every one of its 85 pair comparisons, 239 triple tests, 121 pass-through exclusions and one nonalternation test in the initial problem, in addition to the seven fixed signs. Section 5 also proves impossibility independently with six projected orders.

## Standalone certificate

[findstrip.py](checks/findstrip.py) uses the generic search for the two-twist strip. [stripcheck.py](checks/stripcheck.py) imports none of that code. It directly specifies all folded polygons and crease segments, partitions the image into exact triangles, and reads only the text certificates. See §7 of [proof.md](proof.md) for bit order, event calculation and completeness. The 96 negative words are excluded by the two paper arguments. The file is useful only for the 32 positive words.

[explore.py](checks/explore.py) tests the conjecture separately. It records evidence in [explore.txt](checks/explore.txt) for the further angle-dependent conjecture. The script checks every prediction and compares the counts with the saved values. Its finite counts are not used as a proof of the conjecture.

## Checks of the disjoint-pair bound

[pairs.py](checks/pairs.py) locates longer edges by tracing the four outgoing directions at each twist on a doubled integer lattice. It compares the resulting pairs with the parity formulas, including borders and both choices of starting hand. For each of the four choices of signs it tests all six possible three-layer orders. It also checks both required crossings in 168 pairs on meshes built by the main proof's code.

[counts.py](checks/counts.py) uses those mesh routines and a separate counting algorithm. Comparisons forced equal by a continuing sheet are identified up to sign. The remaining constraints exclude three-cycles and interleaving. The search branches on the pleat signs before any free comparisons. Once a sign word has a witness, further orders for it are ignored. Each witness is checked directly for crease signs, transitivity and both crossing tests. It also finds a witness on each of nine short-pitch sheets up to 4 × 4. These computations give the table in [Short pitches](short-pitches.md).

## Referee programs

The [referee report](audit-opus/AUDIT.md) describes separate programs in [audit-opus/](audit-opus/). The optional part of the script calls the two-twist tests from `t3.py` if the `python-sat` package provides Glucose4 and Cadical153. It checks three short pitches, equality and a change in the upper margin. It also uses `t7.py` to check the same-handed examples with equal lengths and with longer outer arms. Other referee experiments are outside the script. Run them from that directory with assertions enabled. For the triangular tiling use `t5.py`, which restricts the order from a larger sheet as in §6.3. The report explains the failed trial on an incomplete patch in `t4.py`.
