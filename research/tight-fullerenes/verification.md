# Certificate formats and why the checks work

Run the commands in [README.md](README.md) from this directory. Both checkers use only the Python standard library. Neither imports the generator, relies on a graph library or uses Python assertions that optimization can turn off.

## Positive witnesses

[cert/spheres.json](cert/spheres.json) is a list. Each record has a primal order `n` and a list `triangles` of oriented triples of integer labels. Each triple is one dual triangle, or equivalently one primal vertex incident with the listed faces. [construct.py](construct.py) supplies them directly from §1 of [proof.md](proof.md). No search is required.

[check.py](check.py) knows no formula for the triangles or their labels. It does the following.

1. Require exactly the indicated number of distinct triangles, each with three distinct vertices. Interpret each triple in all three cyclic positions. For each directed edge require one occurrence and require its reverse. Glue across that pair. The checker builds the primal adjacency list, tests that each vertex has three distinct other neighbors and traverses the whole graph.
2. At each label, build the permutation taking the first to the second member of every corner there. Verify that it is a single cycle of length five or six. In the code, each link entry is represented on the rim by the pair of primal vertices on the corresponding primal edge. The single-cycle test traverses the permutation for the full length, verifies distinct edges and return to the start. These edge and link conditions give a connected closed simplicial surface. Its Euler characteristic must equal two, so it is a sphere. Require exactly twelve pentagons as a redundant check.
3. Make an auxiliary graph whose vertices are primal edges and whose links join opposite edges within each hexagon. Edges incident with only pentagons can be ignored. The maximum degree is two. Every cycle traverses whole hexagons via opposite edges, and successive links must use different faces because a given face pairs an edge only once. Conversely a railroad traces a cycle, possibly repeated. The three passages of a hexagon are separate links, so intersections are harmless. Removing paths starting at degree-one vertices leaves exactly the cycle components. Require no surviving edges.

Thus the finite checks include a second test of tightness independent of the least-label argument. The default invocation also checks the list of orders. The stdin mode validates individual witnesses without a coverage constraint.

## Impossibility certificate for 22

This is a second argument independent of the separating-triangle proof. Any putative triangulation at 22 has one degree-six vertex. Removing its open star leaves a triangulated disc with boundary degree word `[4,4,4,4,4,4]`, since each boundary vertex loses its edge to the removed vertex. The interior degrees are all five. Chords are allowed.

The file [cert/no22.json](cert/no22.json) is an ordered list of impossible boundary degree words. The generator [exclude.py](exclude.py) uses a recursive search with memoization. The verifier [check22.py](check22.py) uses forward proof checking, with earlier lines available under all cyclic shifts and reversals. It does no recursive search. Soundness follows by induction over lines.

For a disc of boundary length b and k interior vertices, Euler and triangle incidence give 3k + 2b − 3 edges. Hence the sum of boundary degrees is k + 4b − 6. A smaller sum is impossible, as is any boundary degree below two. The special two-entry word describes a single edge, allowed only as [1,1].

Expose the triangle on the edge between last and first. Its third vertex is either internal or already on the boundary.

* For an internal vertex, erase the exposed triangle and the edge. The two old endpoints lose one in degree. The new boundary vertex has degree five. This gives the single longer word checked by the verifier.
* For a boundary vertex, deleting the triangle and the edge leaves two polygonal pieces meeting at that vertex. Either piece may be just a single edge. The two old endpoints lose one in degree each. The other degrees carry over except at the meeting vertex, where the two positive degrees must sum to its old degree. For each possible meeting vertex the verifier separately collects all degrees still possible on each side, then tests that no such pair sums correctly.

The line is accepted only if every option is excluded. Being conservative about which smaller words are still possible cannot lead to a false refutation. The final check requires the six 4s among the excluded words.

## Negative controls

[mutate.py](mutate.py) checks the unmodified inputs first. Then it requires specific failures for a missing order, a false order, a collapsed triangle, a duplicate triangle, a flipped orientation, and a substitution at 30 by two pentagonal caps sharing a belt. The last input passes the entire sphere and fullerene check before failing the railroad test. It also tests an omitted root, an unsupported root, and an attempted refutation of the realizable triangular disc. [lean/Mutation.lean](lean/Mutation.lean) covers a separate rotation corruption. None of these tests modifies the stored certificates.
