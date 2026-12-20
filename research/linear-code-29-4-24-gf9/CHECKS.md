# How the proof replay works

Run `./verify.sh` from the repository root with Python 3, Bash and a C++17 compiler named g++. No third-party Python modules are used. The executable is built in a disposable local directory. The inputs are the two files under `cert/`. The checker does not read the search sources, any scout result, precomputed incidence tables or online data.

## Positive witnesses

[check/code.py](check/code.py) reads four lines of thirty digits. It works modulo $w^2-w-1$ over the three-element field, with $i=w+1$. Each test multiplies a message by the supplied matrix, accumulating unreduced integer components before checking divisibility by three. The program tests minimum weights at both prefix lengths. Rank follows because the minimum is positive.

## Planar exclusion

The reduction and justification of the cover are in [proof.md, Section 7](proof.md). [cert/plane.txt](cert/plane.txt) has three lines per case.

1. A list of empty lines, written as triples of base-nine digits, each denoting a normal vector. Each digit $a+3b$ means $a+bi$, $i^2=-1$. Triples are normalized with first nonzero entry one.
2. Permitted points, grouped into disjoint collinear rows. Commas separate points in a row and spaces separate rows. Triples use the same convention. The order within the row gives bit positions, starting with the least significant bit.
3. A stream of two-digit hexadecimal bytes, one per terminal prefix in the traversal below. Each byte gives **all** positions available in the last row after that prefix. A prefix consists of the selections in all but the last row.

[check/plane.py](check/plane.py) uses the $w$ basis, builds the projective plane by scaling triples, verifies coverage and reconstructs the permitted points, checking every partition. The frame-extension test enumerates 441 unordered pairs and proves coverage by closure under explicit invertible transformations. The checker requires all ten concurrent normalizations. It sends the row lengths, ten incident line indices per point and the mask stream to [check/leaves.cpp](check/leaves.cpp).

Here is a precise traversal for the verifier. Start with no points. At a row, try subsets in decreasing order of the binary subset mask. Retain only subsets of size at most four that keep every line at size at most four. Ignore branches with fewer than 28 attainable even allowing four for each later row. At the penultimate row, first bound the final row by the smaller of four and its number of currently available positions *before* the penultimate choice. Use that bound in place of four for this last row when filtering penultimate choices. For each surviving prefix compute the final mask, check equality with the next certificate byte and verify that the current population plus the smaller of four and the mask population is less than 28. Require exact end of stream.

A position is available if no incident line already has four selected points. Unavailability persists under additions, making the bounds safe. The replay stores four sets of line indices, for lines with at least one, two, three or four hits. Each row's own line is handled by the row size test. The verifier checks that this line contains no points in any other row, and that all other line incidences within one row are disjoint. If the selected subset hits lines $H$ outside the row line, the update for threshold $j$ is the old set union the intersection of $H$ with the old set for $j-1$ (threshold zero is universal). A fourth-threshold hit precludes another hit. This recurrence and the empty initialization give the counts by induction. Exhaustion is internal to the checker. No node counts or unverified pruning decisions are trusted.

## Independent production and negative tests

`./regenerate.sh` is optional. It builds [search/emit.cpp](search/emit.cpp), runs [search/make.py](search/make.py) and [search/witness.py](search/witness.py), and compares both outputs byte for byte. The generator constructs frame cases by cross products and frame permutations. Its search stores sets of **points**, restricts to available subsets and intersects selected points with lines to detect saturation. It uses the available capacities of *all* remaining rows at every depth. This produces the same stream since each capacity is nonincreasing up to selection of its row, and any prefix surviving the verifier's penultimate bound would have survived every earlier such bound. The producer is outside the trust base of replay.

[check/mutate.py](check/mutate.py), run last by `./verify.sh`, makes temporary damaged copies. It zeros one generator row, removes a concurrent case, removes a six-line case, duplicates a permitted point, flips one mask bit and deletes one mask byte. Each run must fail with the expected diagnostic. A clean verification precedes the negative tests.

For the separate kernel checks see [lean/faithfulness.md](lean/faithfulness.md).
