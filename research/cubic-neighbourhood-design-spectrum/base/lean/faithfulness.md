# Meaning of the Lean theorem

[Forbes and Rutherford §§1–2, §5](https://arxiv.org/pdf/2409.10159v2) define the design and its neighbourhood construction. The theorem `Cubic.exists_order_34` in `Order34.lean` is a concrete existence statement for the formerly undecided order 34. It quantifies over an adjacency table, the extra blocks, and a ranking witnessing connectivity.

* Vertices are `Fin 34`. The list `List.finRange` contains each once. The use of `Pairwise` checks each unordered pair exactly once, in the order given by this list.
* `SimpleCubic` makes each open neighbourhood a list of three distinct other vertices. Symmetry makes membership the adjacency relation of an undirected simple graph.
* `GirthAtLeastFive` bounds the size of the common neighbourhood by zero for an edge, one for a nonedge. A common neighbour of adjacent vertices gives a triangle. Two common neighbours of nonadjacent vertices give a quadrilateral. Conversely any triangle or quadrilateral violates one of these tests.
* `ToZero` gives every vertex other than zero a neighbour with smaller natural-number rank. Following such steps must reach zero. This certifies connectivity.
* `blocks` puts the vertex before its open neighbourhood for each vertex, then appends the supplied remainder. `Design` checks four distinct points per block, replication (34 + 2)/3 = 12, and multiplicities two and one. The Boolean membership tests use ordinary decidable equality on these finite labels.
* Lists allow counting occurrences directly. Repetition of a block even in a different order would make every pair of its four points adjacent, impossible under the girth test. Thus the representation also gives a set of blocks.

The program `make.py` translates the text witness and supplies a ranking via breadth-first search. Its correctness is unnecessary for the Lean existence theorem. The concrete declarations can be read directly. All four computational proofs use `decide +kernel`. The toolchain is copied from the requested formal-conjectures installation. Only Std is needed. No search, exclusion at order 28 or claim of priority is formalised.
