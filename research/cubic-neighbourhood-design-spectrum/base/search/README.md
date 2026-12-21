# Discovery programs

Run all commands from the parent project directory. The discovery code here is untrusted. None is imported into a checker. Use the independent audit described in [README.md](../README.md) for verification.

## Order 34

The choice of symmetry accounts for the two exceptional labels. Eight orbits of length four leave two vertices. Interchange those two vertices, put an edge between them and connect each to alternating points of the first four-orbit. Each of the remaining sockets in a four-orbit represents one unsatisfied degree at every translate. An opposite matching within an orbit uses one socket. Between orbits a matching is specified by its shift.

[lift.cpp](lift.cpp) samples these matchings, checks radius-two balls and expands four-subsets to candidate block orbits. For each pair orbit represented in a candidate, the number of pair occurrences after development must equal the orbit size. Since the translates act transitively on the pair orbit, this gives coverage exactly once. A sparse-set version of Algorithm X searches for a partition of the pair orbits. The node limit and seed are discovery settings and have no role in the positive proof.

~~~bash
./run g++ -std=c++20 -O3 -march=native search/lift.cpp -o search/lift
./run ./search/lift 34 4 250000 1 | sed 's/ *$//' | cmp - cert/34.txt
~~~

## Order 28

The other programs have no node limit on their exact-cover calls. The arithmetic heuristic in the bipartite test has an iteration limit. Failure to certify by that limit triggers the exact fallback.

* [inv.cpp](inv.cpp) explores orbit quotients in discovery order, starting from all attachments or from a single root. It uses individualisation and colour refinement for a duplicate key, normalises shifts by joining components and invokes the sparse-set solver. The independent verifier instead fills an upper triangular table by degree, compares actual permutations, builds a breadth-first forest and uses dense row bit vectors for the cover. The 16 input tuples in [cases](cases) are checked against a separate list in the verifier and derived in the proof.
* [gen7.cpp](gen7.cpp) takes a rooted cubic tree of depth three, with a prescribed edge between two leaves in different branches. This puts the root on a seven-cycle. Girth at least eight would need at least 30 vertices by growing depth-three binary trees on both sides of an edge, since any collision would give a cycle of length at most seven. Hence the root can be chosen this way. The generator adds edges where there is little slack and tests isomorphism using walk counts and bijections. The independent census does not prescribe that edge or that the root be on a seven-cycle.
* [high.cpp](high.cpp) tries unrestricted covers with the identity permutation. Its two arguments select a modulus and a zero-based residue of the zero-based input row number.
* [genb.cpp](genb.cpp) builds the rows of a cubic bipartite incidence matrix, keeping the rows sorted and ordering columns within indistinguishable prefixes. Duplicate detection compares the incidence graphs without fixing the two sides. The independent census instead counts labelled point systems by introducing unused points with multiplicity.
* [bip.cpp](bip.cpp) tries to approximate a nonnegative solution to the pair versus clique linear system by accelerated projected gradient iteration. It rounds multiples of the residual vector to integers and tests the strict inequality in the proof. The first two arguments select a modulus and residue of the one-based row number. With third argument 2 the program writes price records. With 1 it performs the exact fallback for every row lacking an integer certificate. The verifier independently checks the integer inequalities and uses a different fallback.

[reproduce.sh](reproduce.sh) gives the full commands. The output of search/bip in price mode is a stream. Keep the stream compressed on disk as in the shipped certificate. The log columns from the search are diagnostics, including cumulative CPU times, and are not part of the proofs.
