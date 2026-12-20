# Scope of the Lean checks

Run from the task root. Use Lean 4.33.1 and the installed Mathlib via the FC environment variable as in [RESULT.md](../RESULT.md). No package update or build of the upstream checkout is needed. The two Lean files to check are Bounds.lean and Cases.lean. The latter includes the text of Cuts.lean, then literal instances. The printer uses the inputs and certificates, with no imports of the search code. Re-render and compare before checking to audit that translation.

## Linear algebra

In [proof.md](../proof.md) §2 and [the paper, (1)](https://arxiv.org/pdf/2209.06320), use a product decomposition with r terms, flattening at one site and two equal halves of dimension R. Instantiate K with the complex field, V with the coordinates of one half and W with the r term indices, identifying the two half coordinate spaces. In `RingRank.slice_bound` the map A is the transpose of the paper proof's V matrix, B is its U matrix, and D contains the contracted single-site values. Thus ker D is exactly the coordinate space of the k killed terms. The rank assumptions are the two full halves, and the rank bound on their contracted slice.

The proof counts losses by intersecting two pairs of subspaces. The premise about x permits a cost of one if ker D is not contained in range A. Containment means every relation among the V columns vanishes on the killed indices, since range of the transpose is the annihilator of the kernel. Likewise a cost y of one is permitted if ker B is not contained in range D, meaning a U relation is visible there. By (2) each nonzero wrong projection gives such a failure on the opposite side. Thus `slice_bound` proves the numerical inequality with the two **indicators** of failure. This suffices for the singleton and doubleton arguments. The stronger dimensions in (1) and the proof of (2) appear in the paper proof.

`three_axes` proves (4) from six inequalities, using dx,dy,dz equal to 0 or 1 according to conflicts. `conflict` is the arithmetic step in (3), given two disjoint counts and their lower bounds.

## Heptagon

The `Profile` interface records only consequences of the paired cuts at seven sites. X,Y are signed Pauli ray predicates on site and term, Z is unsigned. The x,y,z functions are the six counts. The three minimum assumptions are (1) with the two X and Z conflicts, and the Y pair. The two propagation assumptions are precisely the parts of the patterns from §3 needed by the argument. The budget uses disjointness of the rays. The conclusion of `RingRank.heptagon` is that any such profile needs at least twelve terms. The proof uses no model of the actual graph in this theorem. The construction of this profile from an arbitrary decomposition is a paper argument.

## Finite graph predicates

Sites are bits numbered from zero. A word (x,z) has letter I, X, Z, Y encoded as 0, 1, 2, 3 by `letter`. In `zMask`, XOR across edges computes the Z component of a stabilizer product with exponent mask x. For the supplied n-vertex labeled graphs, `only` enumerates every generator mask below 2^n to test that exactly the designated nonidentity element is supported in S. `clash` tests if any common site has different nonzero letters.

* `counts` checks all three axes at the specified vertex with a conflict per axis when requested. These instances cover the five-cycle and seven-site 42 and 44.
* The five `ring` instances check both supported words on the sets listed in §3. Their placement, propagation and conflicts are also checked from amplitudes by verify.py.
* The `leaf` instances check the ten weight-three words, axis coverage at every ordered pair, and the existence of conflicting affected words. The Z flip mask is computed from the neighbors of the second displayed site. Affected means an odd number of X components on that mask, equivalent to anticommutation.
* The `nine` instances check the witnesses and that the number of required terms at r = target minus one exceeds r. The factor 25 minus target equals q at that value of r.

All finite literal tests use `decide +kernel`. These are proofs about the Boolean expressions at the given inputs. Graph-state interpretation, faithful literal generation, inventory, the prism and upper certificates, and the analytic arguments of §§4–8 remain outside the kernel. In particular these files do not constitute a formalization of the entire rank theorem.
