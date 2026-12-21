# Lean scope and correspondence

Use the locally built Mathlib from FC and the toolchain selected there. From the project root run

```bash
export FC=~/lean/formal-conjectures
systemd-run --user --scope -q -p MemoryMax=6G bash -ec 'lean/run.sh --version; lean/run.sh -s65536 Counts.lean; lean/run.sh -s65536 Strip.lean'
```

The wrapper sets the import path, uses two Lean threads and writes no build products. Both files were checked with Lean 4.33.1. The printed dependencies of `column1` through `column9` are empty. The arithmetic comparisons `lowInt`, `highInt` use only propext. Theorems `certified` and `result` use propext, Classical.choice, Quot.sound.

## Counts.lean

The graph is Zhang's [§2](https://minerva-access.unimelb.edu.au/server/api/core/bitstreams/cbbf657a-186d-5efe-8c97-9960ded05d57/content#page=3), in the notation of [proof.md](../proof.md) §§1,5. With the rectangle processed row by row, `n` is the number of horizontal edges per grid row, corresponding by rotation to the subscript on Zhang's Q. The occupied-port mask is a natural number with point zero at the low bit. `freeAux` counts Q states realizing a mask, using a virtual occupied predecessor to forbid the missing initial backward port. Its terminal branch forbids the missing final forward port. `row n` tabulates this multiplicity on all masks.

`addRow (n+1)` is the tensor product of the local 3,2,2,1 kernel, recursively splitting at the highest bit. On lists of length two to the indicated power the two halves have equal length, including at every recursive call. `iter` inserts the multiplicities after applying the kernel, starting at the first row. Thus `f m n` sums over all states after exactly m transitions. The numeral in `columnN` fixes n, and m runs from 1 to 9. Each theorem checks one line of the supplied free table by kernel reduction. No file I/O, search invocation, code generation or evaluation oracle occurs in the proofs. The list literals are the target data. Each equality would fail if its right hand side changed.

## Strip.lean

All definitions and theorems are in `SquareOctagon`. Variables of the same name in the two standalone files are local to their statements.

* `total M m` is the sum of the entries of the m-th matrix power. The data `Family f r x y` mean rotation, positive radii and, for each positive height m, a nonnegative Hermitian real transfer matrix on exactly $3^m$ states with those radii, free counts and traces. Use the full $Q_m$ states with any bijection to `Fin (3^m)`. Take $r_m$ to be the largest absolute eigenvalue and take $x_m,y_m$ to count cylinders with 22 and 24 columns. At index zero one may choose $r_0=1$ and set all unused counts to zero. Equations (1) and (2) prove the hypotheses. A matrix with positive diagonal has nonzero spectrum here by the trace or the spectral theorem.
* `moment` obtains even trace powers by unitary diagonalization. `finiteStrip` is (4). `rectangle` bounds the total by the sum of squared entries and Cauchy–Schwarz. `logBounds` and `stripConverges` implement the uniform free rectangle argument, using the actual cardinality $3^m$. `perVertex` uses exactly $4mn+2m+2n$. `vertexLimit` uses the product order on pairs of naturals so both dimensions diverge independently. `rootLimit` gives (3).
* `Witness` refers to the full cyclic **edge-choice** matrix $B_w$, with `M` its matrix field. Take the type of all row states with w edges. Use (2) for its total and lift the certificate vector as in §4. The last three hypotheses are precisely (5), with the rational factors cast to reals. `majorize` and `minorize` normalize the test vectors and prove the power comparisons. `limiting` takes the positive roots and passes to the limit. `certified` combines these with the trace argument and `endpoints`. Constants A, B, C, L, U match the five lines of bounds.txt, S and D the two decimal scales. `lowInt` and `highInt` use `decide +kernel`.
* The final theorem `result` proves existence of the joint per-vertex limit and both strict decimal inequalities, with only the above finite graph identities for all sizes and the two vector witnesses with their comparisons as inputs. There is no assumed asymptotic theorem or convergence rate.

## Boundary of the formal check

These are separate formal checks. Lean does not instantiate the graph hypotheses of `result`, verify millions of vector coordinates, or identify graph cardinalities with the recursive program. The combinatorial bijections, certificate compression, and general divisibility theorem are paper proofs. Python checks both large vector inequalities by exact arithmetic and directly enumerates the free counts using geometric vertices. The standalone mutation tests exercise these independent checkers.
