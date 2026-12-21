# Checkpoint, 20 December 2026

**DONE.** Both signed distance distributions and the stronger joint enumerator are proved computable in polynomial bit time for all \(n\ge1\). The success rule in [TARGET.md](TARGET.md) is fully met. No remaining general-case step is known to be necessary. See [README.md](README.md) for commands and scope and [proof.md](proof.md) for the theorem.

## Main advance

Represent each cycle by \(R_j=x^j+y^j-2z^j\). Weighting the contraction by the size of each distinguished occurrence makes the two root choices for a merger give \(4jk\) per unordered pair. This is exactly the cross derivative in a single three-variable operator \(T\). The diagonal conditions \(h_i^2+h_i=2,\ \sum h_i=0\) give the one-factor terms. The degree-\(n\) functional \(-[z]T^{n-1}\) gives \(2n!D(p)\) on the product for type \(p\). Apply it to a factored exponential kernel to do the marked sum without generating partitions. Equations (9)–(11) are the integer algorithm, §5 bounds intermediate lengths, and §6 checks the normalization separately by gene insertion.

## Attempts and pitfalls

* There was no previous checkpoint. The [prior-work search](PRIOR_WORK.md) found no earlier solution. OpenAlex gave a DOI record but rate-limited the list of citing works, so other citation sources were checked.
* Partition recursion alone retains too many types. The suggested near-hook Pieri route motivated the choice of kernel. It was superseded by the direct operator proof before any triangular inversion was needed. It has not been ruled out.
* A draft used \(2j\) as the root weight, erroneously putting the initial factor of 2 into each step. The \(R_2\) check and the exact split and merge terms fix this. The remainder in division by \(t_i-t_k\) is zero on the special products, but individual monomials require the specified linear extension. Also the monomial table can be asymmetric. The code sums both orders before grouping.
* No outstanding test failures or running jobs. No changes were made in the base directory.

## Verification already completed

* [Lean 4.33.1](lean/Kernel.lean) with Mathlib passed, including `count_by_table` for arbitrary weights from the weighted matching recurrence. All printed axiom sets use just the three standard axioms. See [formal scope](lean/README.md).
* [Offline replay](verify.py) passed twice. Literal signed words through 8 and matching BFS through 6 agree. Direct monomial sums match the prefix computation through 64. All 28,628 signed type counts through 30, the joint aggregation through 30, all 1,845 signed distance cells through 64 and both projections of [the 64 joint file](certificates/joint64.tsv) agree. The latter file also regenerated exactly. The reference implementation is [signed.py](signed.py).

## Next steps if revisited

The theorem is complete under the stated criterion. For an audit, rerun the commands in [README.md](README.md) and check the two independent derivations of (8) against the counting convention. For a stronger formal result one could prove the exponential coefficient extraction (9)–(11) in Lean and formalize the matching interpretation. These are presently paper proofs. Before any priority claim, repeat the OpenAlex citing-list search when available. There is no claim of publication priority.
