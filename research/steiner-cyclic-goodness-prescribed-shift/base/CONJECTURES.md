# Patterns and evidence

* **Proved.** The proposed formula holds for every admissible order at least 37. All five new rows have explicit constructions, including the three singleton substitutions. See [proof.md](proof.md) and [symbolic certificates](certify.py).
* **Proved.** At the maximum, the smallest possible positive translation preserving the block family in the good labeling is 3 in residues 9 and 15 modulo 18, and 1 otherwise. Section 1 excludes translation by one in the two exceptional residues. Translation by two generates translation by one since the order is odd. Sections 3 and 4 give matching witnesses.
* **Proved as existence statements.** The two exceptional residues need at most five omitted middle rows and at most 16 differently colored starters in the displayed construction. The colors are fixed on the indicated classes of t modulo 6 apart from orders 45 and 81. Variant position pairs with differences 1 through s−1 and s+1 exist for every positive s with the stated hook rule. Evidence for both claims is the explicit affine certificate. No minimality of the numbers of repairs is claimed.
* **Computational cross-check.** All 1,188 admissible orders from 37 to 3,597 passed the generator check. This supports implementation fidelity independently of the unbounded argument.

No conjectural premise is needed. The negative symmetry result concerns the maximizing order. It makes no assertion about cyclic automorphisms in a different labeling of the same design.
