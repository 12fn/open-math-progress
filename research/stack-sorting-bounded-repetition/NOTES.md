# Work log

Times are UTC on 2026-12-19, from the workspace clock.

## 12:22

Read Khan v1 first, including Definition 2.1, §7 and p. 19, then checked
the local scout notes, probe and log. The quotation in SHORTLIST §6
matches item 5. The two proposed subsequence patterns look exact.
A top-first stack is nondecreasing with at most m copies of each value.
A larger trigger removes every smaller stack value, and an equal trigger
at capacity requires m earlier copies. In an output inversion the smaller
value can neither be under the larger one nor be the trigger. This gives
a direct proof in both directions without using block-decomposition timing.
No counterexample or failed mathematical route so far. Plan to verify this
in Lean against the actual machine, independently check finite examples,
and repeat the prior-work search.

## 12:30

The general result now checks in Lean 4.33.1 with two Mathlib imports.
The stronger lemma is that the pre-drain output contains a value a
exactly when the prefix contains a rise from a or more than m copies
of a. Extending a prefix inserts the new letter into the old drained
word, so this lemma identifies exactly the new inversions. The proof
uses the literal top-run test. A trial use of generic strict-order lemmas
on naturals failed with minimal imports, resolved with Nat.lt_of_le_of_ne.
Used reversal for right-end induction and sublist splitting. Both
public theorems so far report precisely the three permitted dependencies.
Initial web search turned up the original paper and mirrors. Broader
searches and independent finite checks still to do.

## 12:35

Added tortoise and hare corollaries in Lean. The independent finite
replay accepted 414810 cases through length seven (including capacity
n+1), using rank insertion, literal stack and index combinations against
a product-enumeration, maximum-block generator. The script rejects a
changed decision, an altered permutation of output, a missing row, and a
changed count. Lean rejected an off-by-one mutation of the theorem.

Important prior work found after the Lean proof. The arXiv history still
shows v1. Scholar and Semantic Scholar were unavailable, but OpenAlex's
citing-work query for W7212042800 found two papers by Zixuan He. The
Zenodo records have been deleted. DataCite still gives the abstract, and
the World Research State archive supplies the full paper (WRS-P000403-v1,
2026-11-30). Read its §§1–3. Theorem 2, p. 4 proves exactly the requested
basis, via inverted output pairs. The proof works. The other paper
WRS-P000088-v1 discusses endpoints. No novelty claim. Continued checks
of OEIS, MathOverflow and AI-math sites have not yet found another
solution. Search limitations and direct URLs to be logged separately.

## 12:41

Completed the paper proof and its translation back to all three conditions
of Corollary 7.7. Added a proof of the optional generator's output formula.
Lean also proves the last-maximum split and the exact minimal failures.
All six theorems pass the dependency check. The maximum-block regrouping
is explained on paper. No outstanding mathematical gap for item 5.

Ran the combined verification, regenerated the certificates in a temporary
directory here, accepted them again and compared both tables (decompressed
for the gzip file) successfully. Rechecked the source quotation, internal
links, arXiv history, citing works and He PDF against the archive record.
PRIOR_WORK.md records the sources, OEIS and site searches and access limits.
The earlier proof prevents a novelty claim. Deliverables are in README.md,
proof.md, lean/, checks/ and certificates/.
