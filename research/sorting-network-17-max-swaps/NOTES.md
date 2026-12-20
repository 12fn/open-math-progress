# Work log (UTC)

## 2026-12-20 02:29

Started at about 02:28 UTC (Dec 19 in Denver). The copied scout directory contains three Markdown files, no probes or data. Item 7 cites a web table and a Figshare paper, with no corresponding arXiv ID. Retrieved Dobbelaere's table, read Bendkule §4.1 and Table 4 (p. 6) directly and extracted the exact named JSON from the DOI bundle. Its digest matches the lead. The paper concerns the mean. The only bound I am relying on so far is the trivial length bound.

Plan: assign every swap to its smaller key. Given the input positions of all smaller keys, the trajectory of the next key is deterministic by thresholding. This suggests a longest path over subsets instead of reverse enumeration. No search result yet.

## 02:30 UTC

The search in search.py produced 53 via a one-key simulation on each subset edge. A separately written checker (check.py) agrees via the difference of two Boolean swap traces. The certificate passed all edge inequalities and the lower witness replay. All binary outputs sorted as an extra check. mutate.py rejected a wrong-score permutation, a corrupted endpoint and an internal label. Current result is exact 53 by certificate and the threshold argument. Now pursuing a full Lean proof by evaluating 131072 lanes in parallel in the kernel.

## 02:39 UTC

Lean 4.33.1 with the local Mathlib now checks Sort17.maximum. Natural-number bit planes made the full check inexpensive. An early attempt to use min/max on Fin failed with the minimal import, so compareKeys is the literal conditional exchange. The induction uses newly appearing binary flags and the checker verifies the input-column transition identity in each dimension. The kernel reports only the permitted three axioms. Adding explicit Lean mutation cases and repeating prior-work searches next.

## 02:43 UTC

Clean runs passed the Python and Lean mutation tests. Also downloaded the primary sources again and checked their hashes, the two relevant table rows, the 71 gate pairs in Lean, the permutation and every bit of the Lean label data. A prior-work pass found a related aiXiv v2 (distinct from arXiv), also giving a mean. No prior exact answer found. Direct OEIS and MathOverflow queries returned 403, so I used indexed searches. DataCite timed out and some citation queries were throttled. See PRIOR_WORK.md for coverage. Writing up the exact result.

## 02:46 UTC

DONE. A clean replay under the specified scope regenerated the same witness, all potential bytes and the Lean constants. All SHA-256 checks, positive checks, corruption checks and the Lean proof passed. The complete offline replay took 17.70 seconds here with 1,426,012 KiB reported maximum RSS. Running the independent checker again after dropping build artifacts also passed. The final answer is 53 for the fixed list. The work does not determine the best possible architecture. Kept the pinned network, table excerpt, search log, certificates, source and reproduction scripts. Removed transient full-page downloads and build products.
