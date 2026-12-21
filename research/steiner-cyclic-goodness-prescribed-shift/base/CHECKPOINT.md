# 21 December 2026, session 1

**DONE.** All five missing rows attain $\lfloor(5v+19)/18\rfloor$ for every allowed parameter. There is no remaining gap to the success rule. Read [README.md](README.md) for the theorem, files and check commands.

## Verification

The [prior-work check](PRIOR_WORK.md) found no matching general result, with fresh OpenAlex requests limited by HTTP 429. The [paper proof](proof.md) and [affine certificate](certify.py) cover every parameter. The transcription and finite generator checks passed, including full development through order 357. Lean 4.33.1 checked [Exact.lean](lean/Exact.lean) with warnings treated as errors. Both `Cyclic.exact_witness` and `Cyclic.exact_formula` have only the standard three axioms in the [report](lean/verified.txt). Regeneration reproduces that file byte for byte. The translation-by-one obstruction is a separate paper proof.

## Search history

The ordinary unmodified endpoint intervals leave an odd distance sum in the two cases described in Section 3, precluding a middle consisting entirely of $x+y=z$ triples. For 1 modulo 18 a variant changes the endpoint differences by replacing $t-1$ with $t$. For even $t$ at 13, reducing the endpoint size to $t-1$ allows two rows with two long distances. The generic rows there duplicate distance 19 at $t=2$, handled directly.

At residues 9 and 15 the weight after removing the forced orbit proves full translation impossible. First searching distance multiplicities and then assigning orientations and colors found solutions, but the tables were long and some distance covers could not be colored. Searching directly on the keys of a bounded number of omitted rows made the repairs short. At 9 modulo 18 the generic lists have coincident indices at $t=2,4$. Two separate color tables handle those orders. Unsuccessful capped searches have no exclusion weight. See [search notes](discovery/README.md).

## Next steps

No extension or further search is required for this target. For independent review, run the checks in README.md, inspect the definition of Good and the statements of exact_witness and exact_formula, then compare the color rule in Section 2 with CP.row. A priority review would need a broader literature search than the time-limited one requested here.
