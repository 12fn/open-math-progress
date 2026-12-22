# Checkpoint · 21 December 2026 · DONE

## State

There was no inherited checkpoint. [TARGET.md](TARGET.md)'s success rule is met in full. The [result and stopping instructions](README.md) and [paper proof](proof.md) cover all even $w\ge4$ and every $0\le\lambda\le4$, with $C=1$, $c=\log(64/43)/2$ for the actual bracket width. At $\lambda\le1$ the simpler width estimate is $6^{1-w}$. The parameterized theorem also reaches $1822500/389017$ with different constants. The required general result is complete. No further case computation is needed.

The general-target prior-work check came first. See PRIOR.md (unpublished note). No direct statement with the requested guarantees was found. OpenAlex reverse queries were rate-limited, and only the preview of the close ordinary-square preprint was available. Novelty remains uncertain.

## Argument and obstacles

The weighted symmetric transfer gives the sign of each endpoint error and the exact factor four. For the rate, the suggested ball comparison and integration would require end and activity bookkeeping. I used instead the average over a multiple cover of a one-port deletion per level. This keeps the height fixed and the number of comparisons per level independent of the width. Order internal neighbors first, so earlier siblings cannot move the comparison to a different column. The ordered recursions then agree until $w-1$ horizontal crossings. The squared potential error costs at most $\beta$ per nonroot step. At activity four using only two children per call would give $2\beta=1$, losing strict decay. Inside one square the second branch cannot make three internal steps, which cuts the coefficients to $S=2\beta^3$ for parallel exits and $T=2\beta^2+\beta^4$ for perpendicular exits. Summing through the vertical arrivals gives $Q=S+T^2/(1-S)$. The two free ends need no limiting comparison of local marginals.

## Verification

* [Decay.lean](Decay.lean) checks the analytic estimate, modular matching of the actual ordered port recursions, square path count, cover comparison, even moments, limiting bracket and constants. The [formal scope](formal.md) identifies the remaining paper inputs, including the partition function identities and the two input limits. There is no end-to-end formal construction of the model.
* The final offline verification passed on Lean 4.33.1 with warnings treated as errors. The printed dependencies were only propext, Classical.choice and Quot.sound. See [verify.sh](verify.sh) and the command in [README.md](README.md). [check.py](check.py) checks rational widths, direct finite graph counts, traces and deletion ratios. The optional uncached height-two double-cover experiment repeated many subtrees and was stopped after replacing it with an exact component cache. The cached test passed against the independent graph sum. All height-one tests use both versions.
* [stopping.py](stopping.py) selects widths by exact arithmetic without evaluating transfer eigenvalues. No files in the base directory were changed.

## Next steps

No unfinished obligation under the target. For an optional extension, improve the directional estimates by tracking the sign of horizontal crossings or use more of the self-avoiding walk history. The current condition $`S+T<1`$ does not reach the full reported mixing range. See [CONJECTURES.md](CONJECTURES.md). If priority matters, revisit the incomplete citation search and the full Mergen manuscript when available. [ESCALATION.md](ESCALATION.md) records the verdict.
