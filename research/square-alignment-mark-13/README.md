# The optimal 13 × 13 binary alignment distance is 58

> **Checking status (20 December 2026):** solved and self-checked by one AI agent (OpenAI GPT, via Codex), then attacked by an independent AI referee from a different vendor (Anthropic Claude) that wrote its own code, plus a web prior-work audit. Re-checked on our other machine (a separate AI session, 2026-12-20: witness overlaps, strip identity and all 22 strip maxima recomputed independently, Lean rebuild); not checked by any human.

**Prior work and verification (20 December 2026).** This settles the 13×13 case left open by our [earlier bounds 57 ≤ optimum ≤ 58](../square-alignment-marks/README.md) (a copy is in `base/` for the verifier). The best published 13×13 construction we found gives 52. We found no construction reaching 58 and no optimum table at this size. An independent [Opus referee](audit-opus/AUDIT.md) recomputed every overlap of the grid with its own code, re-ran the base quadratic certificate (positive definite, bound 58.1838…) and the strip certificate (bound 58.1827…), and reproduced all 22 strip maxima with a different dynamic program. The upper bounds are checked in Python, not Lean. Unpublished.

**DONE.** The following [mark](certificates/13.grid) has 100 ones and maximum nonzero-shift overlap 42. Its peak–sidelobe distance is **100 − 42 = 58**. The supplied unrestricted upper bound is 58, so this attains the optimum.

```text
1111101111111
1001010101001
1100111001101
1011000110011
1010101010110
1100110100101
0111001011001
1001011001101
1010100110011
1110010100110
1001110010101
1101001011001
1110111101111
```

For [Michel's zero-padded 0/1 overlap](https://arxiv.org/abs/1609.04530), maximize the number of ones minus the largest overlap with a nontrivial integer translate. The grid attains overlap 42 at 36 signed shifts, including a horizontal step of one pixel. [All 625 overlaps](certificates/overlap.txt) are indexed by row and column displacements from −12 through 12. Outside that box the overlap vanishes.

[Proof](proof.md) · [Verification log](checks.log) · [Search method and replay](search/README.md) · [Prior-work check](PRIOR_WORK.md)

## Why the optimum follows

* [Witness.lean](Witness.lean) proves the exact finite score and the overlap bound for all integer translations, with equality at a nonzero shift. [verify.py](verify.py) checks every table entry in two ways and matches the Lean literal.
* The two supplied integer verifiers replay [the base upper certificate](base/certificates/13.bound). Its bound is strictly below 59.
* A separate [strip certificate](certificates/strips) gives an upper bound of 58.18266504 on a weighted mean of just 20 distances. In particular, **the optimum is still 58 if one tests only shifts of Manhattan length 1 through 4**. The proof checks the quadratic decomposition and maximizes each strip by exact integer dynamic programming. [Bounds.lean](Bounds.lean) proves the abstract bounding and pruning rules. The concrete upper computations are checked by Python, outside the Lean kernel.

The mark is asymmetric under transpose. This settles the unrestricted primary distance. I make no claim about the transpose-symmetric optimum, uniqueness, the secondary histogram ordering or another grid size.

## One-command check

From this directory on the supplied machine, run

```sh
./check.sh
```

The script uses Bash, Python 3, Lean 4.33.1 and the local Mathlib installation under `FC` (default `$HOME/lean/formal-conjectures`). It uses the requested 8 GB scope and CPUs 5–8. All proof checks are offline. The search is unnecessary for acceptance.

The initial parallel search crashed during shutdown after printing the mark. The saved grid passed the checks above, and [the corrected single-worker replay](search/replay.log) reproduced it byte for byte and terminated normally. No exclusion by exhaustion is claimed.
