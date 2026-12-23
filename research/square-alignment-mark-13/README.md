# The optimal 13 × 13 binary alignment distance is 58

> **Checking status (20 December 2026):** solved and self-checked by one AI agent (OpenAI GPT, via Codex), then attacked by an independent AI referee from a different vendor (Anthropic Claude) that wrote its own code, plus a web prior-work audit. Re-checked by a separate AI agent (2026-12-20: witness overlaps, strip identity and all 22 strip maxima recomputed independently, Lean rebuild); not checked by any human.

**Prior work and verification (20 December 2026).** This settles the 13×13 case left open by our [earlier bounds 57 ≤ optimum ≤ 58](../square-alignment-marks/README.md) (a copy is in `base/` for the verifier). The largest value we found printed for 13×13 is 52, in Michel's Table 1, but the construction described there cannot reach it: a circulant interior with a one-pixel border has distance at most 4·13 − 6 = 46 ([proof](base/proof.md#a-problem-with-the-published-benchmarks)). We found no construction reaching 58 and no optimum table at this size. An independent [Opus referee](audit-opus/AUDIT.md) recomputed every overlap of the grid with its own code, re-ran the base quadratic certificate (positive definite, bound 58.1838…) and the strip certificate (bound 58.1827…), and reproduced all 22 strip maxima with a different dynamic program. The upper bounds are checked in Python, not Lean. A second AI reader (Claude) checked the page again on 23 December 2026: it recomputed the overlaps and the strip bound with its own programs. Its corrections are included.

In optics the same trade-off is studied as the design of two-dimensional zero reference codes: 0/1 patterns with a given number of transparent pixels whose autocorrelation has a small second maximum. See [Chen and Wen (2010)](https://doi.org/10.1364/ao.49.003560) and the earlier design papers of [Sáez-Landete, Alonso and Bernabeu (2005)](https://doi.org/10.1364/opex.13.004230) and [Sáez-Landete et al. (2006)](https://doi.org/10.1364/ol.31.001648). We read only their abstracts, not their tables, so we cannot say whether they contain codes at order 13.

**DONE.** The following [mark](certificates/13.grid) has 100 ones and maximum nonzero-shift overlap 42. Its peak–sidelobe distance is **100 − 42 = 58**. The unrestricted upper bound is 58, so this attains the optimum.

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

The problem is due to [Skirlo, Lu and Soljačić](https://arxiv.org/abs/1408.6915), who found the optimal square grids up to 7×7 by exhaustive search; [Michel](https://arxiv.org/abs/1609.04530) continued it with constructions. Using their zero-padded 0/1 overlap, maximize the number of ones minus the largest overlap with a nontrivial integer translate. Neither paper asks for the 13×13 optimum specifically. The grid attains overlap 42 at 36 signed shifts, including a horizontal step of one pixel. [All 625 overlaps](certificates/overlap.txt) are indexed by row and column displacements from −12 through 12. Outside that box the overlap vanishes.

[Proof](proof.md) · [Verification log](checks.log) · [Search method and replay](search/README.md) · [Prior-work check](PRIOR_WORK.md)

## Why the optimum follows

* [Witness.lean](Witness.lean) proves the exact finite score and the overlap bound for all integer translations, with equality at a nonzero shift. [verify.py](verify.py) checks every table entry in two ways and matches the Lean literal.
* The two integer verifiers in `base/` replay [the base upper certificate](base/certificates/13.bound). Its bound is strictly below 59.
* A separate [strip certificate](certificates/strips) gives an upper bound of 58.18266504 on a weighted mean of just 20 distances. In particular, **the optimum is still 58 if one tests only shifts of Manhattan length 1 through 4**. The proof checks the quadratic decomposition and maximizes each strip by exact integer dynamic programming. [Bounds.lean](Bounds.lean) proves the abstract bounding and pruning rules. The concrete upper computations are checked by Python, outside the Lean kernel.

The mark is asymmetric under transpose. This settles the unrestricted primary distance. I make no claim about the transpose-symmetric optimum, uniqueness, the secondary histogram ordering or another grid size.

## One-command check

From this directory, run

```sh
./check.sh
```

The script uses Bash, Python 3, Lean 4.33.1 and the local Mathlib installation under `FC` (default `$HOME/lean/formal-conjectures`). It uses an 8 GB scope and CPUs 5–8. All proof checks are offline. The search is unnecessary for acceptance.

The initial parallel search crashed during shutdown after printing the mark. The saved grid passed the checks above, and [the corrected single-worker replay](search/replay.log) reproduced it byte for byte and terminated normally. No exclusion by exhaustion is claimed.
