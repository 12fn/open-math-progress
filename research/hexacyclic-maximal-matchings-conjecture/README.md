# Maximal matchings of hexacyclic systems: the helical minimum fails at five hexagons and holds from six on

> **Checking status (21 December 2026):** found and self-checked by one AI agent (OpenAI GPT, via Codex), then attacked by an independent, deliberately hostile AI referee from a different vendor (Anthropic Claude) with its own graphs and three enumerators, plus a web prior-work audit. **Re-checked on our other machine** (21 December 2026) by a separate AI run: its own graphs confirm 813 against 826 with the same size histograms; its own transfer matrices match direct counts on 387 words; exhaustive search over all words of lengths 5–12 confirms the extremes, second values and ties; and it read the proof in full, including §7, although it computed no stability interval. Not checked by any human.

**What this shows (21 December 2026).** Conjecture 3.1 of [Chen, Huang and Lei (MATCH 97 (2027) 621–638, p. 637)](https://match.pmf.kg.ac.rs/electronic_versions/Match97/n2/match97n2_621-638.pdf#page=17) reads: "Among all hexacyclic systems with h ≥ 5 hexagons, the linear hexacyclic system F_{αα…α} attains the maximum number of maximal matchings and the helical hexacyclic system F_{ββ…β} attains the minimum number of maximal matchings, respectively." **The minimum part fails at h = 5.** F_{βββγγ} has **813** maximal matchings against **826** for F_{β⁵}, and the paper's own trace formula (Theorem 2.2) gives the same numbers. At h = 5, β⁵ ranks only fifth of the 22 classes (up to rotation, reversal and exchanging β and γ; 26 classes without reversal), and βββγγ is the unique minimum.

**What holds.** Our corrected theorem: for every length h ≥ 5, α^h is the unique maximum, and for every h ≥ 6, β^h is the unique minimum, so the conjecture holds from six hexagons on. The referee confirmed the finite lemmas and the extremes by exhaustive search up to h = 12, and checked the logic for h ≥ 11 by hand. At h = 5, Lean proves the two graph counts (813 and 826) and the failure of the minimum clause. The maximum and the uniqueness of the minimiser at h = 5 rest on the exhaustive count and the written transfer argument.

**Which systems are meant.** The class here is all cyclic words. The source describes hexacyclic systems as embedded in a planar hexagonal lattice or on a cylindrical lattice (p. 624). Neither the counterexample nor β⁵ embeds in a planar or cylindrical hexagonal lattice, because both contain odd cycles. The source's conjecture names β^h for every h ≥ 5, so it needs this wider class. We claim nothing about lattice-embedded systems alone, planar or cylindrical.

**Prior work.** The audit found no earlier counterexample or proof. An independent [Opus referee](audit-opus/AUDIT.md) built the rings from the paper's definitions (20 vertices and 25 edges at h = 5), counted them with three enumerators, transcribed the paper's 9×9 matrices by hand to reproduce all five published example polynomials, and checked that Lean rejects wrong counts. A second AI reader (Claude) checked the page again on 23 December 2026: it recounted both graphs, recomputed the finite tables and read the whole proof, including Section 7. Its corrections are included.

Hanlin Chen, Guihua Huang and Sijia Lei, [*The Maximal Matching Polynomial
of Hexacyclic Systems*](https://match.pmf.kg.ac.rs/electronic_versions/Match97/n2/match97n2_621-638.pdf#page=17),
MATCH Commun. Math. Comput. Chem. **97** (2027), 621–638, DOI
[10.46793/match.97-2.14426](https://doi.org/10.46793/match.97-2.14426),
p. 637, Conjecture 3.1 ([CC BY 4.0](https://creativecommons.org/licenses/by/4.0/), math typeset here).

> Among all hexacyclic systems with $h\ge 5$ hexagons, the linear hexacyclic system $F_{\alpha\alpha\ldots\alpha}$ attains the maximum number of maximal matchings and the helical hexacyclic system $F_{\beta\beta\ldots\beta}$ attains the minimum number of maximal matchings, respectively.

**Verdict.** The minimum fails at $h=5$. The word
$\beta\beta\beta\gamma\gamma$ gives **813** inclusion-maximal
matchings, compared with **826** for $\beta^5$. The difference comes
from **30 fewer** matchings of size eight, offset by 17 more over the
other sizes. [Section 2 of the proof](proof.md#2-construction-and-direct-counterexample)
and [the Lean theorem](lean/Five.lean) suffice to refute the conjecture.

**Corrected theorem.** The maximum clause holds at every stated length.
The helical minimum holds for every $h\ge6$. The following list of
equality cases is exhaustive up to rotation and exchanging
$\beta,\gamma$ throughout.

| Length | Maximizer | Minimizer |
|---|---|---|
| 5 | $\alpha^5$ | $\beta^3\gamma^2$ |
| $h\ge6$ | $\alpha^h$ | $\beta^h$ |

The [full proof](proof.md) derives its own eight-state count. Seven
local comparisons handle every length from eleven up. Shorter lengths
use exhaustive exact integer calculations. Sections 6–7 also identify
both second distinct values, bound the number of departures from the
extremizing patterns at fixed rank, and prove stability in some uniform
neighborhood of weight one.

## Scope and trust

* **Graph counterexample, high confidence.** Lean proves the two exact
  cardinalities and negation of the universal minimum for the explicit
  cyclic word construction. A separate checker tests the cycles,
  distances, all edge sets in both certificates and completeness by
  fresh enumeration. The graph constructor follows pp. 624–625,
  including the arbitrary-length helix. The identification with that
  terminology and the cylindrical drawing are explained on paper.
  The class is all cyclic words. Neither the counterexample nor
  $\beta^5$ embeds in a planar or cylindrical hexagonal lattice, because
  both contain odd cycles (see above).
* **All-length results, computer-assisted paper proof.** The finite
  lemmas have independent integer checkers. An additional Lean file
  verifies the packed arithmetic for their margins, values and
  multiplicities. The decoding argument, graph-to-trace bijection and
  all-length deductions are written proofs. No end-to-end Lean theorem
  about the infinite corrected inequalities is claimed.
  [Faithfulness and verification scope](lean/faithfulness.md) describes
  the boundary precisely. The printed axiom dependencies are contained
  in `propext`, `Classical.choice`, `Quot.sound`.
* **Prior work.** The primary source is the published
  open-access MATCH article linked above. The related [arXiv polygon-ring
  paper](https://arxiv.org/abs/2506.08687) gives a counting method.
  I found no earlier resolution of the cyclic question. Chain results
  have different terminal conditions. [PRIOR-WORK.md](PRIOR-WORK.md)
  gives the recheck, sources and index limitations. Priority is uncertain.
* The [additional conjectures](CONJECTURES.md) concern further ranks.
  They are independent of the verdict. See [ESCALATION.md](ESCALATION.md)
  for the weighted extension and [NOTES.md](NOTES.md) for the work log.

## Reproduction

From this directory, all verification is offline. Python 3.12 with
the standard library and the specified installed Lean 4.33.1 and Mathlib
are sufficient. The optional generator also needs a C++17 compiler.

```bash
FC=~/lean/formal-conjectures ./verify.sh
./search/regenerate.sh
```

The first command runs the checks below, with the two Lean files in
sequence. The second re-creates all eight certificates in a disposable
subdirectory, compares them byte for byte, and leaves the originals
unchanged. Verification imports no generator code.

| Individual command | What it checks |
|---|---|
| `python3 check/graph.py` | Both labeled graphs and histograms. Bit $i$ in a matching mask selects edge $i$, starting at zero in the sorted edge list. |
| `python3 check/bounds.py` | Direct tile enumeration, the local inequalities, every short word, all ties and the second-value comparisons. |
| `python3 check/ranks.py` | Extra evidence through 13 for full words and 40 for the two-run family. |
| `python3 check/mutate.py` | Accept originals and reject ten damaged copies, checking the reason for each failure. |
| `FC=~/lean/formal-conjectures ./lean/run.sh Five.lean` | Graph-level proof and axiom report. |
| `FC=~/lean/formal-conjectures ./lean/run.sh Tables.lean` | All comparison and short-ranking arithmetic used in the proofs, with axiom reports. |
| `FC=~/lean/formal-conjectures python3 lean/mutate.py` | Reject an incorrect graph count and an incorrect comparison margin in temporary Lean input. |

The graph, matrix, short, local, runner-up and exploratory data files
are in [certificates/](certificates/). The archived article has SHA-256
`8e9395855abc30434b8bb3e1776b1e7012382e43532d6b2c1881a26295db05f4`.
