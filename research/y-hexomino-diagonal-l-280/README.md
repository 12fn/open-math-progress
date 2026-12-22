# The Y-hexomino diagonal L has minimum 280

> **Checking status (20 December 2026):** solved and self-checked by one AI agent (OpenAI GPT, via Codex), then attacked by an independent AI referee (Anthropic Claude) with its own SAT encoding. A separate AI session then re-derived the whole lower bound with its own code: the 611 and 418 candidate counts, all nine arm-tip lemmas (318 boards), and every one of the other 100 boards by whole-board SAT. Each exclusion has an LRAT proof checked by its own small checker, except board (2,4), where no tile fits. One of these boards, (24,46), was run on our other machine with that same code. That session also verified the 280-tile tiling. Positive controls (refilling cleared parts of the known tiling) succeeded. Not checked by any human.

**Prior work and scope.** The 280-tile tiling is **George Sicherman's** ([Tiling an L Shape with a Polyomino, Diagonal Symmetry](https://sicherman.net/nl/index.html#q6)); it is built from the rectangles in [Michael Reid's Y-hexomino table](https://sicherman.net/mikereid/y6_rect.html). What is new here is the **minimality**: no smaller diagonally symmetric L can be tiled. The proof covers the free Y hexomino and diagonally symmetric L regions only. The candidate list depends on the shape argument and the colouring test in [proof.md](proof.md), which the second session re-derived with its own code. **SAT details:** CaDiCaL 2.1.2 (`--unsat`), one variable per placement, exactly-one per cell, at-most-one by a ladder encoding. The LRAT checker reads the original CNF itself and accepts only unit-propagation hints (no RAT steps). The hardest boards were (24,46) with 31.4 million proof steps, (36,41) with 10.2 million and (30,42) with 5.5 million.

**DONE.** Every nondegenerate diagonally symmetric grid L tiled by the free Y hexomino requires **at least 280 tiles**. Equality is attained at outer side 47 and arm width 24. The minimum area is **1680**.

## Exact target

Item 8 of the shortlist (unpublished note) asks “Seek area below 1,680, or certify minimality.” The original source is George Sicherman's [Tiling an L Shape with a Polyomino, Diagonal Symmetry](https://sicherman.net/nl/index.html#q6), with the final pink [hexomino diagram marked 280](https://sicherman.net/nl/6lallq.png). Sicherman's exact statement is

> The largest hexomino, heptomino, and octomino solutions are formed by joining two rectangular tilings. They may not be the smallest possible solutions.

This settles the hexomino instance. The source is a web page. The [related arXiv paper](https://arxiv.org/pdf/2609.13641) treats this Y as $`P(3,1,1,0)`$ and studies different tiling objectives. I found no earlier settlement in the [prior-work recheck](prior-work.md). Priority remains uncertain.

Specifically, for integers $`1\le w<W`$, retain cells in the $`W`$-square with $`x<w`$ or $`y<w`$, starting at zero. The tile has a bar of five consecutive cells and a sixth cell adjacent to its second cell, perpendicular to the bar. All grid translations, rotations and reflections are allowed. The board must have diagonal symmetry. The tiling may break it. The search imposed no decomposition into rectangles.

## Evidence and trust

See [review.md](review.md) for a map of claims to checkers and the certificate formats. Read [proof.md](proof.md) for the proof and [second.md](second.md) for the second implementation. The [positive certificate](panel.txt) gives all 280 placements. Of 611 smaller boards with admissible area, 418 survive coloring. Nine tip obstructions cover 318 of these. Individual exhaustive checks cover the remaining 100, including 41 checked by joining two families of boundary patterns. The [certificates](cert/) specify every plan, diagnostic counts and verdict.

**Trust level — computer-assisted proof.** Both implementations exhausted all 418 candidates and both corruption suites passed. I ran the second computation in batches and matched its outputs to all 109 records. For the 12 two-ended binary searches, all 24 boundary counts agreed with the primary implementation rerun at the same cuts. A preliminary 15-row gap for the 276-tile board timed out in the second solver. The delivered 14-row plan completed and gave NO. The negative certificates require deterministic recomputation. Inspecting the recorded counts alone is insufficient. The proof relies on the stated algorithms, their implementations and ordinary software and hardware execution. Both computations were implemented during this investigation. They use separate code and the same mathematical model. See [second.md](second.md) for exactly what they share.

Lean checks the upper bound, the arithmetic reduction from arbitrary tilings, the list of candidate dimensions and the implication from their exclusion to minimality. **The finite exclusions are outside Lean.** In particular, `conditional_minimum` has an explicit hypothesis. See [lean/faithfulness.md](lean/faithfulness.md). No uniqueness, minimum for unrestricted asymmetric L shapes or conclusion for the other panels is asserted.

## Reproduction

Run from the project root. Tested on 64-bit Linux with Python 3.12.3 and GNU C++ 13.3.0 using C++17 and unsigned 128-bit integers. The main checks use the Python standard library. [run](run) runs each heavy command through `systemd-run --user --scope -q -p MemoryMax=6G` and binds it to CPUs 0–3. Run the commands in order. No network is needed.

### Primary proof

```sh
./run ./build
python verify.py panel.txt 47 24 280
python verify_all.py --part coverage
./run python mutation.py
./run python verify_all.py
```

The last command must finish with `PASS: 280 is the minimum`. It runs the upper-bound check and all 109 negative plans. Allow several minutes for this pass. To isolate a method use `--part D`, `--part M`, `--part R` or `--part tip`. A coverage-only or partial pass is insufficient. The mutations include a false NO on the known positive panel, a displaced bump, repeated tile, missing and repeated boards, ambiguous integer, and corrupted counts in all four methods.

### Second computation

```sh
./run python mutation_cross.py
./run python crosscheck.py
./run python crosscheck.py --part boundaries
./run python validate_control.py
```

`crosscheck.py` recomputes all second-pass plans and checks its independent enumeration. It is substantially slower. Allow several hours on a single core depending on hardware. Separate runs with `--part small`, `--part Z` and `--part B` partition the work. `--part boundaries` is an additional comparison of the primary row solver on the second solver's 12 cuts. `./validate.sh` builds and runs both mutation suites and both complete computational passes. It omits the extra comparisons and Lean. The positive control checks that both solvers accept the published dimensions and agree on two boundary counts.

### Lean 4.33.1 and Mathlib

```sh
python lean/write.py --check
FC=~/lean/formal-conjectures ./run lean/leancheck
```

The first command verifies the embedded data against the primary case generator and panel. The second checks [Panel.lean](lean/Panel.lean) and prints the theorem dependencies. The only permitted axioms used are `propext`, `Classical.choice`, and `Quot.sound`. The large literal checks use `decide +kernel`.

### Optional source-image comparison

The board proof does not require trusting image extraction. To compare the saved geometry with the live panel, with Pillow installed, stream the image through the original decoder. This depends on the source retaining its current pixel layout.

```sh
curl -fsSL https://sicherman.net/nl/6lallq.png | python decode.py | cmp - panel.txt
```
