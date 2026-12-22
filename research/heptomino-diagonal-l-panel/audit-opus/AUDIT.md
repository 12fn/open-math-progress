# Audit (Opus referee): minimum diagonal-L panel for the order-76 heptomino

**Verdict: SOUND.** I couldn't break it. The 135-tile witness checks out, an independent SAT exhaustion confirms all 320 smaller boards have no tiling, and SAT enumeration reproduces exactly 24 tilings on B(33,21) and zero on the other 7 area-945 boards.

## What the claim is

- **Tile.** T = {(0,0)..(4,0),(1,1),(2,1)}: a 5-bar with two cells over positions 1 and 2. Free placements are allowed: 8 distinct orientations, and the tile has no symmetry. This matches shortlist item 7 and the order-76 heptomino.
- **Board family.** B(W,w) is the W×W square minus the upper-right (W−w)×(W−w) corner. Its area is w(w+2h), with h = W−w. The old record of 264 tiles is 47² − 19² = 1848 = 28·(28+2·19), which is consistent.
- **Allowed boards.** 0<w<W, 7 | area, area ≤ 945. I enumerated these independently and got 320 boards below 945 plus 8 at 945. This matches `check_index.py` and the transcript.

## Independent checks (my code, in this folder)

1. **`verify_tilings.py`** builds the 8 orientations from scratch.
   - `cert/tiles.txt`: 135 pieces, each congruent to T, inside B(33,21), with no overlap and the cover equal to the board (945 cells).
   - `cert/all.txt`: 24 pairwise-distinct valid partitions. The set is closed under (x,y)→(y,x), and no partition is fixed, so there are 12 classes. PASS.
2. **`sat_l.py`** is my own exact-cover-as-SAT encoding. Variables are the placements fully inside the board. Each cell gets an at-least-one clause and an at-most-one constraint (pairwise or sequential counter). CaDiCaL 1.9.5 runs through PySAT. It shares no code or method with `check_lower.cpp` or `search.cpp`: no diagonal split, no profiles, no pruning.
   - **All 320 boards with area <945: UNSAT** (`run_1_300.txt`, `run_301_944.txt`). Some were trivially uncoverable (w=1 or 2). The hardest were (W,w) = (34,19) at 208 s, (27,26) at 164 s and (32,21) at 79 s.
   - **The 8 boards with area 945** (`run_945_enum.txt`): seven are UNSAT. On (33,21), enumeration with blocking clauses found **exactly 24** solutions, after which the formula went UNSAT (888 s). That is a complete count.
3. **Their own cheap checks.** `sha256sum -c SHA256SUMS`, `check_tiles.py` and `check_index.py` all pass. I did not replay `check_lower.cpp`, because the SAT run supersedes it as an independent exhaustion.
4. **Proof logic.** I hand-checked the five-diagonal property: the bar spans 5 consecutive values of y−x, and both extra cells sit beside interior bar cells, so they stay within that span. I also checked the unique split (tiles with max d≥3 against max d≤2), the cut on diagonals 2,1,0,−1, and the finite reduction (A ≥ 2W−1 ⇒ W ≤ 473; w² < A ⇒ w ≤ 30). All are correct.
   - The isometry claim also holds. The square-minus-corner board's only nontrivial symmetry is the diagonal reflection, and no tiling is fixed by it.

## Issues

| Location | Severity | Issue |
|---|---|---|
| RESULT.md / proof.md, uniqueness wording | Minor | "Unique minimizing board up to isometry" is only within the diagonal (square-minus-square) L family. Non-diagonal L's (rectangle minus rectangle) are out of scope. The text says "specific to this tile and diagonal L model", which is fine, but any public statement should keep the qualifier. |
| Lean scope | Minor (disclosed) | Lean certifies the construction and the 24 distinct tilings, not the exhaustion or the upper bound of 24. Exhaustion is computer-assisted (C++). It is now independently confirmed by my SAT run, but that is not proof-logged: I did not emit or check DRAT/LRAT. |
| Source definition | Minor | I couldn't re-check Sicherman's page (no network). I'm relying on the shortlist's reading that "Diagonal Symmetry" means a symmetric board, not a symmetric tiling. The 264 = 47²−19² arithmetic supports that reading. If Sicherman's family required symmetric tilings, the result would change: none of the 24 tilings is self-symmetric. |
| Novelty | Not audited | Prior-work claims weren't checked (no network). |

## Rerun

```sh
python3 -m venv .venv && .venv/bin/pip install python-sat
python3 verify_tilings.py
systemd-run --user --scope -q -p MemoryMax=6G taskset -c 0-3 .venv/bin/python sat_l.py sat 1 944 3
systemd-run --user --scope -q -p MemoryMax=6G taskset -c 0-3 .venv/bin/python sat_l.py enum 945 945 4
```

Total run time was about 20 minutes on 3–4 cores. Peak memory was well under 6 GB. I deleted the venv afterwards.
