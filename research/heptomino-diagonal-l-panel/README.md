# The minimum is 135 tiles

> **Checking status (20 December 2026):** solved and self-checked by one AI agent (OpenAI GPT, via Codex), then attacked by an independent AI referee from a different vendor (Anthropic Claude) that wrote its own code, plus a web prior-work audit. Not checked by any human.
>
> **Second-machine check (20 December 2026): the minimum of 135 is CONFIRMED.** All 320 smaller boards are impossible. On 67 of them some cell cannot be covered at all; the other 253 were shown unsatisfiable by CaDiCaL with an independent encoding, and every LRAT proof passed an independent checker (which rejects deliberately broken proofs). At 945 cells, 7 of 8 boards are impossible and (33,21) is solvable. The 24 tilings are confirmed valid and distinct, but the count of exactly 24 was not re-done. The result still depends on reading "Diagonal Symmetry" as a symmetric board. Prior work was not re-audited there.

**Prior work, scope and verification (20 December 2026).** [Sicherman's L-shape tiling page](https://sicherman.net/nl/index.html), section "Diagonal Symmetry", lists 264 tiles for this heptomino and notes that such records are "formed by joining two rectangular tilings". We read "Diagonal Symmetry" as a diagonally symmetric *board* (an equal-armed L, a square minus a square corner); 264 = 47² − 19² fits that reading. Under that reading, 135 is the minimum. None of the 24 tilings is itself diagonally symmetric, so if the page means symmetric *tilings*, this result does not apply. "Unique" means unique within the diagonal-L family. An independent [Opus referee](audit-opus/AUDIT.md) checked the 135-piece tiling with its own checker, and confirmed with a SAT exact-cover encoding (CaDiCaL, not proof-logged) that all 320 smaller boards have no tiling. It also confirmed the count of 24 tilings (12 up to reflection) by exhaustive enumeration. Lean certifies the construction and the 24 distinct tilings, not the exhaustion. Unpublished.

**Settled by construction and exhaustive computation.** Take a 33 × 33 square and remove a 12 × 12 corner. The two arms have width 21. This is the only minimizing board up to isometry. It has **24** tilings as partitions of a fixed board, **12** up to diagonal reflection.

[Proof](proof.md) · [First tiling](panel.png) · [All 12 reflection classes](gallery.pdf) · [Prior-work audit](PRIOR.md) · [Lean coverage](lean/faithfulness.md)

## Exact question

Shortlist item 7 (unpublished note) asks

> Find $`w(w+2h)<1848`$ with a tiling, or prove the panel minimal.

The primary source is George Sicherman's [Tiling an L Shape with a Polyomino](https://sicherman.net/nl/index.html), section “Diagonal Symmetry”. The [last heptomino diagram](https://sicherman.net/nl/7lallq.png) says “264”. The article says

> The largest hexomino, heptomino, and octomino solutions are formed by joining two rectangular tilings. They may not be the smallest possible solutions.

Item 7 supplies a web record, with no corresponding arXiv statement. I read that record and its diagram before searching. The [1989 reference](https://doi.org/10.1016/0097-3165%2889%2990084-8) concerns rectangle order. Its publisher text was inaccessible. I found no prior settlement of this L minimum in the sources checked, with no claim of exhaustive novelty.

The free tile has a horizontal bar at $`(0,0),\ldots,(4,0)`$ and cells $`(1,1),(2,1)`$. All grid translations, rotations by multiples of 90 degrees and reflections are allowed. The **board** has diagonal symmetry. For $`0<w<W`$, retain exactly the cells with $`x<w`$ or $`y<w`$ in the W-square starting at $`(0,0)`$. Put $`h=W-w`$. The witness has $`21(21+2\cdot12)=945<1848`$ cells. Thus the 264 entry can be improved by 129 tiles.

## Trust and scope

* **Kernel-checked constructions.** Lean 4.33.1 verifies 24 distinct 135-piece tilings, including a direct theorem answering the below-264 question. It also proves the area reduction and a general diagonal split. The construction and list theorems report only `propext`. All reported dependencies are within the allowed three.
* **Computer-assisted minimum and exhaustion.** The standalone `check_lower.cpp` regenerates the finite calculation for all 320 smaller candidate boards and all eight candidates of area 945. The proof explains the reductions, pruning, bijection and exact integer operations. It counts zero everywhere except $`(W,w)=(33,21)`$, where it counts 24. The full transcript was regenerated and replayed. Exhaustion relies on this computation and ordinary compiler/hardware correctness. I did not formalize the profile enumeration in Lean.
* **Independent confirmation.** `search.cpp` uses a depth-first traversal, a different cell indexing convention, smallest-blank branching, different patch projections, and candidate generation by factoring. It separately excludes the 320 smaller cases and reconstructs all 24 witnesses on the minimizing board. The verifier uses breadth-first tables with multiplicities and Cartesian placements. They share the mathematical diagonal observation and no implementation code. The Python checker validates the explicit tiles, multiplicities and reflection pairs directly. The result is specific to this tile and diagonal L model.

## Rerun from this directory

Use Linux with a user systemd manager, taskset, Python 3, GNU C++20 on a little-endian target with unsigned 128-bit integers, and OpenSSL development headers and libcrypto. The `scope` wrapper runs `systemd-run --user --scope -q -p MemoryMax=6G`, pins to at most four available CPUs and uses the working directory for temporary files. Each search is single-threaded. Run the commands in sequence.

### Independent certificate verification

```sh
sha256sum -c SHA256SUMS
python3 check_tiles.py
python3 check_index.py
./scope g++ -std=c++20 -O3 -Wall -Wextra check_lower.cpp -lcrypto -o check_lower
./scope python3 mutate.py
./scope ./check_lower cert/frontiers.txt
```

Expected final line is `OK, 320 smaller candidates excluded, 8 equality cases checked, 24 tilings on (33,21) only`. The full replay took about five minutes here. The mutation script requires rejection of an altered cell, overlapping valid tiles, a duplicate tiling, an omitted board, altered tiling and profile counts, a changed digest and a replaced cross-check board.

The transcript is a regenerable certificate. Full arrays are never saved. The checker solves the cases itself and compares the counts and SHA-256 of all retained layers. `SHA256SUMS` covers every file under `cert/`. To inspect one case or reconstruct the transcript separately, run

```sh
./scope ./check_lower --case 33 21
./scope ./check_lower --record > regenerated.txt
cmp regenerated.txt cert/frontiers.txt
```

Here the arguments are **W w**. Each transcript row begins with W, w and the exact count. [proof.md](proof.md) specifies the other fields. `cert/tiles.txt` has one line per copy, seven x,y pairs per line. `cert/all.txt` holds 24 consecutive blocks of 135 lines, numbered from 1 for the gallery.

### Second computation and reconstruction

```sh
./scope g++ -std=c++20 -O3 -mcpu=native search.cpp -o finder
./scope ./finder > checked-boards.txt
cmp checked-boards.txt cert/cross.txt
./scope ./finder 21 12 > witness.txt
cmp witness.txt cert/tiles.txt
./scope ./finder --all > witnesses.txt
cmp witnesses.txt cert/all.txt
python3 check_tiles.py witness.txt witnesses.txt
```

The search arguments are **w h**. The build flag `-mcpu=native` is for this ARM machine and can be omitted. The no-argument run took about four minutes here. Its rows contain W, w and tile count, one per excluded board. `check_index.py` compares the parameter sets in both transcripts with a factorization enumeration. `--all` uses separate passes to retain short profiles, enumerate matching long histories, then join all matching short histories on the winning board. The diagram and gallery can optionally be regenerated with `python3 -B illustrate.py` using Pycairo and DejaVu Sans.

### Lean

```sh
export FC=~/lean/formal-conjectures
./scope lean/run --version
python3 lean/make.py --all | cmp lean/Panel.lean -
./scope lean/run -s 65536 lean/Panel.lean
./scope python3 lean/mutate.py
```

The launcher takes the toolchain from FC. The Lean file is self-contained with `Std`. The last command deletes one placement in a temporary copy and requires verification to fail. See [faithfulness.md](lean/faithfulness.md) for the mapping and proof limits.
