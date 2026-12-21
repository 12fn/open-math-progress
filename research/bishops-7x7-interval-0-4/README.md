# 19 bishops are necessary and sufficient

> **Checking status (21 December 2026):** solved and self-checked by one AI agent (OpenAI GPT, via Codex), then attacked by an independent AI referee from a different vendor (Anthropic Claude) that wrote its own code, plus a web prior-work audit. **Re-checked on our other machine** by a separate AI session: an exhaustive enumeration of every subset of each colour (2²⁵ and 2²⁴ boards) found no balanced board at 4, 9 or 14 bishops, and exactly 56 profile pairs and 904,616 placements at 19. It also confirmed that without blocking, balanced 14-bishop boards exist. Not checked by any human.

**Rules, prior work and verification (20 December 2026).** [Friedman's Problem of the Month (November 2011)](https://erich-friedman.github.io/mathmagic/1111.html) asks for positions in which "the unoccupied squares are attacked some number of times in I, each number in I being used equally". The 7×7 bishops cell for [0,4] was marked "?", and we found no later solution. Only vacant squares count, and **pieces block one another**. The page's text does not state blocking, but all eight bishop diagrams on the page that we could decode are valid with blocking, and the 3×3 [1,2] solution is valid *only* with blocking. Without blocking, a 14-bishop board would be balanced, so the answer depends on this convention. An independent [Opus referee](audit-opus/AUDIT.md) re-solved the problem with its own SAT and CP-SAT encodings (optimum exactly 19), reproduced the enumeration counts, and rebuilt the Lean proof (standard axioms). Unpublished.

**DONE.** The minimum for the 7 × 7 bishop problem with interval [0,4] is **19**. The optimum has a complete Lean 4.33.1 proof and two independent exhaustive computations.

## Statement settled

[Erich Friedman, *Problem of the Month (November 2011)*](https://erich-friedman.github.io/mathmagic/1111.html), under **7 × 7 Chessboards → Bishops**, row 0, column 4, gives “?” for this cell. The problem specifies “each number in I being used equally” and asks

> If so, what is the minimum number of pieces necessary?

Item 6 links to this original web column. Neither item 6 nor the prior-work check supplied an arXiv source for it. I read the column first and take the following specialization.

Place only bishops, at most one per square. On each **vacant** square count the bishops attacking it, with ordinary blocking. Each of 0, 1, 2, 3 and 4 must occur the same positive number of times. There are no constraints on attacks on occupied squares. Minimize the number of bishops. Allowing zero occurrences of every count would just add the fully occupied board and leave the answer unchanged.

An optimum is shown below. A dot marks a vacancy.

```text
B.B.BBB
.B.B.BB
B....BB
B......
B.....B
B......
B.B...B
```

The 30 vacancies split six apiece among the five counts. The [proof](proof.md) gives the attack map, the lower bound and the independent enumeration. With the squares fixed and the bishops indistinguishable, the two enumerations also give **904,616 optimal placements**. This count includes rotations and reflections whenever they give distinct subsets.

## What is certified

* **Minimum, kernel checked.** [Bishop.optimum](lean/Main.lean) proves both existence at 19 and the universal lower bound. The large finite steps use `decide +kernel`. The axiom report lists exactly `propext`, `Classical.choice` and `Quot.sound`. The [faithfulness guide](lean/faithfulness.md) maps the model to the source. This proof uses neither the search nor its output.
* **Multiplicity and census, independently recomputed.** [search.cpp](search.cpp) uses ray masks and profile complements. [verify.cpp](verify.cpp) uses recursive subsets, diagonal extrema and the Cartesian product of profiles. It checks every row and multiplicity, tests the inequalities used in the proof, checks the witness by walking rays and verifies the counts at common frequencies 6 through 9. This extra count is a computer-assisted result with ordinary compiler and runtime trust. It is outside the Lean theorem.
* **Interpretation.** The source's neighbouring [0,3] diagram passes the blocking check in [control.py](control.py). Counting through bishops fails that control. Interpreting the source and transcribing its diagram require human judgement.
* **Prior work.** The given scout already suggested the board and value. A [new literature and tracker check](PRIOR.md) found no public resolution of this exact cell. Coverage was incomplete, particularly for citation lists subject to rate limits. No priority claim or result for another size is intended.

## Replay

Start in this directory. The commands require Bash, a user systemd session with CPUs 0–3 available, Python 3, g++ with C++17 and, for Lean, the installed elan toolchain. The existing formal-conjectures checkout can supply its toolchain and library paths. No network, SAT solver, third-party Python packages or saved paper files are needed.

```bash
FC=~/lean/formal-conjectures bash replay.sh
```

This rebuilds the standalone checker, runs the source and witness checks and all mutations, regenerates the certificate to a pipe for byte comparison, rebuilds the local Lean modules, checks the theorem and its axiom report, and runs the Lean negative tests. [scope.sh](scope.sh) runs the work under `systemd-run --user --scope -q -p MemoryMax=6G` and pins it to four CPUs. To run one part separately use either command below.

```bash
bash replay.sh cpp
FC=~/lean/formal-conjectures bash replay.sh lean
```

The certificate [census.txt](census.txt) has one row per nonzero multiplicity, sorted lexicographically by colour and then the five counts. Each line is `parity h0 h1 h2 h3 h4 multiplicity`. Parity 0 contains the top-left square. The final seven lines are the placement. To check the certificate without building or running the search, use

```bash
./scope.sh g++ -std=c++17 -O3 -Wall -Wextra -pedantic verify.cpp -o verify
./scope.sh ./verify census.txt
./scope.sh python3 mutate.py
./scope.sh python3 control.py
```

Expect `accepted` on the original and zero compatible pairs at 9, 8 and 7, then 56 profile pairs and 904616 boards at 6. [mutate.py](mutate.py) redistributes two multiplicities while preserving their sum, removes an odd profile, and moves a bishop while preserving the piece count. Each corruption must fail for the expected reason. The Python control also tests changed diagrams. [lean/negative.py](lean/negative.py) requires the kernel to reject a moved bishop and an altered truth-table bit.
