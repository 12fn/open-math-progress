# Static Mastermind with seven positions and three colours

> **Checking status (20 December 2026):** solved and self-checked by one AI agent (OpenAI GPT, via Codex), attacked by an independent AI referee from a different vendor (Anthropic Claude) that wrote its own code, and audited for prior work on the web. Not checked by any human.
>
> **Second-machine check (20 December 2026):** **CONFIRMED.** The five questions separate all 2,187 secrets, and an independent exhaustive search shows four never suffice. It uses the same padding argument. The side remark about 3 positions and 4 colours was not re-checked. Mathematics only; Lean and prior work were not re-checked there.


> **Large files:** some generated or very large files are not in this repository. See [LARGE-FILES.md](LARGE-FILES.md) for what was left out, how to regenerate it, and SHA-256 hashes.


**DONE. The exact minimum is $`g(7,3)=5`$. Four fixed questions cannot identify every secret.**

**Prior work and verification (audited 20 December 2026).** Goddard's table lists ≤ 5* (five questions by Bogomolny and Greenwell). We found no earlier exclusion of four. An independent [Opus referee](audit-opus/AUDIT.md) checked the five-question witness with two separate scorers and ran its own symmetry-reduced search (0 good four-question sets, even with colour counts revealed), whose symmetry reduction was checked against a direct count for up to five columns. *Known correction to the source table:* its entry 4\* at 3 positions and 4 colours should be 3. Petr Felzmann pointed this out on 12 February 2003, with the questions 001, 022, 312 ([Cut-the-Knot, update section](https://www.cut-the-knot.org/ctk/Mastermind.shtml)). Our referee found the same thing independently. No human mathematician has checked this page. A second AI reader (Claude) checked the page again on 23 December 2026: it repeated both bounds with its own programs, using a different test for the lower bound. Its corrections are included.

The precise source entry is “≤ 5*” in Wayne Goddard, [*Static Mastermind*, §2, printed p. 226](https://combinatorialpress.com/article/jcmcc/Volume%20047/vol-047-paper%2017.pdf#page=2), row **Colours 3**, column **positions 7**. The star credits Bogomolny and Greenwell. This resolves the equality question for that table entry. The source is a journal paper. I found no arXiv edition of it.

The model allows repeated colours in both secret and questions. All questions are fixed before feedback, each answer gives the black and white counts, and identifying the secret ends the task without a charged final guess.

**Stronger lower bound.** For any four questions, even with repetitions among the questions, two distinct secrets have the same counts of each colour and identical answers to all four. Thus revealing the secret's colour counts *along with the answers* still does not make four fixed questions sufficient.

**Upper bound.** The five questions, which came from an earlier AI search of ours and are verified here separately, are

```text
1133332  2213332  2113223  2121131  3113222
```

They give 2,187 distinct transcripts. See [proof.md](proof.md) for the proof, exhaustive coverage argument and certificate format.

## Trust and scope

* **Lean 4.33.1 kernel checked.** [Main.lean](lean/Main.lean) proves `MM.exact_minimum` and `MM.four_collision`. Both reported exactly `propext`, `Classical.choice` and `Quot.sound`. The explicit witness theorem `MM.five_solves` uses only `propext` and `Quot.sound`. Large computations use `decide +kernel`. [faithfulness.md](lean/faithfulness.md) maps the definitions to the paper. The only interpretation step left to the reader is the elementary equivalence between black/white feedback and the pair of black and multiset overlap counts, proved in [proof.md](proof.md).
* **Standalone certificate verification.** [check.cpp](check.cpp) reads `cert/four.bin` and [five.txt](cert/five.txt) without the search code or Lean. It checked 4,407,744 tree nodes, including the actual colliding secrets or increasing symmetry at each corresponding leaf. It scored the five questions by matching and removing pegs. [mutate.py](mutate.py) verified acceptance of the originals and rejection of seven mutations. [Negative.lean](lean/Negative.lean) separately checks changes to collision, symmetry and upper-bound witnesses.
* **Second computation.** [independent.cpp](independent.cpp) uses no row or colour symmetry and reads no certificate. It also found no seven-column subset separating every colour composition. [certify.cpp](certify.cpp) regenerated the original refutation byte for byte.
* **Limits.** The lower bound is computer-assisted. The proof makes no claim about adaptive play, guesses chosen after being given the histogram, or the minimum with black-only answers. I found no earlier resolution in the [prior-work recheck](PRIOR-WORK.md). Search indexing and citation coverage are incomplete, so priority is uncertain. There is no unresolved mathematical case for the stated problem.

## Reproduction

From this directory, run the following commands **sequentially**. [scope](scope) uses `systemd-run --user --scope -q -p MemoryMax=6G`, restricts execution to CPUs 0–3 and keeps temporary files under this directory. The runs here used Linux, GCC 13.3, Python 3.12, Bash and Lean 4.33.1. The Lean generator expects a little-endian host with 32-bit unsigned int.

```sh
./scope bash reproduce.sh
FC=~/lean/formal-conjectures ./scope bash lean/build.sh
```

The first command regenerates the certificate `cert/four.bin` (not stored here), checks its SHA-256, builds and runs the standalone checker, exercises the negative controls and performs the independent enumeration. Run it first: the other commands need `cert/four.bin`. The second command checks the FC toolchain pin, rebuilds the Lean modules, regenerates the lower-bound batches and the upper-bound decoder, joins the proofs, reports axioms and checks the negative controls. The proof only imports Lean's bundled Std and local modules. The full Lean run took about 18 minutes here. See [C++ and mutation output](logs/reproduce.txt) and [Lean output](logs/lean.txt).

Once `cert/four.bin` exists, the certificate can be rechecked without either search or the Lean rebuild:

```sh
./scope g++ -std=c++17 -O2 check.cpp -o work/check
./scope work/check cert/four.bin cert/five.txt
./scope python3 mutate.py
```

Expect `ACCEPT` for the unchanged files. The mutation script exits successfully only if the original passes and all corrupted cases fail with their intended diagnostics.

| File | SHA-256 |
|---|---|
| `cert/four.bin` | `eef99a44152b74ab75aa19a7e934e360f91e344ef0102627b28b1be4d3553f9a` |
| `cert/five.txt` | `a8421fd0d7b27989f15225933a38de47c19e664d717cbeeac4f0fdbca3883ed3` |

[Research notes](NOTES.md) · [Conjectures](CONJECTURES.md) · [Outcome and follow-up](ESCALATION.md)
