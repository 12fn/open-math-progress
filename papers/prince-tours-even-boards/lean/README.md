# The Lean proof

[PrinceTours.lean](PrinceTours.lean) proves the theorem of the paper in Lean 4 with Mathlib. It has no `sorry` and no `native_decide`, and it uses only the three standard axioms of Mathlib (`propext`, `Classical.choice`, `Quot.sound`). The statements are quoted at the top of the file.

| Name in the file | Statement |
|---|---|
| `prince_closed_tour_iff` | for n ≥ 1, the k-prince has a closed tour of the 2n × 2n board if and only if k is odd and k ≤ 2n − 1 |
| `princeGraph_isHamiltonian_iff` | the same with `SimpleGraph.IsHamiltonian` of Mathlib |
| `mella_open_problem` | the open problem of Mella: a closed tour exists for all n ≥ 1 and all odd k ≤ 2n − 1 |

**What a closed tour is.** A sequence of cells t(0), t(1), …, t(4n²) = t(0) in which every cell is t(i) for exactly one i < 4n², and in which each step, the last one too, has 1-norm length exactly k.

**The version of Google DeepMind.** Their Lean version of Mella's paper ([formal-papers-2023](https://github.com/google-deepmind/formal-papers-2023), folder `arxiv/2307.16868`) states the question as `princesTourOpenProblem`: for all n, k with n ≥ 1, k odd and k ≤ 2n − 1 the prince graph of the 2n × 2n board has a closed tour sequence. This is the statement `mella_open_problem`, but the definitions of the board and of a tour are written in another form there. The two versions were compared by reading on 23 December 2026. They were not compiled together.

**Differences from the proof in the paper.** The tightest board and the frames are the same. The induction over the frames is a little simpler: the tour on the board {0, …, m}² is only asked to contain the k steps from (m − i, m) to (m, m − k + i), 1 ≤ i ≤ k, at the upper right corner. The case k | m uses another switch, and k = 1 is part of the same induction.

**Not in Lean:** anything about boards that are not even squares.

**How to check it.** The file was compiled with Lean 4.33.1 and Mathlib v4.33.1 (commit `0df444a360eaa60ab8c11dca51a86af692955474`):

```sh
export FC=/path/to/project   # a Lean 4.33.1 project with a built Mathlib in .lake/packages
./check.sh                   # about 10 seconds, should end with LEAN CHECK PASSED
```

The Lean proof was written by a Claude model (Anthropic) from the notes behind the paper. A second session compiled it again and read the statements and definitions.
