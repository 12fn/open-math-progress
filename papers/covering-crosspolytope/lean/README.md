# The Lean proof

[CrosspolytopeCovering.lean](CrosspolytopeCovering.lean) proves both conjectures of Joós in Lean 4 with Mathlib. It has no `sorry` and no `native_decide`, and it uses only the three standard axioms of Mathlib (`propext`, `Classical.choice`, `Quot.sound`). Definitions and statements come first in the file.

| Name in the file | Statement |
|---|---|
| `crossPolytopeCoveringConjectureTwoMulAddThree` | Conjecture 2: γ for 2d+3 copies is (d−1)/d, for all d ≥ 6 |
| `crossPolytopeCoveringConjectureTwoMulAddFour` | Conjecture 3: γ for 2d+4 copies is (2d−3)/(2d−1), for all d ≥ 5 |
| `coveringFunctional_two_mul_add_three` | the first formula, for all d ≥ 2 |
| `coveringFunctional_two_mul_add_four` | the second formula, for all d ≥ 3 |
| `colorable_G`, `colorable_H` | a cover with a smaller ratio gives a colouring of the graph G_d with 3 colours, or of H_d with 4 colours |
| `not_colorable_G` | G_d has no colouring with 3 colours (d ≥ 2) |
| `not_colorable_H` | H_d has no colouring with 4 colours (d ≥ 3) |

**The same statements as in the DeepMind files.** Google DeepMind formalised the paper of Joós and keeps both conjectures as open statements, `Convex.CrossPolytopeCoveringConjectureTwoMulAddThree` and `Convex.CrossPolytopeCoveringConjectureTwoMulAddFour` ([formal-papers-2023](https://github.com/google-deepmind/formal-papers-2023), Apache 2.0). The two statements here, and the definitions of the covering functional, of a cover, of a translate and of the crosspolytope, have the same text as there. Differences: the namespace is `CrossCover`, not `Convex`, and the 1-norm is defined in this file as the sum of the absolute values of the coordinates. The two versions were compared as text on 23 December 2026. They were not compiled together, because the DeepMind files need a newer version of Lean.

**Differences from the proof in the paper.** The case of three colours is proved by lifting to the integers (the remark in Section 3 of the paper). The bound in Lemma 4 is checked by a small table and not by the case split of the text. The finite check for the squares is done by the kernel.

**Not in Lean:** the topological remark, Payan's theorem, and the computation for 2d+5 copies.

**How to check it.** The file was compiled with Lean 4.33.1 and Mathlib v4.33.1 (commit `0df444a360eaa60ab8c11dca51a86af692955474`):

```sh
export FC=/path/to/project   # a Lean 4.33.1 project with a built Mathlib in .lake/packages
./check.sh                   # about 15 seconds and 5 GB of memory, should end with LEAN CHECK PASSED
```

The Lean proof was written by a Claude model (Anthropic) from the notes behind the paper. A second session compiled it again and compared the statements with the paper and with the DeepMind files.
