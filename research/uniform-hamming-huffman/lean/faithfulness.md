# What the Lean file proves

[HHT.lean](HHT.lean) compiles with Lean 4.33.1 and Mathlib. It uses no `sorry` and no `native_decide`, and only the axioms `propext`, `Classical.choice` and `Quot.sound`. To run it, see [run.sh](run.sh).

## The definitions

The model is that of [Lin and others, §§2 and 5](https://www.numdam.org/item/10.1051/ro/2022066.pdf#page=3).

* `W` is a word: a list of Booleans, read from the root of the tree. A code is a `Finset W`.
* `dist` counts the places where two words differ, up to the end of the shorter one.
* `Good` asks for `dist` at least 2 between any two different words of the code. **Lean does not contain trees.** That these codes are exactly the Hamming–Huffman trees of the paper is proved in prose, in the section "Codes and trees" of [proof.md](../proof.md).
* `cost` is the sum of the word lengths. The paper's cost is this number divided by the number of symbols.
* `Two` says that every word has one of two lengths. The two may be equal, and there is no upper limit on the length.
* `Optimal` compares a code with all good codes of the same size.

In Lean, `H` is $`h-1`$. So there are $`2^H+(H+1)`$ symbols, with $`H\ge6`$.

## The theorems

| Name | Statement |
|---|---|
| `two_lower` | the lower bound $`hN+4h`$ for every good code with at most two lengths |
| `separation` | a good code with two lengths reaches this bound, and another good code costs one less |
| `example71` | the same for 71 symbols: 525 and 524 |
| `need_three` | an optimal code exists, and no optimal code has at most two lengths |

## What Lean does not prove

* the step from trees to codes, see above,
* how many words of each length the cheaper code has. The statements give only its size, validity and total,
* anything in [refinements.md](../refinements.md), in particular that 524 is the optimum or that 71 is the smallest such size.
