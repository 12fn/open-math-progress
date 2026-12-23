# The Lean proof

[LynessPowers.lean](LynessPowers.lean) proves the two theorems of the page and Conjectures 1.7 and 5.5 in Lean 4 with Mathlib. The proof follows [PROOF.md](../PROOF.md). It has no `sorry`, and it uses only the three standard axioms of Mathlib (`propext`, `Classical.choice`, `Quot.sound`). The last lines of the file print them.

In the file the sequence starts with `x 0`, `x 1`. These are the paper's $`x_{-1}`$ and $`x_0`$, so the paper's $`x_n`$ is `x (n + 1)`. Always α > 0. `cst α` is c = max(|ln α|, ln(1 + α)), and `Theta k` is Θ = min(k, k/(k − 1)).

## Proved in full

| name in the file | statement |
|---|---|
| `limsup_abs_log_le`, `eventually_abs_log_le`, `abs_log_le_explicit` | Theorem 1: for 0 < k < 1 the limsup of $`\lvert\ln x_n\rvert`$ is at most 2c/(1 − k)²; the last one also gives a rate |
| `bounded_above_and_below` | for 0 < k ≤ 1 every solution stays between two positive constants |
| `unbounded_of_start` | Theorem 2: for k > 1 the explicit condition on the start, under which the solution is unbounded |
| `conjecture_1_7` | Conjecture 1.7: k in (0, 1], every α > 0 |
| `conjecture_5_5` | Conjecture 5.5: for every k > 1 and every α > 0 there is an unbounded solution |

## Conjecture 1.6: only one case

| name in the file | statement |
|---|---|
| `case_25_bounded`, `conjecture_1_6_case_25` | special case 25, $`x_{n+1}=(\alpha+\beta x_n^k)/(Cx_{n-1}^k)`$ with α, β, C > 0: every solution is bounded for k in (0, 1], and so for k in (0, 1/2] |
| `conjecture_1_6_of_other_cases` | **if** every solution is bounded in the other 48 special cases, then Conjecture 1.6 holds |

The other 48 cases are theorems of the paper of E. Camouzis. In the file they are a hypothesis. So Conjecture 1.6 as a whole is **not** proved in Lean.

## A remark: Conjecture 1.3

| name in the file | statement |
|---|---|
| `tendsto_atTop_of_four_le`, `exists_unbounded_of_four_le` | the statement of Section 7 of [PROOF.md](../PROOF.md), k ≥ 4 |
| `conjecture_1_3` | unbounded solutions for k ≥ 4 in the five special cases 27, 29, 35, 42 and 47, for all positive parameters |

For case 27 the credit belongs to S. Stević (2007), see the [README](../README.md) of the page.

## How the statements were read

- The powers are real powers. "Bounded" means that there is a number M with $`\lvert x_n\rvert\le M`$ for all n.
- Conjectures 1.7 and 5.5 are printed without a condition on α. The file takes α > 0, which is the convention of the paper for its special cases. Conjecture 5.5 does not say for which α; the file has all α > 0.
- In `conjecture_1_7` the starting values are positive. The paper allows nonnegative ones, if the denominators are positive. For case 25 this is the same. `case_25_bounded` is stated in the form of the paper.
- Conjectures 1.3, 1.6, 1.7 and 5.5 were compared with the page images of the paper (pp. 137, 139 and 166).

**What is not in the file:** the 48 other cases of Conjecture 1.6, the remark that the factors k(2 − k) and Θ cannot be improved for the map T, and the example of the page.

## How to check it

The file was compiled with Lean 4.33.1 and Mathlib v4.33.1. In a project with this version of Mathlib:

```sh
lake env lean LynessPowers.lean
```

It takes about ten seconds and prints the lists of axioms. `check.sh` of the page does not run Lean.

The Lean proof was written by a Claude model (Anthropic). Two other sessions compiled it again. One of them also compared the statements with the printed conjectures.
