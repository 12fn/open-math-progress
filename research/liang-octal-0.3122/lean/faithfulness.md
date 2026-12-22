# From Liang's rules to the Lean statement

Source references are to [arXiv:2611.29198v2](https://arxiv.org/pdf/2611.29198v2). All names are in namespace `Liang` in [Liang.lean](Liang.lean). Only `Std` is imported, using the Lean version pinned by the supplied formal-conjectures checkout.

## Semantics

* Section 2.1 represents the game by a multiset. Here `loses a b x y` uses four natural-number slots. Delete zeros and forget the order to read the multiset. Four slots suffice because §2.4 forbids splitting. Every slot move gives a paper move, and every paper move lifts to a slot move by choosing an occurrence of its heap. Duplicate lifts do not affect a Boolean disjunction. Since all moves decrease the sum, induction on that sum identifies the slot outcomes with the paper outcomes for every such representation. No assumption about the relative sizes of the four slots is needed.
* In §2.4 the string `3122` allows exactly the following cases. `hit n f` tests them in the indicated order. Its proof argument to `f` certifies strict decrease.

| Tokens taken | Guard | New size | Digit interpretation |
|---|---|---|---|
| 1 | $`0<n`$ | $n-1$ | 3 permits removal at 1 and subtraction above 1 |
| 2 | $n=2$ | 0 | 1 permits removal only |
| 3 | $`3<n`$ | $n-3$ | 2 requires a positive remainder |
| 4 | $`4<n`$ | $n-4$ | 2 requires a positive remainder |

* `loses` is the actual well-founded game recursion. True represents P. At total zero it is false, as required by the misère convention in §2.1. At positive total it negates the disjunction of finding a P option in any slot. In particular `loses 2 2 x y` represents the P indicator of the paper's $o(2,2,x,y)$.

## Certificate and conclusion

* `gap` adds the two truncated differences, so it equals the absolute integer difference. `table_rule` proves this conversion in its last step. `near` includes equality at 4.
* `foldAt`, `mask` and `cand` implement equation (2) in [the proof](../proof.md). `rhs` applies one move recursion to the candidate. `cell` reads bit $7i+j$ of the selected type matrix. `chart` supplies the ordered residues and the near bit.
* `test` checks both the recursion and the conditional table rule. `every n` is the conjunction on indices below $n$, with `extract` proving elimination. `boxes` uses `decide +kernel` on both orders for all prefixes and the full finite rectangle. `small` instantiates it. `transfer` transports the test using label equalities for decrements from 0 through 4, which cover the parent and every legal option. `along_diag`, `along_x`, `along_y` and `all_tests` extend it by descent on $x+y$. Then `correct` proves agreement with the game by descent on the total, also covering both prefix slots.
* `table_rule` states the explicit classification. `conjecture_4_1` quantifies over two ordered pairs of naturals, all four entries at least 3, with matching residues and equivalent distance inequalities. It concludes equality of their actual game outcomes. Naturals cover all integers in the specified range. `sharpness` checks the known two outcomes at the excluded boundary using `correct` and kernel evaluation.

Run `FC=~/lean/formal-conjectures python3 lean/check.py` from the parent directory. The script checks the source and the printed axiom dependencies of all three endpoints, then runs two finite-theorem mutation tests via standard input. No Python data, generated proof object or external calculation is imported by Lean.
