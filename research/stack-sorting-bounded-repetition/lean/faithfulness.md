# What the Lean statements mean

[StackWords.lean](StackWords.lean) formalizes the stack process of
[Khan v1, §2, Definition 2.1](https://arxiv.org/pdf/2609.05681v1#page=3).
All names below are in namespace `StackWords`. The proof is parametric in
an arbitrary type $\alpha$ with a linear order. Only finite lists of
letters are considered. There is no finiteness assumption on $\alpha$,
nor a requirement that all alphabet symbols occur.

| Paper concept | Formal definition |
| --- | --- |
| Word $w$, capacity $m\ge1$ | `List α`, `m : ℕ` with `hm : 0 < m` in the general theorems |
| Sorted output | `Sorted` uses `List.Pairwise (· ≤ ·)`, so every earlier entry is at most every later one. This agrees with adjacent weak increase by transitivity. |
| Input position order | `List.Sublist` allows arbitrary deletions, preserving the positions' order. |
| $231$ | `Has231` asks for `[a,c,b]` with `b < a` and `a < c`. |
| $2^{m+1}1$ | `HasRepeat m` uses `replicate (m+1) a ++ [b]` with `b < a`. Equality of the first $m+1$ values is required. |
| Output queue and stack | The pair given to `step` has the output in chronological order first and the stack **top first** second. Both start empty. |
| Rules (iii) and (iv) | `unload m x` returns the list of pops and the remaining stack. It pops $y$ if $`y<x`$ or if $y=x$ and the initial run, measured by `takeWhile (· == y)`, has length exactly $m$. It recurses on the tail with the same pending $x$. |
| Rules (i), (ii) and a nonfull tie | `unload` stops. `step` appends the returned pops to the output, then puts $x$ at the head of the remaining stack. |
| One pass $s_m$ | `scan` folds `step` left to right. `sortPass` appends the remaining stack as stored. Its head is the most recent surviving push, so this is the paper's final drain. |

## Proof correspondence

- `run_count` and `unload_cut` justify the count interpretation of the top run and the split $S=LR$ of the [proof](../proof.md). The implementation takes the actual run length. Bounds on whole-stack multiplicities are proved invariants.
- `scan_inv` proves stack order, capacity, conservation for each letter, the prefix lemma and the sorting criterion together, by induction appending one letter. Induction on a reversed list only implements this right-end induction. The machine still reads left to right.
- `emitted_iff` identifies membership in the pre-drain output with `Exposed`, the disjunction of a rise from that value and a count exceeding $m$.
- `sorted_insert` and `avoids_snoc` give the two extension rules. `one_pass_iff` states exactly the finite-capacity characterization, for every word including the empty one.
- `last_max_iff` uses $pMq$ with all of $p$ at most $M$ and all of $q$ strictly below $M$. The strict inequality `p.count M < m` counts the separated occurrence by reserving one slot. It is required only if $q$ is nonempty. The theorem is the last-maximum form of the recursion. Grouping consecutive separators to match the indices $c_i,r_i,G_i$ of Corollary 7.7 is done on paper in [proof.md](../proof.md).
- `minimal_iff` characterizes `MinimalFailure` for every positive finite $m$. Here a proper subsequence is a sublist unequal to the whole list.
- `tortoise_iff` expands $m=1$. `hare_iff` uses any $m>|w|$, exactly the representative of $s_\infty(w)$ in [Lemma 2.3](https://arxiv.org/pdf/2609.05681v1#page=3). It proves the criterion for every such choice. Agreement of all these outputs with an uncapped machine follows on paper from the length bound. There is no separate infinite-capacity implementation in Lean.

## Trust and replay

Run `FC=~/lean/formal-conjectures python3 lean/check.py` from the project root.
The wrapper uses the specified toolchain and its existing Mathlib build.
It checks the source with warnings treated as errors, reads the six
`#print axioms` reports, and checks rejection of a temporary theorem with
the repetition parameter increased by one. The only imports are
`Mathlib.Order.Defs.LinearOrder` and `Mathlib.Data.List.Basic`.
The proof uses kernel-checked terms, including the arithmetic discharged by
`omega`. It contains no finite enumeration, trusted computation or external
certificate. The Python experiment is separate.
