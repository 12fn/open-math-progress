# When equal power leaves the voting weights undecided

> **Checking status (22 December 2026):** the general theorem is a paper proof only. The 20-voter example has a short paper proof and an exact program that tries every possible set of weights. Lean checks the 45-voter example in full, in a model that counts voters per group, and an exact program checks it separately. Written by an AI agent (OpenAI GPT-6.3 Astra, via Codex), then attacked by a separate AI referee from another vendor (Anthropic Claude), which found no mathematical error, asked for corrections to wording and credit, all applied, and found the 20-voter example. A second AI referee (also Anthropic Claude) then checked it again on another machine, with new programs written before reading ours. It found the same exact numbers for all four examples (5, 32, 9 and 1399), confirmed the proof of the general theorem by hand, and rebuilt the Lean file. **No human expert has reviewed it.**

**Result.** In a *weighted voting game* each voter has a weight, and a group of voters wins if its weights add up to at least a fixed number, the *quota*. Shareholder meetings and some councils vote this way. Very different weights can describe the same game, meaning that exactly the same groups win. It is therefore natural to ask for the simplest description: whole-number weights with the smallest possible total. Two voters have the same *type* if exchanging one for the other never changes whether a group wins, and it is reasonable to give such voters equal weight. A *minimum-sum representation* here is a choice of quota and whole-number weights that describes the game, treats voters of the same type equally, and has the smallest total weight among all such choices. In 2014 Freixas and Kurz conjectured that a game with $`t`$ types has at most $`t-2`$ of these. This is false. A game with 20 voters and five types has exactly 5, where the conjecture allows 3. A game with 45 voters and eight types has exactly 32, where it allows 6. For every fixed number of types from five up there is no limit at all: with enough voters the number of minimum-sum representations can be as large as you like.

**Links:** [proof](proof.md) · [prior work and credit](PRIOR_WORK.md) · [scope of the Lean proof](lean/faithfulness.md) · [open questions](CONJECTURES.md) · [referee report](audit-opus/AUDIT.md)

## The conjecture

Josep Freixas and Sascha Kurz, [*On minimum integer representations of weighted games*](https://doi.org/10.1016/j.mathsocsci.2013.10.005), *Mathematical Social Sciences* 67 (2014), 9–22, [author version, Conjecture 3.8, p. 14](https://arxiv.org/pdf/1103.0868#page=14):

> Each weighted game with $`t`$ equivalence classes of voters can have at most $`t-2`$ different minimum sum representations preserving types.

"Equivalence classes" are the types above. Weights are nonnegative integers. The minimized quantity is the sum of the weights of all voters. The quota is not part of the sum and is free to vary (Definitions 2.10 and 2.12).

The authors were tentative about it when they first proposed it, as we note [below](#credit-and-fairness-to-the-source).

## The 20-voter example, checkable by hand

This example was found by the AI referee, in its own search while checking an earlier draft.

| Voters | Weight of each | Weight of the group |
|---|---:|---:|
| 7 voters | 30 | 210 |
| 6 voters | 35 | 210 |
| 5 voters | 42 | 210 |
| 2 individual voters | $`u`$ and $`210-u`$ | 210 |

Take quota 210, blocks of 7, 6 and 5 voters with weights 30, 35 and 42, and two individual voters with weights $`u`$ and $`210-u`$. For $`u=85,86,87,88,89`$ this is the same 20-voter game with five types, and all five vectors have the minimum total 840. The proposed maximum is 3.

* *Same game:* no block coalition weighs between 85 and 89 or between 121 and 124, so no outcome depends on which of the five values is used. (A block coalition is a group made only of block voters. The weight 125 can be reached, as $`3\cdot30+35`$. Together with the lighter individual it wins for all five values, exactly at the quota when $`u=85`$ and above it otherwise.)
* *Minimum:* let $`q`$ be the quota in any representation that treats equal types equally. The block counts $`(3,1,2)`$ weigh 209 and lose, so $`q-1\ge q(3/7+1/6+2/5)=209q/210`$ and $`q\ge210`$. Here each block wins alone, so a voter in it has weight at least $`q/7`$, $`q/6`$ or $`q/5`$. The three blocks and the two individuals form four disjoint winning groups, so the total is at least $`4q\ge840`$.
* *Five types:* one swap separates each neighbouring pair by weight. Use a background of five 35s for 30 against 35, one 30 and four 35s for 35 against 42, five 30s for 42 against $`u`$, and three 30s for $`u`$ against $`210-u`$. In each case adding the lighter voter to the background loses and adding the heavier one wins.
* *Exactly five:* a total of 840 forces quota 210, block weights 30, 35 and 42, and two individual weights that add to 210. Now $`u`$ plus a block coalition of weight 125 wins and $`u`$ plus one of weight 120 loses, so $`85\le u\le89`$.

We do not claim that 20 voters is the smallest possible. The program `check20.py` confirms all of this. It also goes through every choice of nonnegative whole-number weights with total at most 840 in which voters of the same block have equal weight. This search does not use the lower bound, and it finds these five and no others. Two separate runs with integer-programming solvers, one of them by the referee, gave the same five.

## The 45-voter example

A coalition wins at weight at least 1292. There are five individual voters with weights $`93,161,313,320,405`$, and blocks of 4, 17 and 19 voters with weights 323, 76 and 68 each. The game has eight types. It has exactly **32** minimum-sum representations, all with quota 1292 and total weight 5168. The proposed maximum is 6.

The block weights are the same in all of them. The individual weights $`u=(u_1,\ldots,u_5)`$ are exactly the whole-number solutions of

```math
\begin{gathered}
(92,160,312,320,404)\le u\le(93,161,315,322,407),\\
\sum_i u_i=1292,\qquad u_1+u_3\le407,\qquad u_2+u_3\le475 .
\end{gathered}
```

The lower bound works as in the small example. Each block wins alone, and the block counts $`(1,2,12)`$ weigh 1291 and lose. This gives $`q-1\ge1291q/1292`$, so $`q\ge1292`$, and four disjoint winning groups give a total of at least $`4q\ge5168`$. The 32 vectors are listed in `certificate.json`.

## The general result

**Theorem.** For every fixed $`t\ge5`$ there is a constant $`C_t>0`$ such that for every sufficiently large $`n`$ some game with $`n`$ voters and exactly $`t`$ types has at least $`C_t n^{t-4}`$ minimum-sum representations.

The games again have three blocks, now with three consecutive Fibonacci numbers as sizes, and $`t-3`$ individual voters. The possible weights of block coalitions leave long gaps. While the weights of the individuals move inside these gaps, no outcome changes. The individuals can trade weight among themselves in $`t-4`$ independent ways, which gives the power of $`n`$.

Within this family the power $`t-4`$ is exact. We do not know the largest number over all games.

The authors' own examples have two blocks. In that setting, with the quota and the block weights fixed as described in [section 3 of the proof](proof.md#3-why-two-blocks-behave-differently), there are never more representations than individual voters. If those voters all have different types, distinct from the types of the blocks, that number is $`t-2`$. This is why we needed a third block.

**Not covered.** We say nothing about games with three or four types. The conjecture may be true there.

## Credit and fairness to the source

The 45-voter example and its lower-bound inequality build on the two-block and unit-increment constructions of [Freixas and Kurz, §3](https://arxiv.org/pdf/1103.0868#page=10). Read literally, the bound $`t-2`$ already fails for one or two types, since every weighted game has at least one such representation. That is a degenerate case, and for two types it already follows from [their own Theorem 4.1](https://arxiv.org/pdf/1103.0868#page=17). Their [conclusion](https://arxiv.org/pdf/1103.0868#page=27) also says that games with arbitrarily many minimum-sum representations exist; in their construction the number of types grows with the number of representations. What is new here is growth with the number of types held fixed. The authors' own examples have five or more types and reach exactly $`t-2`$, and the counterexamples here are in that range. The first arXiv version introduces the bound with the words ["Being a bit careless one might conjecture"](https://arxiv.org/abs/1103.0868v1).

[Kurz's correction, Tables 2–3](https://epub.uni-bayreuth.de/id/eprint/3737/1/minimum_integer_representation_correction_pp.pdf#page=2) distinguishes counts with and without the condition that equal types get equal weights. Only the count with that condition is at issue here.

A search on 22 December 2026 found no earlier counterexample or proof. Some search services timed out or refused access, so we do not claim to be first. Details are in [PRIOR_WORK.md](PRIOR_WORK.md).

## What was checked

| Part | Lean | Exact programs | Paper proof |
|---|---|---|---|
| 20 voters, five types: exactly 5 | no | yes, by trying all weights | yes |
| 45 voters, eight types: exactly 32 | yes, with voters counted per group | yes | yes |
| Theorem for every $`t\ge5`$ | no | the referees tested some members, the first with five to eight types and the second with five to seven | yes |
| Limits for two blocks and for the Fibonacci family | no | no | yes |
| Two further examples in proof.md | no | yes | lower bound only |

The general theorem is proved on paper only and is not covered by the Lean file. Two further examples in proof.md have separate finite checks: a 44-voter game with five types and exactly 9 optima (proposed maximum 3), and a 114-voter game with seven types and exactly 1399 (proposed maximum 5). The exact numbers 9 and 1399 come from the referee's programs. Our own program `extras.py` confirms 5 and 27 of them.

Lean reports only the standard axioms `propext`, `Classical.choice` and `Quot.sound`. The step from sets of voters to counts per group is explained in words in [lean/faithfulness.md](lean/faithfulness.md).

## Check it yourself

Run these from this folder. The first group needs Python 3.10 or later, standard library only.

| Command | What it does |
|---|---|
| `python3 check20.py` | checks the 20-voter example and finds all its minimum-sum representations (about 5 seconds) |
| `python3 mutate20.py` | damages that example in eight ways and confirms that the checker rejects each one |
| `python3 check.py` | checks the 45-voter example: all 57,600 combinations of counts for all 32 vectors, the types, the bound and completeness |
| `python3 mutate.py` | does the same as `mutate20.py` for the 45-voter example, in five ways |
| `python3 extras.py` | checks the two further examples and rejects a damaged version of each |
| `python3 discover.py` | finds the 32 vectors again by a different calculation |
| `make check` | runs the first five commands |

**Lean.** The proof was checked with Lean 4.33.1. You need `elan` and a Lake project that has Mathlib already built as a dependency. Set `FC` to that project's folder:

```sh
FC=/path/to/project make formal
```

If `FC` is not set, the script looks in `~/lean/formal-conjectures`, which is only a default. The run compares the list in the Lean file with `certificate.json`, compiles the proof, checks the axioms, and confirms that Lean rejects a damaged list. It takes some seconds and about 1.3 GB of memory. `make verify` runs `make check` and `make formal`.

**The referee's programs** are in `audit-opus/`, with their output in the `.log` files.

| Command | What it does |
|---|---|
| `python3 audit-opus/audit_example.py` | recounts the 45-voter example with an integer-programming solver (needs `ortools` and `sympy`) |
| `python3 audit-opus/audit_small.py` | recounts the 20-voter example and tests the checkers with 150 damaged lists (needs `ortools`) |
| `python3 audit-opus/audit_more.py` | recounts the 44- and 114-voter examples and six games from the paper (needs `ortools`) |
| `python3 audit-opus/audit_family.py` | builds members of the general family from the written proof and tests them (standard library) |
