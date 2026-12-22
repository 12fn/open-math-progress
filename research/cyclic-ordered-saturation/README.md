# When every new chord completes the pattern: small saturated hosts on a circle

**In plain English.** Put points on a circle and join some pairs of them by chords. Choose a fixed *pattern*, here five chords on ten points. It occurs in a set of chords if one can pick ten of the points so that, going around the circle, they are joined at least by these five chords. Further chords between them do no harm. A mirror image does not count. We want a set of chords that does **not** contain the pattern, but such that **every** further chord would complete one. Such a set is called *saturated*. How few chords can it have when the number n of points is very large?

For some patterns the answer grows with n. For others a fixed number of chords is enough, however many points there are. Bošković and Keszegh studied this in 2022, for points on a line and for points on a circle. For one pattern with five chords they knew the answer on the line, a fixed number. On the circle they wrote "we do not know the answer". **We show that on the circle a fixed number is also enough: 31 chords, for every n ≥ 11.**

**An example you can check by hand.** Number ten points 0 to 9 around the circle. The pattern is

```math
0\text{–}4,\qquad 1\text{–}2,\qquad 3\text{–}8,\qquad 5\text{–}6,\qquad 7\text{–}9 .
```

It may be turned around the circle. Going the short way round, its chords span 4, 1, 5, 1 and 2 steps. Exactly one of them spans 2 steps, and this stays true when the pattern is turned.

Now take **all chords except the ten that span 2 steps**. These are 45 − 10 = 35 chords.

* The pattern is not there, because it always needs a chord of span 2.
* Add any chord of span 2. Turn the pattern until 7–9 lies on it. The other four chords have spans 4, 1, 5 and 1, so they are all present. The pattern is complete.

So this set is saturated. With ten points nothing smaller works: the pattern can be placed in only ten ways, each missing chord needs a placement of its own, so at most ten chords can be missing. With fewer than ten points the pattern never fits, so only the set of all chords is saturated.

| Points n | up to 9 | 10 | 11 | 12 and more |
|---|---|---:|---:|---|
| Fewest chords | all $`\binom n2`$ | **35** | **31** | between 4 and 31 |

**What this does and does not say:**

1. **The general question stays open.** Problem 42 of Bošković and Keszegh asks whether the circle always does as well as the line, up to a constant factor. We show that it does for the one pattern they singled out and for two infinite families. For arbitrary patterns it is open.
2. **On the line, the result for this pattern is theirs** (Theorem 20 and Claim 23). We add the circle.
3. **Known on the circle before:** if one only asks that every new chord creates a *new* copy, and copies may be there from the start, a fixed number suffices. This is Theorem 41 of the authors. The difficulty is to have no copy at the start.
4. **The value 31 rests on a computer search,** run with two independent programs. The value 35 has the short proof above. We do not know the exact values for n ≥ 12.

> **Checking status (22 December 2026):** hand proofs, with computer programs for the numbers at n = 11. **Nothing is checked in Lean.** Written by one AI agent (OpenAI's GPT-6.3 Astra), then checked by one separate AI referee (Anthropic's Claude) with its own programs. The referee found no error in the mathematics and asked for small changes in wording, which are made here. A second AI referee (also Claude) read the rewritten page and the proofs, confirmed 35 and 31 with a third search, and also found no error. It asked for clearer definitions on this page, which are added. **There has been no peer review, and no human expert has checked it.**

> **Prior-work audit (22 December 2026):** a separate AI audit found the linear half of our second family partly known, as described [below](#what-is-ours-and-what-is-not). For the rest we found no earlier proof. **Later the same day GitHub was searched for the topic and for the arXiv number of the source, in issue titles and texts and in the files of four public proof projects, with no hit except the issue on Problem 43 named below.** GitHub search does not cover everything. The audit compared with the arXiv version of the source, not with the journal text. We make no claim of priority.

## The source

Vladimir Bošković and Balázs Keszegh, *Saturation of Ordered Graphs*, SIAM Journal on Discrete Mathematics 37 (2023), 1118–1141 ([DOI](https://doi.org/10.1137/22M1485735), [arXiv:2203.05307](https://arxiv.org/abs/2203.05307)). Page numbers are those of the arXiv version. In Section 5 the authors say that their saturated graphs for two similar patterns also work on the circle. [They go on (p. 29)](https://arxiv.org/pdf/2203.05307#page=29):

> Yet for example the witness we had for $`\Gamma_{\{1,1,0\}}`$ contains a copy of $`\Gamma_{\{1,1,0\}}`$ in the cyclic setting, so for this graph we do not know the answer in the cyclic case.

Here $`\Gamma_{\{1,1,0\}}`$ is the pattern of our example. [On p. 30](https://arxiv.org/pdf/2203.05307#page=30) they ask:

> **Problem 42.** Is it true for every ordered graph $`G`$ that $`\operatorname{sat}_{\circ}(n,G)=O(\operatorname{sat}_{<}(n,G))`$?

The symbol $`\operatorname{sat}_{<}`$ is the smallest number of edges of a saturated graph on n points on a line, and $`\operatorname{sat}_{\circ}`$ is the same on a circle (the source uses a small circular arrow). By Theorems 3 and 30 of the authors both are either *bounded* (at most a fixed number) or grow like n.

**What stands.** Everything the authors prove. They asked a question and made no conjecture here, so nothing is contradicted.

## The result

A *linked matching* is a chain of chords ("links") in which neighbouring links cross and no other two links do. In addition, the i-th link covers $`m_i`$ short chords that cross nothing. It is written $`\Gamma_{\{m_1,\dots,m_k\}}`$, and the numbers $`m_i`$ are its *decorations*. The example has three links, 0–4, 3–8 and 7–9, and the decorations 1, 1, 0.

1. **The pattern 04, 12, 38, 56, 79 is bounded on the circle.** The smallest numbers are 35 at n = 10 and 31 at n = 11. The same 31 chords work for every larger n, with all other points left empty.
2. **All three-link patterns with decorations a, a, 0** are bounded on the circle, for every a ≥ 1, and so are their mirror images 0, a, a. The host generalises the example: take $`6a+4`$ points and all chords except those that span from 2 to 2a steps ([PROOF.md, Section 2](PROOF.md#2-a-core-with-a-range-of-distances-deleted-hand)).
3. **Longer chains.** Take at least five links with decorations

```math
0,\ 0,\ 1,\ *,\ \dots,\ *,\ 0,\ 0,
```

where the stars are any numbers ≥ 0, possibly none. These patterns and their mirror images are bounded on the line and on the circle ([PROOF.md, Section 4](PROOF.md#4-longer-paths-of-links-hand)). **Part of the statement about the line was known,** see the next section.

For all these patterns the answer to Problem 42 is yes.

**How the proofs work.** It is enough to find one saturated set with two neighbouring empty points, because empty points can then be multiplied (Theorem 30 of the authors). For the first two results we start with all chords and remove those of a certain range of spans. The pattern always needs one of the removed spans. For the longer chains we use the overlapping copies of the authors, and show in addition that no copy can run across the place where the line is closed to a circle.

## What is ours and what is not

**Not ours:**

- **Bošković and Keszegh (2022):**
  - the patterns, the question and Problem 42;
  - on the line, bounded saturation for 04, 12, 38, 56, 79 (Theorem 20, Claim 23);
  - on the circle, bounded saturation for the decorations 0, 1, 0 and 1, 0, 1 (Section 5), and the bounded weaker version, *semisaturation*, for every pattern used here (Theorem 41);
  - the step from one finite example to all n (Theorem 30);
  - the overlapping copies (Definition 24, Lemma 26, Theorem 27 and Figure 11), on which our Section 4 is built;
  - **on the line, Corollary 29:** the longer chains with at least eight links whose third-from-last decoration is 0 or 1.
- **Neighbouring work.** Jason O'Neill and Sam Spiro, [*Saturation Problems in Convex Geometric Hypergraphs*](https://arxiv.org/abs/2109.09931) (2021), also study points on a circle, for patterns with two edges.

**Ours, as far as the audit found:**

- the circle for 04, 12, 38, 56, 79, with the values 35 and 31 and the bound 31 for every larger n;
- the circle for the decorations a, a, 0;
- the circle for the longer chains with at least five links;
- the line for the longer chains **only where Corollary 29 does not reach:** five, six or seven links, or a third-from-last decoration of 2 or more.

**On Problem 43.** This is a related question of the authors about forbidding two patterns at once. A [public GitHub issue of the trureturing project](https://github.com/the-omega-institute/trureturing/issues/45595) (18 December 2026) announces a refutation, which we have not checked. It would not by itself answer Problem 42.

## What stays open

- **Problem 42** for arbitrary patterns.
- **The exact value for n ≥ 12.** We only know that it is between 4 and 31.
- **Other three-link patterns** on the circle, for example with decorations a, b, 0 and a ≠ b, both at least 1. Our construction does not cover them.

## Check it yourself

```sh
sh check.sh        # a few seconds, needs Python 3.9 and g++
sh check.sh all    # also the referee's programs, about three minutes
```

Set `PYTHON` and `CXX` to choose an interpreter and a compiler. The two infinite families rest on the hand proofs. The programs only test small members.

| Program | What it does |
|---|---|
| [example.py](example.py) | The example above with ten points ([example.out](example.out)) |
| [check.py](check.py) | Tests from the definition that hosts are saturated: the one with 31 chords at n = 11, 12 and 13, and small members of both families ([check.out](check.out)) |
| [exact.cpp](exact.cpp) | The search for the smallest number at n = 10 and 11. It finds 35 and 31 and rules out anything smaller ([exact.out](exact.out)) |
| [audit/most_missing.cpp](audit/most_missing.cpp) (written by the referee, like all programs in `audit/`) | The same two numbers by a different search, without using the symmetry of the circle ([most_missing.out](audit/most_missing.out)) |
| [audit/hosts.py](audit/hosts.py), [audit/definition.py](audit/definition.py) | The host with 31 chords for n = 11 to 16, and the table of placements in PROOF.md, Section 3 ([hosts.out](audit/hosts.out)) |
| [audit/distance_family.cpp](audit/distance_family.cpp) | Decorations a, a, 0 for a = 1 to 4 ([distance_family.out](audit/distance_family.out)) |
| [audit/long_family.cpp](audit/long_family.cpp) | All 8,192 longer chains with at most 38 points: no copy on the line or on the circle, and every chord at an empty point completes one. For the 16 chains with at most 20 points, saturation is tested in full ([long_family.out](audit/long_family.out)) |

The file [audit/copies.hpp](audit/copies.hpp) is the referee's search for copies.

**Fixes applied.** After the referee's report: a sentence with a useless estimate in Section 2 was replaced by the correct lengths. In Section 4 the case where the cut falls inside a short chord was added, and the case of five links is explained. The reason why the circle bound implies the comparison with the line is stated. After the audit the exact extent of Corollary 29 was added. After the second referee's report the page says what an occurrence of the pattern is, and the definition of a linked matching is corrected.

## Not checked

- The journal text. We compared the definitions, quotations and page numbers with the arXiv version.
- The authors' own proofs. We use Theorem 30 only as an idea and prove the needed step directly.
- The announcement about Problem 43.
- The audit covers what was public and findable on 22 December 2026. GitHub was searched, and only the issue named above was read. Recent or unindexed work may be missing.

## Use of AI

The proofs and the programs `check.py` and `exact.cpp` were written by an AI system (OpenAI's GPT-6.3 Astra). The programs in `audit/` were written by the AI referee (Anthropic's Claude), and the prior-work audit was also done by Claude. Another Claude agent compared the statements with the source, applied the fixes and wrote this page, `example.py` and `check.sh`, which the second referee checked. That agent also renamed the referee's programs and changed a few comments in them. The work was directed by Finnegan Norris. Please cite Bošković and Keszegh for the question and the method of overlapping copies.
