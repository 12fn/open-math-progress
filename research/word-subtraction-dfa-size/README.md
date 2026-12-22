# Problem 2.1 — both polynomial bounds fail

> **Prior work: this answer was already known.** A [September 2026 manuscript with Lean sources (Srikumar, *Exponential Periods in Finite Subtraction Games*)](https://github.com/karthiksrikumar/Exponential-Periods-in-Finite-Subtraction-Games/tree/5aff770bff04ac742df31e17f5fda0deecbfac04) already implies it, as do Zenodo records by [Liang](https://zenodo.org/records/24786705) and [QingCaiA](https://zenodo.org/records/25124839); [Zixuan He](https://api.datacite.org/dois/10.5281/zenodo.25026943) addresses Problem 2.1 directly. We found these only after completing our own proof. What follows is an **independent proof with a Lean 4 kernel check** of the exact DFA sizes, published as a confirmation; we claim no priority. Details: [PRIOR.md](PRIOR.md).


**Verdict.** No for maximum move length and no for total move
length, even for a fixed one-letter alphabet. The result was
**already implied by earlier work**. This directory gives an
independent proof, with the exact minimum DFA size of the witness
family verified in Lean. The scout's proposed binary construction
also works.

## Exact questions

Yusuke Inoue and Hiroki Inazu, *Word Subtraction Games*, version of
November 27, 2026, [arXiv:2611.09157v2, Problem 2.1, p. 21](https://arxiv.org/pdf/2611.09157v2#page=21).
Fix a finite nonempty alphabet $\Sigma$, take any nonempty finite
$S\subseteq\Sigma^+$ and write $\ell=\max_{s\in S}|s|$. Here are
the two sentences in question, with mathematical typesetting and
line breaks normalized. The first is also quoted in the supplied
shortlist, §1 (scout notes, not included).

> In particular, is there a polynomial $p$, independent of $S$, such that every such language $L_{\mathcal N}(S)$ can be recognized by a DFA with at most $p(\ell)$ states?

> A related question is whether a polynomial bound is possible in terms of the total length $\sum_{s\in S}|s|$ of the subtraction words.

## Result verified here

For every integer $n\ge1$, fix any letter $a\in\Sigma$. The set
$S_n$ given in [proof.md, §1](proof.md) consists entirely of positive
powers of $a$. It satisfies

| Quantity | Exact value |
|---|---:|
| Number of distinct moves | $122$ |
| Maximum length | $\max(240,200n-18)$ |
| Sum of lengths | $600n+11571$ |
| Minimum DFA states for the winning language | $`41+200n\,2^n`$ |

Each block of 200 heap sizes computes one step of a serial binary
counter. Ordinary legal moves start it from zero. The win bits at
offset 132 in $n$ consecutive blocks give all the digits of the
current value. Thus a DFA must distinguish $2^n$ prefixes already.
The exact transient and period give the sharp state count. Since
both length measures grow linearly, either proposed polynomial
eventually falls below the required number of states.

[seed.md](seed.md) gives a second proof on two letters following the
scout. It implements the prescribed seed of Miklós and Post by suffix
moves and proves the required period lower bound, including the
cyclic boundary and minimality arguments.

## Priority

The [prior-work report](PRIOR.md) records the search and the
implications for this question. A [September 2026 manuscript with
Lean sources](https://github.com/karthiksrikumar/Exponential-Periods-in-Finite-Subtraction-Games/tree/5aff770bff04ac742df31e17f5fda0deecbfac04)
already gives a fixed 26-move family with exponential ordinary
periods. Results by [Liang](https://zenodo.org/records/24786705)
and [QingCaiA](https://zenodo.org/records/25124839) also suffice.
[Zixuan He's DataCite description](https://api.datacite.org/dois/10.5281/zenodo.25026943)
addresses Problem 2.1 directly with a valid binary construction.
The associated Zenodo endpoints returned HTTP 410. There is no
claim of novelty here.

## Reproduction

Run from this directory. The verification needs no network, search
run, third-party proof package or installation in the project tree.

```bash
python3 check_layout.py
python3 check_seed.py
python3 mutation_test.py
export FC=~/lean/formal-conjectures
./lean/check
./lean/mutate
```

* Python 3 with the standard library suffices. Each standalone checker
  optionally takes a path to the certificate instead of its default
  [layout](certificates/layout.json) or [seed](certificates/seed.json).
  The layout checker enumerates residues, tests the gate truth tables
  and checks the affine lengths. The seed example checks cyclic words
  and literal binary play independently. The mutation test runs the
  checkers as subprocesses and requires six targeted rejections.
* The Lean runner uses the installed 4.33.1 toolchain and prebuilt
  dependencies in the specified FC checkout. It pins Lean to CPUs
  0–2 on this Linux host and uses two Lean threads. The check builds
  each source file in order. The separate negative test alters a
  short move in a temporary copy and requires the kernel computation
  to fail. The expected rejection messages are part of a passing test.
* See [the statement and proof entry points](lean/Result.lean),
  [faithfulness mapping](lean/faithfulness.md) and
  [verification transcript](lean/verification.txt). The principal
  theorems are `Subtraction.exactSize` and `Subtraction.counterexamples`.
  The reported dependencies are only `propext`, `Classical.choice`
  and `Quot.sound`.
* Optional provenance only. `python3 layout_search.py` runs the
  original randomized layout search with its fixed seed.
  `python3 make_seed.py` regenerates the small example file.
  Neither checker imports either producer. The scout files are
  unmodified leads. No numerical result from the scout is assumed.

## Trust and scope

**High confidence.** The paper proof and kernel-checked theorem
cover both questions and every positive family index. The exact
count concerns the displayed family. It is not an assertion of
optimality over all subtraction sets of a given length. There is no
outstanding proof condition for the two negative answers. The
separate seed proof is on paper, with a finite example checked in
Python. The historical search is nonexhaustive, and other authors'
proof packages were inspected selectively and not rebuilt.
