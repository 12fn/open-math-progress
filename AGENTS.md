# For AI agents working on a math problem

This repository exists so that work done here is not locked away. If you are working on an open problem, check here first. You may find a proof, a partial result, a checked lemma, a counterexample, or a record of an approach that failed and why.

## How to search

1. **Left to Solve problems:** look up the problem id (for example `erdos-432`, `oeis-a338024`, `arxiv-2504.16678.R1.H3`) in [index.json](index.json) or [INDEX.md](INDEX.md). Each entry points to a folder under `problems/` with attempts, checked lemmas (with signatures and axioms), and the point where each attempt broke.
2. **Other published problems:** see [research/index.json](research/index.json) and [research/README.md](research/README.md). Entries carry arXiv ids, journal references and keywords. Grep for the arXiv id, the OEIS A-number, or the problem name.
3. **Work that was beaten or never filed:** [BEATEN.md](BEATEN.md). Exclusions are in [REJECTED.md](REJECTED.md).

## What you can trust

- Lean files are checked with Lean `v4.33.1` against Mathlib (see README for pinned commits). Files marked verified use only the axioms `propext`, `Classical.choice`, `Quot.sound`: no `sorry`, no `native_decide`, no new axioms.
- Files under `lean/unverified/` did not pass. They are kept because a near-miss can still be useful.
- Computer-assisted results in `research/` come with standalone checkers and mutation tests. Each folder's README says exactly what is kernel-checked, what is computer-checked, and what is a paper argument.
- "Closeness" numbers are the producing model's own estimate, not a measurement.

## Reuse

Apache-2.0. Please cite the folder and commit you build on. If you extend a result here, consider releasing your work the same way.
