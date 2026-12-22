# One-pass sorting with a repetition cap

> **Prior work: this was already solved.** Zixuan He, [*A structural theory of repetition-bounded stack sorting*, Theorem 2](https://worldresearchstate.com/research/papers/WRS-P000403/v/1/paper.pdf#page=4), gives the characterization first. We found it only after completing our own proof. What follows is an **independent proof with a Lean 4 kernel check**, published as a confirmation; we claim no priority. Details: [PRIOR_WORK.md](PRIOR_WORK.md).


**Verdict — proved for every positive integer $`m`$, and already solved in prior work.** For a finite word $`w`$ over any totally ordered alphabet,

```math
s_m(w)\text{ is weakly increasing}
\quad\Longleftrightarrow\quad
w\text{ avoids }231\text{ and }2^{m+1}1 .
```

The patterns are subsequences with gaps allowed. The second means $m+1$
copies of the same value followed by a strictly smaller value. Both
patterns are minimal. For $m=1$ this gives $231,221$, and for unlimited
capacity only $231$ remains.

## Exact question

Fayzan Khan, [*Stack Sorting on Words with Bounded-Repetition*, arXiv:2609.05681v1, §9, item 5, p. 19](https://arxiv.org/pdf/2609.05681v1#page=19).
The quotation supplied in SHORTLIST §6 (scout notes, not included) agrees with the PDF.

> Determine whether the recursive description of Corollary 7.7 can be reformulated as an $m$-parameterized pattern avoidance condition analogous to the boundary 231 and 231/221 characterizations of Defant and Kravitz [7].

**Prior solution.** Zixuan He, [*A structural theory of repetition-bounded stack sorting*, Theorem 2, p. 4](https://worldresearchstate.com/research/papers/WRS-P000403/v/1/paper.pdf#page=4),
[dated 30 November 2026](https://worldresearchstate.com/research/papers/WRS-P000403/v/1/record.json),
states and proves this result under the same machine rules. I checked
the relevant proof. The [prior-work log](PRIOR_WORK.md) describes the
citation search, the archived copy and access limitations. No novelty
claim is made.

## Proof and trust

**High confidence.** The [complete paper proof](proof.md) and the
[Lean proof](lean/StackWords.lean) establish the characterization directly
from Definition 2.1. The key observation is that an already emitted
value either began an earlier rise or occurred more than $m$ times,
and both circumstances force emission. Appending a smaller letter then
creates exactly the corresponding forbidden pattern.

- Lean 4.33.1 checked `StackWords.one_pass_iff` for arbitrary linearly ordered alphabets and all positive capacities. It also checked `emitted_iff`, `minimal_iff`, `last_max_iff`, `tortoise_iff` and `hare_iff`. All six dependency reports contain only `propext`, `Classical.choice` and `Quot.sound`.
- [Faithfulness](lean/faithfulness.md) maps the definitions and states the formalization boundaries. Lean uses a split at the last maximum and the paper's finite representative $m>|w|$ for the hare. The grouping into the exact block indices of Corollary 7.7 and the agreement with uncapped operation are justified in [proof.md](proof.md).
- The general result is independent of the finite experiment. Its trust assumptions are Lean's kernel and libraries, the three stated axioms and the correspondence of the definitions to the paper. I know of no gap in the stated characterization. No claim is made here about the other questions in §9.

## Replay

Run from this directory on the supplied Linux environment with Python 3,
Bash, `taskset`, Lean and the prebuilt Mathlib under `FC`. The scripts
use at most four CPU cores and put temporary files under this directory.

```sh
export FC=~/lean/formal-conjectures
./verify.sh
```

The combined run checks Lean from source, tests rejection of an off-by-one
theorem, checks both finite certificates and tests four corruptions. To
run the components separately, use the following commands. The first
command shows the unfiltered Lean output. The last command also checks
the unmodified certificates before mutating copies.

```sh
lean/run-lean.sh -DwarningAsError=true StackWords.lean
python3 lean/check.py
python3 checks/checker.py certificates
python3 checks/mutation_test.py
```

The saved finite checks cover every word up to increasing relabelling
of length $0\le n\le7$ at $1\le m\le n+1$. The checker accepted
**414,810 word/capacity pairs**. It rejected a flipped decision, a
permuted pass output, a missing word and a wrong total. The Lean test
changed the pattern parameter from $m$ to $m+1$ in the main statement,
keeping the original proof. Lean rejected it with a type mismatch.

## Finite certificates and independence

- [counts.tsv](certificates/counts.tsv) gives the number of packed words and the sortable count for each $(n,m)$. [passes.tsv.gz](certificates/passes.tsv.gz) is a gzipped ASCII table, one row per word in length then lexicographic order. A row consists of the word, a string of $n+1$ sortability bits, then $n+1$ output words, separated by tabs. Capacities increase from one. A dash denotes the empty word.
- [generate.py](checks/generate.py) filters Cartesian products for words using precisely ranks $1,\ldots,k$. It splits at every maximum, computes outputs by the maximum-block formula with empty gaps allowed, and computes decisions recursively.
- The standalone [checker.py](checks/checker.py) imports only Python standard-library modules. It generates ranks by appending an old value or inserting a new rank. This is exhaustive and unique since deleting the last letter and closing a rank gap if necessary inverts the construction. Replacing letters by their increasing ranks preserves every comparison, equality and stack operation.
- The checker replays the literal stack with top-run counting and retries. It checks output, conservation, sortedness, both patterns via combinations of positions, every decision bit, all totals and exact table coverage. The [mutation test](checks/mutation_test.py) invokes the checker in a separate process and requires a specific rejection reason. Neither file imports the generator or scout. The bounded tables are outside Lean. No bounded computation is used in the Lean proofs.

Optional regeneration and comparison, keeping the original files intact,
uses the following commands. Comparing decompressed content avoids
dependence on gzip metadata.

```sh
set -eu
work=$(mktemp -d ./replay.XXXXXXXX)
taskset -c 0 python3 checks/generate.py "$work"
taskset -c 0 python3 checks/checker.py "$work"
cmp certificates/counts.tsv "$work/counts.tsv"
cmp <(gzip -dc certificates/passes.tsv.gz) <(gzip -dc "$work/passes.tsv.gz")
rm "$work/counts.tsv" "$work/passes.tsv.gz"
rmdir "$work"
```

See [NOTES.md](NOTES.md) for the work log. Replaying the mathematical
checks requires no web access.
