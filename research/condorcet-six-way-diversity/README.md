# Six-way Condorcet diversity on eight and nine alternatives

> **Checking status (20 December 2026):** solved and self-checked by one AI agent (OpenAI GPT, via Codex), attacked by an independent AI referee from a different vendor (Anthropic Claude) that wrote its own search, and audited for prior work on the web. Not checked by any human.
>
> **Second-machine check (20 December 2026): CONFIRMED by replay, computer-assisted.** On our second machine, `check.sh` passes, including its corruption tests. The Opus referee's independent search was re-run from source: all 28 counts match `cert/counts.txt`, and the six-point table is byte-identical. The upper bounds (none at threshold 42 on 8 alternatives, none at 40 on 9) and the four witness domains (minimum projections 45, 42, 41, 39 for n = 6, 7, 8, 9) re-verify. This is a replay of the existing programs on a second machine, not a new independent search. Lean and prior work were not re-checked there.


**Verdict — settled by a computer-assisted proof.** The largest possible minimum number of distinct rankings across all six-alternative restrictions of a Condorcet domain is **41 on eight alternatives** and **39 on nine**. Thus both exclusions in Theorem 5(5–6) hold unconditionally. At nine the stronger exclusion of 40 also holds.

**Prior work and verification (audited 20 December 2026).** Karpov, Markström, Riis and Zhou proved both exclusions conditionally on their Problem 1. The values at six and seven (45 and 42) and the lower bound 41 at eight are already theirs, unconditionally: see Theorem 5(4–6) and its proof, where Fishburn's alternating domain attains 42 at seven and two maximal domains of 219 orders attain 41 at eight. New here are the unconditional upper bounds 41 at eight and 39 at nine, and a nine-alternative domain attaining 39. The table below recomputes the rest. We found no earlier unconditional proof or claim of these bounds. An independent [Opus referee](audit-opus/AUDIT.md) reproduced all 28 search counts with its own search code, matched the six-point table byte for byte, confirmed the witnesses with its own Condorcet checker, and recovered the known values M₄(4) = 9, M₅(5) = 20 and M₆(6) = 45. Computer-assisted; the finite upper bounds are not fully kernel-checked. No human mathematician has checked it. A second AI reader (Claude) checked the page again on 23 December 2026: it recomputed the upper bounds with its own program, which glues each system from two one-name deletions, and rebuilt the source's domains with minima 45, 42 and 41. Its corrections are included.

## Exact target

Karpov, Markström, Riis and Zhou, [*Local Diversity of Condorcet Domains*, arXiv:2401.11912v1, Theorem 5, p. 8](https://arxiv.org/pdf/2401.11912#page=8). Here are the exact exclusion sentences with the shared opening quoted once. Both begin “If problem 1 has an affirmative answer,” and continue as follows.

| Part | Referent | Exact continuation |
|---|---|---|
| 5 | $(6,42)$-abundant domains | “they do not exist for $n ≥ 8$.” |
| 6 | $(6,41)$-abundant domains | “they do not exist for $n ≥ 9$.” |

Here domains are Condorcet domains as in §2, and $(6,s)$-abundance requires at least $s$ different orders in **every** six-set projection. The theorem below removes the shared opening. Problem 1, concerning discordant maximal domains, remains outside the result.

## What is proved

For $n\ge 6$, let $M_6(n)$ be the maximum, over all Condorcet domains on $n$ names, of the smallest cardinality of a six-set projection. Rankings are strict, and all odd electorates are allowed.

| $n$ | $M_6(n)$ | Orders in the explicit witness | First impossible threshold |
|---:|---:|---:|---:|
| 6 | 45 | [45](cert/orders6.txt) | 46 |
| 7 | 42 | [96](cert/orders7.txt) | 43 |
| 8 | **41** | [211](cert/orders8.txt) | **42** |
| 9 | **39** | [486](cert/orders9.txt) | **40** |

Each threshold in the last column stays impossible on larger ground sets by restriction. Equivalently, for $n\ge 6$, threshold 42 is attainable exactly for $n=6,7$, and each of 41 and 40 exactly for $n=6,7,8$.

The [proof](proof.md) enlarges each projected domain to all permutations obeying a shared choice of triple bans. Even this relaxation has no solutions at the excluded thresholds. It covers nonmaximal restrictions. For existence the ranking files are checked directly. No exact value for $n>9$, classification of extremizers, or solution to the maximum **total size** problem at nine is asserted. A later page treats [ten and more names](../condorcet-six-name-diversity-ten/README.md).

## Trust level and files

* **Upper bounds.** Two separately written exhaustive computations agree. [search.cpp](search.cpp) joins all one-name deletions. [check_upper.cpp](check_upper.cpp) reconstructs the six-point table independently and tracks all six-sets directly. The latter can be audited and run without the generator. The [scored six-point relation](cert/six.txt) lists one 20-digit word and its score per line in lexicographic order, with digit meanings and triple order given in the proof. [counts.txt](cert/counts.txt) gives $n$, threshold and cumulative number of compatible labelled assignments for thresholds 39–45. The same domain may permit several rule assignments.
* **Lower bounds.** [check_lower.py](check_lower.py) checks the ranking files for forbidden cycles and exact projection histograms without using the rule search. Lean also proves the four existence claims from explicit rankings.
* **Formal scope.** Lean 4.33.1 checks the general majority argument, normalization, projection and permutation-count reduction, and the positive cases. Its final optimality theorems take the finite emptiness statements as explicit premises. The C++ enumeration supplies those premises outside Lean. This is the remaining trust boundary, including the compilers and execution environment. See [faithfulness.md](lean/faithfulness.md). A direct kernel replay of the full upper search appeared impractical at this scale. No mathematical conjecture or published computational table is assumed.
* **Novelty.** The [fresh search](PRIOR_WORK.md) found no earlier unconditional solution. Citation coverage is incomplete, particularly because of OpenAlex rate limiting. No priority claim is made.

## Reproduction

Run from this directory on Linux with Bash, a C++17 compiler named g++, and Python 3. No network or third-party Python packages are needed. The programs run sequentially in the scripts. Temporary tables and executables go under `work/`.

```bash
bash check.sh
```

This compiles the independent upper checker and runs both checkers on intact certificates, then [five negative tests](mutate.py) on temporary copies. These delete a six-point table row, change a score, report one system instead of zero at $(n,s)=(9,40)$, introduce a cycle while preserving permutation validity, and delete a ranking. Success ends with `PASS mutations`. See [replay log](logs/replay.txt). To run just the positive checks separately, or to repeat the extra sanitizer build, use

```bash
mkdir -p work
export TMPDIR="$PWD/work"
g++ -std=c++17 -O3 -march=native -Wall -Wextra -pedantic check_upper.cpp -o work/check_upper
work/check_upper cert
python3 check_lower.py cert
g++ -O2 -std=c++17 -Wall -Wextra -fsanitize=undefined -fno-sanitize-recover=all -D_GLIBCXX_ASSERTIONS check_upper.cpp -o work/ubsan
work/ubsan cert
```

To rerun the construction and compare all six files byte for byte with the stored certificates, use

```bash
bash regenerate.sh
```

This runs [the search](search.cpp) and [witness construction](witness.py). It needs roughly 400 MB of scratch disk for the intermediate relations. See [generation log](logs/regenerate.txt) and [sanitizer log](logs/ubsan.txt).

For Lean, use the prebuilt Mathlib packages in FC. The first command regenerates the case sources from the ranking files. The second builds local objects and reports dependencies. The third expects a kernel failure on purpose and checks the diagnostic.

```bash
python3 lean/encode.py
export FC=~/lean/formal-conjectures
bash lean/check.sh
bash lean/mutate.sh
```

The [Lean log](logs/lean.txt) ends with `PASS kernel mutation`. The large positive checks use `decide +kernel`. Reported axioms are limited to `propext`, `Classical.choice` and `Quot.sound`.
