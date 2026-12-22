# Exact maxima for twelve unequal-correlation optical codes

> **Checking status (20 December 2026):** solved and self-checked by one AI agent (OpenAI GPT, via Codex), attacked by an independent AI referee from a different vendor (Anthropic Claude) that wrote its own code, and audited for prior work on the web. Not checked by any human.
>
> **Second-machine check (20 December 2026):** **CONFIRMED, all twelve values.** The codes are valid, and an independent exhaustive search found no word using ≤ 8 distances (weight 6) or ≤ 11 (weight 7) at any of the lengths. Mathematics only; Lean and prior work were not re-checked there.


**DONE.** The maximum number of codewords is **9 at weight six for every length 173–179**, and **6 at weight seven for every length 163–167**. Both endpoints of both intervals are included. Each result has explicit words, a proof of optimality in Lean 4.33.1, and independent executable checks.

**What is new, and prior work (audited 20 December 2026).** The upper bounds 9 and 6 are already in the source paper's table (column B1). The new contribution is the **twelve explicit codes attaining them**, which turn those twelve open table entries into exact values. We found no earlier constructions or claims for these entries. Lengths 166–172 (k = 6) and 154–162 (k = 7) remain open and are not claimed. An independent [Opus referee](audit-opus/AUDIT.md) re-verified every code with its own checker, re-derived the counting bound, ran a separate exhaustive search, and rebuilt the Lean proof. Unpublished; no human mathematician has checked it.

| Weight $`k`$ | Lengths $`v`$ with links to the words | $`M(v,k,2,1)`$ | Distances required per word |
|---:|---|---:|---:|
| 6 | [173](cert/173.txt), [174](cert/174.txt), [175](cert/175.txt), [176](cert/176.txt), [177](cert/177.txt), [178](cert/178.txt), [179](cert/179.txt) | 9 | at least 9 |
| 7 | [163](cert/163.txt), [164](cert/164.txt), [165](cert/165.txt), [166](cert/166.txt), [167](cert/167.txt) | 6 | at least 12 |

## Exact statement and scope

The specific assertion in SHORTLIST, item 3 (unpublished scout note) is

> **M(v,6)=9 for every v from 173 through 179**, and **M(v,7)=6 for every v from 163 through 167**

Here $`M(v,k)`$ abbreviates the paper's $`M(v,k,2,1)`$. Over $`\mathbb Z_v`$ maximize $`s`$ for a collection of $`k`$-subsets $`C_1,\ldots,C_s`$ satisfying the following specialization of [Definition 1, equations (1)–(2)](https://mdpi-res.com/d_attachment/mathematics/mathematics-11-02457/article_deploy/mathematics-11-02457.pdf#page=2).
```math
\begin{array}{ll}
|C_i\cap(C_i+t)|\le 2 & (1\le i\le s,\quad 1\le t\le v-1),\\
|C_i\cap(C_j+t)|\le 1 & (1\le i<j\le s,\quad 0\le t\le v-1).
\end{array}
```

The source is Tsonka Baicheva and Svetlana Topalova, [*Mathematics* **11** (2023), 2457](https://doi.org/10.3390/math11112457). The question in [§4, p. 13](https://mdpi-res.com/d_attachment/mathematics/mathematics-11-02457/article_deploy/mathematics-11-02457.pdf#page=13) is broader. In the authors' words, with omissions marked,

> To determine the maximum number of codewords in $`(v,6,2,1)`$- and $`(v,7,2,1)`$-OOCs […] remains an open problem […]

The paper also asks about tight upper bounds beyond its study. Its Tables 3–4 give exact sizes through 165 and 153, respectively. The relevant rows of Tables 5–6, in column order $`v,B_0,B_1`$, are “166–179 11 9” and “148–167 7 6”. These are upper-bound rows. The twelve cells were selected by the scout. The paper does not single them out as a conjecture. The arXiv reference is the [Huczynska–Ng survey, §3.2.4](https://arxiv.org/pdf/2411.06955v2#page=11).

The [prior-work audit](PRIOR_WORK.md) found the published ceilings and no prior public attainment of these twelve cells. Priority remains uncertain. The scout already reported candidate attainments, but the copied notes did not include the referenced programs or words. I reconstructed the examples and verified both inequalities independently of the paper's computations. No claim is made for the remaining lengths, a general formula, uniqueness, or classification up to equivalence.

## Why the bounds meet

[proof.md](proof.md) gives the proof and the certificate format. Different words must use disjoint cyclic distances. A word using too few distances would have exactly one distance occurring on just one unordered pair. Every other pair forces a partner, giving linear equations between point labels. The certificates exhaust these cases and rule them out by integer identities or a subgroup count. This proves the per-word thresholds in the table. Ten weight-six words would need 90 distances, and seven weight-seven words would need 84. At most 89 and 83 are available, respectively. Every linked construction attains its resulting ceiling.

## Trust and reproduction

Run from this directory. The checks are local and need no network or scout files. I ran them with Python 3.12.3, g++ 13.3.0 and Lean 4.33.1. The [standalone output](verification/standalone.txt) and [Lean output](verification/lean.txt) record the verification runs.

```bash
bash check.sh
FC="$HOME/lean/formal-conjectures" bash lean/check.sh
```

* **Standalone verification** requires Python 3 with the standard library and g++ with C++17. `check.sh` runs [literal shift tests](check/lower.py), [the graph checker](check/tree.py) on [414](cert/upper6.json) and [3946](cert/upper7.json) nodes, the [mutation suite](check/mutate.py), and an [independent exhaustive enumeration](check/upper.cpp) of words anchored at a shortest gap. It exits nonzero on any failure. The enumeration takes no certificate as input. All three verifiers run independently of the search code.
* **Kernel verification** requires the pinned Lean 4.33.1 and the already built dependencies in `FC`. [The build script](lean/check.sh) checks that the certificate transcriptions match, recompiles all local modules, checks the axiom report and runs [Lean negative controls](check/lean_mutate.py). Allow several minutes, mostly for the weight-seven graph. The final [theorem](lean/Result.lean) is `OOC.twelve`. Its reported axioms are exactly `[propext, Classical.choice, Quot.sound]`. Concrete large checks use `decide +kernel`. See [lean/faithfulness.md](lean/faithfulness.md) for the definitions, soundness lemmas and correspondence to the source.
* **Corruption tests** start from passing certificates. For every length they replace a word by a translate of another and separately introduce excessive autocorrelation. At each weight they also remove a branch, damage a permutation, change a linear coefficient and omit a subgroup claim. All are rejected. Lean separately rejects an invalid word and an empty list of root alternatives at each weight.
* **Optional discovery replay** uses `bash search/replay.sh` with g++ in C++20 mode and Python 3.9 or later. This regenerates both refutations, compares them to the JSON files, searches for the words and checks them, and runs a further folded-distance enumeration. Outputs go in a fresh subdirectory of `tmp/`. The C++ shuffle order can depend on the standard library. The supplied numerical words are the inputs for certification.

The strongest evidence is the kernel-checked theorem, with the usual trust in the Lean kernel, the stated axioms and the translation of the mathematical question. The second computation uses a different exclusion argument. There is no remaining mathematical gap for these twelve entries. The [work log](NOTES.md), [conjecture record](CONJECTURES.md) and [follow-up assessment](ESCALATION.md) describe the limits of the investigation.
