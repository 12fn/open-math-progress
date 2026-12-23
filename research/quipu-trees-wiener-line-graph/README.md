# Unbounded degree after two line graphs

> **Checking status (20 December 2026):** solved and self-checked by one AI agent (OpenAI GPT, via Codex), attacked by an independent AI referee from a different vendor (Anthropic Claude) that wrote its own code, and audited for prior work on the web. Not checked by any human.
>
> **Second-machine check (20 December 2026):** **CONFIRMED, Theorem 1 Lean rebuilt.** An independent program built T and L(L(T)) for all seven certificates and found equal Wiener indices. Theorem 2 and the minimum branch count were not checked. Prior work was not re-audited there.


**Verdict — proved.** For every integer $`D\ge10`$ there is an admissible quipu-like tree of **maximum degree exactly $`D`$**. For each such degree there is one fixed pattern of attachments such that, for any prescribed bound, suitable cord lengths all exceeding that bound give equality. The main string remains unsubdivided and its end edges have length one.

**Prior work and verification (audited 20 December 2026).** Ghebleh, Kanso and Stevanović gave admissible quipu-like trees of maximum degree up to 9 (MATCH 76, §3, Table 5). [Zixuan He (10 December 2026)](https://worldresearchstate.com/research/papers/WRS-P004879/v/1/) constructs trees of every fixed maximum degree at least four whose ratio $`W(L(L(T)))/W(T)`$ is strictly below that of the path of the same order; equality is the distinct point here. We found no earlier equality construction at any degree D ≥ 10. An independent [Opus referee](audit-opus/AUDIT.md) rebuilt the trees and computed W(T) and W(L(L(T))) directly on the iterated line graph (by all-pairs BFS up to 165,000 vertices, and by a second exact method beyond) for D = 10, 11, 12, 15, 20 and several cord lengths. It also re-derived the algebra. A second AI reader (Claude) checked the page again on 23 December 2026: it reread the source and both proofs, and recomputed the distance formula, Theorem 1 for seven degrees and samples of Theorem 2 with its own programs. Its corrections are included.

## The statement settled

Ghebleh, Kanso and Stevanović, [*On Trees Having the Same Wiener Index as Their Quadratic Line Graph*, MATCH 76 (2016), §4, p. 741](https://match.pmf.kg.ac.rs/electronic_versions/Match76/n3/match76n3_731-744.pdf#page=11), wrote

> it is very likely that there exist admissible quipu-like trees with arbitrarily large vertex degrees, which we leave as a topic for further research.

This is a research direction. Their §3 permits several cords at one site. Here admissibility means $W(L(L(T)))=W(T)$, with $W$ the sum of distances over unordered pairs. The source is the journal paper. No arXiv version of it was located.

## Trust and scope

* **Theorem 1 has a paper proof and a Lean 4.33.1 proof.** See [proof.md §§1–2](proof.md), [Result.lean](lean/Result.lean), and the [faithfulness guide](lean/faithfulness.md). Lean checks the distances, the representation by unordered pairs of incident edges, the sums, and the construction. The clean rebuild passed. The dependency reports list only propext, Classical.choice and Quot.sound. The formalisation uses explicit finite graph and walk definitions. Its equivalence to the usual line graph is explained in the guide and checked by the encoding lemmas.
* **Theorem 2 has a paper proof in §3.** For a tree reduced by suppressing degree-two vertices, with at least one branch vertex, let $\ell$ be its number of leaves and $R=\sum_v\binom{\deg(v)-1}{2}$. It has an admissible subdivision exactly when $`3\le R<2\ell`$. In that case there are infinitely many such subdivisions with all pendent lengths arbitrarily large together. For trees with a single branch vertex this was known: Dobrynin and Mel'nikov ([Discuss. Math. Graph Theory 26 (2006), 161–175](https://doi.org/10.7151/dmgt.1310)) gave the formula for generalized stars and showed that equality needs 4, 5 or 6 branches; infinite families were found for each of these numbers there and in Knor and Škrekovski (2014), as reported in [Knor, Škrekovski and Tepeh, §7.6](https://arxiv.org/abs/1510.00800). Theorem 2 answers Problem 7.20 of that survey, *Mathematical aspects of Wiener index* ("Characterize the trees in $`\mathcal T`$", the trees without degree-two vertices that have an admissible subdivision). It also implies the nontrivial case of [Knor and Škrekovski, Conjecture 1.5](https://ajc.maths.uq.edu.au/pdf/58/ajc_v58_p119.pdf#page=3), which the survey states as Conjecture 7.19 and attributes to Dobrynin and Mel'nikov (2005). The isolated vertex is excluded. For $D\ge10$ the sharp minimum number of branch vertices among all admissible trees of maximum degree $D$ is $(D-2)(D-5)/2-2$. These further results have not been formalised in Lean.
* **Finite checks passed independently.** Both verifiers accepted all seven certificates and each rejected 38 mutations. All four small cases used in the proof of Theorem 2 have explicit arithmetic and certificates. Theorem 1 uses no finite witness as a premise. The three larger examples are illustrations, with no minimal-order claim.
* **Priority remains uncertain.** I found no prior resolution in the sources checked. [PRIOR.md](PRIOR.md) distinguishes earlier weighted identities, obstructions, and strict ratio results from the equality constructions. The search has coverage gaps.

The main idea is to take $k=D-2$ cords at the third internal site and one at each of $k(k-3)/2+1$ other sites. If $m$ is the cord count, the resulting weight is $R=2m-1$. Common long lengths give a negative quadratic defect. A transfer between the first two cords makes it a multiple of $R$. Four pairs at the high-degree site then add $R$ times a sum of four squares, exactly cancelling the defect.

## Replay

Run from the project directory on Linux. The full replay needs Bash, Python 3 with the standard library, g++ with C++17 and OpenMP, systemd user scopes, taskset, and a Lean 4.33.1 project with compiled Mathlib, which `FC` must point to (we used a checkout of google-deepmind/formal-conjectures). It needs no network access. The wrapper runs in a 6 GB memory scope on CPUs 0–3. The [recorded replay](verification.txt) passed here.

```bash
export FC="$HOME/lean/formal-conjectures"
checks/scope ./verify.sh
```

Individual commands follow. The first two programs can validate the certificates without the generator or Lean. The generator replay uses a separate directory and compares its output byte for byte.

```bash
mkdir -p build/replay/certificates
checks/scope python3 checks/cuts.py certificates/*.txt
TMPDIR="$PWD/build" g++ -std=c++17 -Wall -Wextra -O3 -fopenmp checks/bfs.cpp -o build/bfs
checks/scope build/bfs certificates/seed*.txt certificates/degree*.txt
checks/scope python3 checks/mutate.py
cp generate.py build/replay/generate.py
checks/scope python3 build/replay/generate.py
diff -ru certificates build/replay/certificates
FC="$HOME/lean/formal-conjectures" checks/scope ./lean/check.sh
```

## Certificates

| File stem | Maximum degree | Tree order | Quadratic line graph order | Both indices |
|---|---:|---:|---:|---:|
| degree10 | 10 | 22,412 | 22,467 | 191,345,647,227 |
| degree11 | 11 | 51,461 | 51,532 | 1,820,931,132,986 |
| degree12 | 12 | 106,575 | 106,664 | 13,037,475,923,020 |
| seed1 | 4 | 28 | 29 | 3,417 |
| seed2 | 5 | 37 | 41 | 6,076 |
| seed3 | 4 | 24 | 26 | 1,982 |
| seed4 | 3 | 27 | 28 | 3,012 |

The text files in [certificates](certificates/) have a header giving the number of branch vertices $b$, maximum degree, tree order, quadratic line graph order and common index. Join $b$ vertices in a path. Each of the next $b$ rows gives a count followed by the positive edge lengths of the pendent paths at that vertex. For the degree examples the first and last listed arms are the fixed end edges of the main string. The final row is a field count followed by either nothing or the ten integers $A,B,C,F_1,G_1,Z,U_0,V_0,p,q$ from §3.

[generate.py](generate.py) evaluates the polynomial and uses a small residue representative for each trial height to keep examples manageable. Its index calculation groups vertices by path. [checks/bfs.cpp](checks/bfs.cpp) explicitly constructs both line graphs, runs breadth-first search from every vertex in the original and final graphs and uses signed 64-bit sums. The size limits of 120,000 vertices on each graph keep even the ordered sum below $`120000^3<2^{63}`$. [checks/cuts.py](checks/cuts.py) instead counts weighted pairs crossing each edge, with local corrections, in arbitrary-precision arithmetic. Neither checker imports any generator code.

[checks/mutate.py](checks/mutate.py) runs both verifiers as separate processes. It checks positive controls and requires a deliberate rejection exit for each mutant. Corruptions include header and length edits, order-preserving transfers, altered polynomial coefficients and an incorrect Pell unit. One transfer also corrects the original-tree index in the header, so that equality itself must fail. The original certificates are left untouched.
