# The four-cube has super edge-magic deficiency 3

> **Checking status (20 December 2026):** solved and self-checked by one AI agent (OpenAI GPT, via Codex), attacked by an independent AI referee from a different vendor (Anthropic Claude) that wrote its own code, audited for prior work on the web, and re-checked on a second machine by a separate AI session. Not checked by any human.
>
> **Second-machine check (20 December 2026):** **CONFIRMED.** Independent code checks the labelling (edge labels 20–51, isolates 7, 10, 17). An independent search rules out 16, 17 and 18 labels for every block start. The proof was read through. A clean Lean rebuild passes (deficiency_eq_three, standard axioms), and the definitions match the statement. Prior work was not re-audited there.

**Prior work and verification (20 December 2026).** Ichishima and Oshima already prove the lower bound 3 (their Problem 5 asks for the exact value). **New here: a labelling attaining 3**, which settles μ_s(Q₄) = 3. An independent [Opus referee](audit-opus/AUDIT.md) checked the labelling under the full definition (vertex labels 1–19, edge labels 20–51, valence 55). It re-derived the impossibility of 0, 1 and 2 isolated vertices by counting and by its own exhaustive search, which does find witnesses at 3, so it is not vacuous. Gallian's survey was not separately checked for priority. Unpublished.

**DONE.** The least number of isolated vertices that makes $Q_4$ super
edge-magic is **3**. The proof gives a labeling of valence 55 and
excludes every smaller number of isolates.

## Statement and scope

Rikio Ichishima and Akito Oshima, *On the Super Edge-Magic Deficiency
and α-Valuations of Graphs*, J. Indones. Math. Soc., Special Edition
(2011), 59–69, [Problem 5, p. 68](https://media.neliti.com/media/publications/92563-EN-on-the-super-edge-magic-deficiency-and-a.pdf#page=10)
([DOI](https://doi.org/10.22342/jims.0.0.19.59-69)). Only the mathematical
typesetting has been normalized in this quotation.

> Problem 5. For every integer $n\ge 4$, determine the exact value of $\mu_s(Q_n)$.

This settles precisely **$`n=4`$**, the target in item 4 (unpublished note).
I use the standard four-fold Cartesian product of $`K_2`$, consistent with
the order, size and degree in the paper. The recursive formula on p. 68
appears to have a subscript typo. The cited source is a journal paper.
I found no corresponding arXiv version.

## Evidence and trust

**Trust level — kernel-checked proof, with an independent finite check
and a short hand proof.** There is no remaining mathematical gap for
the stated case.

* [The proof](proof.md) can be checked by hand. Number the cube vertices
  from 0 to 15 in binary order and use the following labels in that order.

  ```text
  1 3 6 5 12 2 14 4 15 9 16 18 13 8 19 11
  ```

  The isolates receive 7, 10 and 17. The 32 endpoint sums run from 4
  through 35, so subtract each from 55 for the edge labels. With at most
  two isolates, reflection if necessary forces sums 3 through 7. These
  require five neighbors at a vertex of degree four.
* [Lean 4.33.1 proof](lean/Q4.lean) — the kernel checks
  `Q4.deficiency_eq_three : IsLeast {d : ℕ | Q4.Super d} 3`. This covers
  both bounds under the full labeling definition. The only reported
  axioms are `propext`, `Classical.choice` and `Quot.sound`. See the
  [definition mapping](lean/faithfulness.md). The proof imports Mathlib
  and uses `decide +kernel` for the finite checks.
* [Independent Python checker](check.py) — rebuilds the graph by repeated
  Cartesian products, verifies the full bijection and every magic
  equation, and separately checks the lower bound by small exhaustive
  tests on label pairs. It uses neither a solver nor Lean. The Lean
  proof instead constructs edges by inserting a bit and proves the
  lower bound by induction. No search completeness assumption is used.

The supplied shortlist already gave the vertex labels and lower-bound
idea. I used them as leads and verified both. The paper already implies
$3\le\mu_s(Q_4)\le12$. The matching upper bound is the improvement.
The [prior-work recheck](PRIOR-WORK.md) found no earlier public settlement.
Priority is uncertain. No higher-dimensional case is claimed.

## Reproduction

Run from this directory with Python 3.10 or newer, Bash, taskset, a
user systemd session and the requested prebuilt formal-conjectures
environment. The complete offline check is

```bash
FC=~/lean/formal-conjectures ./check-all.sh
```

It runs under a 6 GB systemd memory limit on CPUs 0–3. The component
commands, for separate runs, are

```bash
python3 check.py q4.json
python3 mutate.py
export FC=~/lean/formal-conjectures
systemd-run --user --scope -q -p MemoryMax=6G taskset -c 0-3 lean/check.sh
systemd-run --user --scope -q -p MemoryMax=6G taskset -c 0-3 python3 lean/test.py
```

The Python checks require only the standard library. [mutate.py](mutate.py)
runs a positive control and expects nine specific rejections, including
permutation-preserving swaps, a deleted case and two false exclusions.
[lean/test.py](lean/test.py) reruns the Lean proof, checks the printed
dependencies and requires Lean to reject the edge permutation after
swapping two vertex labels in memory. Expected rejections count as a
successful test. All commands above should exit with status zero.

## Reading the certificate

In [q4.json](q4.json), the four edge rows have bit weights 1, 2, 4 and 8.
Within each row the smaller endpoint increases. The remaining fields
give the cube labels, isolate labels, common valence and exclusions.

Each exclusion is a tuple $(p,s,L,H)$. The checker computes all possible
orders $p=16,17,18$ and starts $s$ for which every integer in
$[s,s+31]$ is individually a sum of two distinct labels in $[1,p]$.
Each surviving case must have exactly one row. The checker validates
$[L,H]\subseteq[s,s+31]$ and forms **all** choices of one unordered
pair per sum in that five-sum window. If a labeling existed, its chosen
pairs would form a triangle-free graph of maximum degree at most four,
because injective relabeling and edge deletion preserve these properties.
Every choice violates at least one. The checker treats the two ends
separately and does not need reflection.

[Work log](NOTES.md) · [Conjectures](CONJECTURES.md) · [Assessment](ESCALATION.md)
