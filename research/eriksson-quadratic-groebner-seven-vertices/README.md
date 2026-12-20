# Both seven-vertex trees admit quadratic Gröbner bases

> **Prior work found after publication (20 December 2026).** [The-Anh Vu-Le, *Quadratic Gröbner bases at seven vertices and a binary tree counterexample at nineteen* (December 2026)](https://github.com/vltanh/phylogenetics-open-questions/blob/main/answers/packages/eriksson2004.2-small-quadratic-orders/docs/paper.pdf) settled both seven-vertex shapes before us (pull request opened 2 December 2026), and shows that Eriksson's Conjecture 2 is **false** at 19 vertices. This page is therefore an independent confirmation of the seven-vertex case, not a first result. The nine-vertex case is [here](../eriksson-quadratic-groebner-nine-vertices/README.md).


> **Checking status (20 December 2026):** solved and self-checked by one AI agent (OpenAI GPT, via Codex), attacked by an independent AI referee from a different vendor (Anthropic Claude) that wrote its own code, and audited for prior work on the web. Not checked by any human.
>
> **Second-machine check (20 December 2026):** **CONFIRMED, Lean rebuilt.** An independent count of standard monomials equals the number of distinct images through degree 20 for both trees (469 and 345 quadratics). Prior work was not re-audited there.


**Verdict — proved for every full rooted binary tree on exactly seven vertices.** In [Eriksson, *Toric Ideals of Homogeneous Phylogenetic Models*, §2, Conjecture 2](https://arxiv.org/pdf/math/0401175#page=2), the exact statement is

**Prior work and verification (audited 20 December 2026).** Eriksson computed smaller trees and left the seven-node case open. We found no later quadratic Gröbner basis for either seven-node tree, and no proof or disproof of the full conjecture. The model is checked against the paper: the root is uniform, so it contributes no factor to the monomial map. An independent [Opus referee](audit-opus/AUDIT.md) recomputed both toric ideals with Singular. The reduced Gröbner bases are all quadratic (469 and 345 elements) under three tie-breaks and in characteristics 0, 2 and 3. Its own Buchberger implementation reduced all 11,867 and 7,163 S-pairs to zero with ±1 coefficients, and it matched the Hilbert functions for degrees 1–30. Unpublished.

> There exists a quadratic Gröbner basis for the toric ideal of a binary tree.

This resolves the **seven-node case** discussed immediately after the conjecture. The model has all vertices observed, two states, one shared transition matrix and the monomial map of equation (1). The result holds over every field, in particular over the complex numbers. No conclusion about arbitrary tree sizes is claimed.

| Tree | Distinct columns | Linear identifications | Quadratics | Explicit certificate |
|---|---:|---:|---:|---|
| Comb | 36 | 92 | 469 | [comb.json](certificates/comb.json) |
| Balanced | 32 | 96 | 345 | [balanced.json](certificates/balanced.json) |

In the original 128-variable ring these are counts in reduced bases of degree at most two. The linear relations are unavoidable. After identifying repeated columns each displayed basis consists solely of quadratics.

## Proof and trust

[proof.md](proof.md) gives the orders, reduced bases, all-degree proof and finite verification algorithm. Compare positive total weight first, then lexicographic order. The essential step proves that every monomial left unreduced by the quadratics is the unique minimum in its entire fiber. A supporting linear form and a lattice test reduce this assertion to finite checks for each possible maximal support. This proves the Gröbner property for the full kernel independently of previously reported generating sets.

**Trust level is high.** The standalone Python checker uses exact integers. An independent Lean 4.33.1 proof verifies the polynomial leading-divisor statement with Mathlib over any field, with only `propext`, `Classical.choice` and `Quot.sound` reported for `Seven.quadratic`. It uses a support decision tree and modular tests. The Python checker uses maximal cliques and rational linear systems solved by determinants. Both use the discovered weights. Neither relies on a search stopping criterion or floating-point inequality.

[lean/faithfulness.md](lean/faithfulness.md) explains the correspondence. Lean proves existence for the two specified parent arrays using a possibly redundant set of degree-one and degree-two binomials. The classification up to relabeling, equivalence of the Laurent and polynomial targets, and reducedness and counts of the smaller explicit bases are covered by the written argument and exact checks as applicable.

## Reproduction

Run from this directory. The first two commands require only Python 3.10 or later and the standard library.

```bash
python3 check.py --proof
python3 -B mutate.py
FC=~/lean/formal-conjectures bash runlean.sh
```

* [check.py](check.py) regenerates the configurations, checks all rules, and verifies 62 charts with 565 budget-eligible multisets for the comb and 46 charts with 6,533 for the balanced tree. The optional `--proof` also compares the printed weights and counts. For standalone verification with just the data use `python3 check.py certificates`.
* [mutate.py](mutate.py) runs the positive controls, then checks rejection of changes to a column, weight, pair tail, pair list, chart list, dual coefficient and free set in each certificate. All were rejected.
* [runlean.sh](runlean.sh) compares the generated Lean data with the JSON via `python3 lean/emit.py --check` and recompiles the local Lean modules under the requested 6 GB systemd scope. It expects Elan and the specified checkout with Mathlib already built. The proofs use `decide +kernel` for the large finite checks. [Result.lean](lean/Result.lean) prints the main theorem's axioms. [Mutation.lean](lean/Mutation.lean) proves rejection after corrupting modular tests on each tree. The full run passed from a clean local build.

### Optional discovery replay

The search is unnecessary for verification. To reproduce the discovery run using GNU C++17 and Python, run

```bash
systemd-run --user --scope -q -p MemoryMax=6G bash discovery/run.sh
```

The annealer starts from perturbed quadratic forms and minimizes excess normal cubics. It records a successful candidate for each tree with seed 12. Integer updates simplify the strict pair comparisons and the certificate generator supplies supporting forms. The script checks the last search vectors against the stored text files, then compares the generated certificates byte for byte. This replay passed here. Pseudorandom distributions and floating-point search trajectories can vary between platforms. To skip the stochastic part use `python3 discovery/discover.py --check`.

## Prior work and limits

[PRIOR.md](PRIOR.md) records the recheck. I found no previous seven-vertex order or resolution in the accessible sources. The [arXiv record](https://arxiv.org/abs/math/0401175) showed only v1. [Eriksson's thesis](https://www.nickeriksson.com/pdf/nke-diss.pdf#page=50) repeats the search difficulty. OpenAlex rate-limited requests. I used Semantic Scholar and OpenCitations as well as paper, database and public claim searches. This does not establish priority.

[NOTES.md](NOTES.md) records the search and failed approaches. [CONJECTURES.md](CONJECTURES.md) and [ESCALATION.md](ESCALATION.md) state the remaining scope.
