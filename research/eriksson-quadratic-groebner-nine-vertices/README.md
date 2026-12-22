# Eriksson’s Conjecture 2 for nine vertices

> **Checking status (21 December 2026):** solved and self-checked by one AI agent (OpenAI GPT, via Codex), then attacked by an independent AI referee from a different vendor (Anthropic Claude) with its own Singular computations, plus a web prior-work audit. **Re-checked on our other machine** by a separate AI session. It recomputed the three rule sets (1820, 1619, 1693 quadrics), checked all of about 268k overlapping S-pairs exactly against Buchberger's criterion, proved generation in every degree with its own certificates, and rebuilt the Lean proof clean. Not checked by any human.

**Prior work: read this first (20 December 2026).** Eriksson's Conjecture 2 is **false in general**. [The-Anh Vu-Le, *Quadratic Gröbner bases at seven vertices and a binary tree counterexample at nineteen* (December 2026)](https://github.com/vltanh/phylogenetics-open-questions/blob/main/answers/packages/eriksson2004.2-small-quadratic-orders/docs/paper.pdf) gives a 19-vertex full binary tree with no quadratic Gröbner basis, and also settles both seven-vertex shapes, which predates our seven-vertex result. What is new here is only the **nine-vertex case**, a finite extension of the known small cases of a refuted conjecture. We found no earlier result for any of the three nine-vertex shapes.

**Verification.** An independent [Opus referee](audit-opus/AUDIT.md) computed all three toric ideals from scratch in Singular. The bases match our certificates exactly over ℚ and GF(2), and also over GF(3) for one shape. The referee confirmed that the characteristic-free certificate has unit coefficients, and rebuilt the Lean proof (standard axioms only). After the unavoidable linear identifications of repeated columns, the bases are purely quadratic; in the original 512-variable ring they have degree ≤ 2. The seven-vertex copy in `base/` is for the verifier. Unpublished.

**Proved for every full rooted binary tree on nine vertices, over every field.** The [source, §2, Conjecture 2](https://arxiv.org/pdf/math/0401175#page=2) asks for a quadratic Gröbner basis for the toric ideal of a binary tree.

The model is [equation (1)](https://arxiv.org/pdf/math/0401175#page=1). All nine vertices are observed and binary. For each labeling $`u`$, the variable $`p_u`$ maps to the product of the eight parent-to-child transition entries from one common matrix of four indeterminates. The kernel has a **reduced Gröbner basis of degree at most two**. In the 512-variable presentation, repeated transition columns force linear relations. With one variable per distinct column the displayed bases are **purely quadratic**.

| Shape | Distinct columns | Linear | Quadratic | Full reduced basis and weights | Certificate |
|---|---:|---:|---:|---|---|
| Comb | 66 | 446 | 1,820 | [comb.txt](bases/comb.txt) | [comb.json](certificates/comb.json) |
| Fork | 63 | 449 | 1,619 | [fork.txt](bases/fork.txt) | [fork.json](certificates/fork.json) |
| Split | 64 | 448 | 1,693 | [split.txt](bases/split.txt) | [split.json](certificates/split.json) |

## One-command check

Run from this directory with Python 3.10 or later and the standard library.

```bash
python3 -B check.py --proof
```

The command passed. It verifies the shape list, regenerates the columns, checks every pair and chart using exact integers, and compares the printed data and expanded bases. The proof itself needs only [check.py](check.py) and the three JSON files for its finite computations. To check those alone, run `python3 -B check.py`.

## Why the proof works

There are four internal vertices. Their possible distributions below the root give exactly the three shapes in [proof.md](proof.md). Choose the specified positive weights and break ties by lexicographic order. Replace each nonminimal pair by the cheapest pair with the same image. The crux is that **every product avoiding these leading pairs is the unique weight minimum of its whole fiber, in every degree**.

A maximal clique of allowed pairs separates variables of unbounded multiplicity from variables usable at most once. A supporting form makes the former cost zero and all others cost positive. A finite lattice test then proves uniqueness for the product of all the bounded variables times any product of the free variables. Cancellation proves it for every divisor. The checks cover 413 maximal cliques and 21,004 budget-eligible products. The leading term of any nonzero kernel polynomial has a companion of the same image, so that leading term must be reducible. This works in every characteristic without any assumption about a previously computed generating set.

## Lean and other checks

* `bash runlean.sh` passed from a clean local build with Lean 4.33.1 and prebuilt Mathlib in `$HOME/lean/formal-conjectures`. [Nine.polynomialGB](lean/Polynomial.lean) proves finiteness, generation, the degree bound and leading monomial divisibility for the map into the ordinary four-variable polynomial ring. Its only reported axioms are `propext`, `Classical.choice` and `Quot.sound`. It uses kernel decisions, support branching and modular tests. See [formalization details](lean/faithfulness.md).
* Lean establishes the theorem for the three specified parent arrays using a possibly redundant basis. The [written argument](proof.md) and Python checks give the smaller reduced bases, counts, identification of repeated columns and exhaustion up to relabeling.
* `python3 -B mutate.py` rejected all 21 corrupted certificates. Lean also checked a failed congruence test for each shape. The [optional discovery replay](NOTES.md) reproduced the search vectors and the three certificates byte for byte.

## Scope

No nine-vertex shape remains open. This proves the nine-vertex restriction only. It makes no claim for larger sizes, hidden-state models or a parameterization with a root variable. The [prior-work search](PRIOR.md) found no earlier solution in the material checked. OpenAlex rate-limited both citing-work requests, and some repository indexes were incomplete. No claim of priority is made.
