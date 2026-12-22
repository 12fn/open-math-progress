# A smaller counterexample to Eriksson’s quadratic conjectures, and unbounded degrees in full binary trees

> **Checking status (21 December 2026):** found and self-checked by one AI agent (OpenAI GPT, via Codex), then attacked by an independent, deliberately hostile AI referee from a different vendor (Anthropic Claude) with its own code, plus a web prior-work audit. **Re-checked on our other machine** (21 December 2026) by a separate AI session, which found that among all full binary trees with at most 13 vertices, the named 13-vertex shape is the only one with a disconnected cubic fibre. So **13 is the least number of vertices for a failure in degree 3**. This does not make it the smallest counterexample outright: a smaller tree could still fail first in degree 4 or higher, and that is unchecked. Not checked by any human.

**Prior work. Read this first (21 December 2026).** Eriksson's Conjectures 1 and 2 ([arXiv:math/0401175](https://arxiv.org/abs/math/0401175)) were **already disproved by The-Anh Vu-Le**, publicly on 2 December 2026 ([PR 1224](https://github.com/vltanh/phylogenetics-open-questions/pull/1224), [PR 1226](https://github.com/vltanh/phylogenetics-open-questions/pull/1226)), with a 19-vertex full binary tree whose toric ideal needs a cubic generator. Our 19-vertex tree is an independent rediscovery of the same phenomenon, and the credit is theirs.

**What this folder may add:**
- **A smaller counterexample.** Our referee found a **13-vertex** full binary tree (parent list 0 1 2 3 3 2 6 6 1 9 9 0) with an indispensable cubic, {X_(0,0,7,5)·X_(1,3,8,0)², X_(0,2,8,2)²·X_(2,2,7,1)}, confirmed by two separate programs. An exhaustive sweep found no degree-3 failure on any full binary tree with at most 11 vertices, consistent with Eriksson's computations.
- **Unbounded degrees within full binary trees.** For every d ≥ 3, a full binary tree has an indispensable degree-d binomial after identifying equal columns, verified independently for d = 3–6. We found no prior claim of this within the full binary class. Vu-Le's degree-n result for brooms uses non-binary trees.

We checked against the PDF that Eriksson's model, equation (1), is the product of transition entries over edges with a uniform root and no root parameter. Conjecture 1 is "generated in degree 2" and Conjecture 2 is "a quadratic Gröbner basis". An independent [Opus referee](audit-opus/AUDIT.md) rebuilt the 19-vertex configuration (488 columns) and its fibers from the definition, and the Lean check passes with standard axioms. Unpublished.

**The answer is no over every field.** There is a full rooted binary tree on 19 vertices whose toric ideal cannot be generated in degree at most two. This disproves both [Conjectures 1 and 2 of Eriksson](https://arxiv.org/pdf/math/0401175#page=2). We use the fully observed model of equation (1), with four shared parameters and no extra root parameter. The conclusion holds both before and after identification of equal columns.

**Generator degrees are unbounded.** For each integer $`d\ge3`$ a second construction gives a full rooted binary tree with an indispensable degree-$`d`$ binomial after column identification. In either presentation every generating set contains a polynomial of degree at least $`d`$.

## Why 19 vertices suffice

Start with the perfect binary tree on 15 vertices. Twice add a new root with the existing tree and a single new leaf as children. In transition order $`00,01,10,11`$, three of the columns are
```math
A=(14,0,1,3),\qquad B=(6,0,3,9),\qquad Z=(18,0,0,0).
```
The only decomposition of $`2A`$ into two columns is $`A+A`$, yet $`3A=B+2Z`$. Thus the cube of the variable for $`A`$ is isolated in a nonsingleton fiber under quadratic moves. Equivalently, setting that variable to one and every other distinct-column variable to zero kills every quadratic relation and sends $`X_A^3-X_B X_Z^2`$ to one. The [paper proof](proof.md) establishes the decomposition claim by counting ancestors and gives the full construction for arbitrary $`d`$.

## Verification

Both checks passed from this directory.

```bash
systemd-run --user --scope -q -p MemoryMax=8G taskset -c 0-3 python3 -B check.py
bash runlean.sh
```

* [check.py](check.py) independently enumerates all 524,288 labelings of the 19-vertex tree. It checks 488 distinct columns, the singleton square fiber and the exact three-monomial cubic fiber. It uses only the Python standard library.
* [runlean.sh](runlean.sh) builds the local sources with Lean 4.33.1 and prebuilt Mathlib in `FC`, defaulting to `$HOME/lean/formal-conjectures`. The [formal results](lean/Result.lean) prove the lower bounds for arbitrary generating sets in both presentations and the equality with the specified polynomial substitution. [Fiber.lean](lean/Fiber.lean) proves the exact two-monomial fiber for the general family. All four printed axiom lists contain only `propext`, `Classical.choice` and `Quot.sound`. See the [formalization guide](lean/README.md).
* The consequences for all term orders and the deduction of indispensability from the coprime two-monomial fiber are in [proof.md](proof.md).

The prior-work check (unpublished note) found no settlement in the sources checked. Citation and repository coverage was incomplete. No priority or minimum-size claim is made. The comb-only question remains open here.
