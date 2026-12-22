# Question 7.3 has a negative answer in both codimensions


**Standalone repository with a draft paper:** [12fn/cube-slice-reconstruction](https://github.com/12fn/cube-slice-reconstruction).
Brandenburg, Curtis, Giardino, Meroni and Padrol, [*Reconstruction of slices of cubes*, arXiv:2610.09939v1, Question 7.3, p. 27](https://arxiv.org/pdf/2610.09939v1#page=27), ask

> Can slices of the cube of codimension two and three be recovered from their graphs?

**No.** In each codimension, two sections of the same cube have isomorphic graphs and nonisomorphic face lattices. This disproves class reconstruction as defined in §1, even with the two dimensions fixed. It also disproves labeled reconstruction.

| Codimension | Ambient cube | Section dimension | Vertices each | Edges each | Facets of P | Facets of Q |
|---|---|---|---|---|---|---|
| 2 | $[0,1]^6$ | 4 | 11 | 29 | 11 | 10 |
| 3 | $[0,1]^7$ | 4 | 11 | 29 | 11 | 10 |

**Prior work (audited 19 December 2026).**

**CLEAR.** No earlier counterexample or active claim surfaced in either codimension. We extend our codimension-two pair to codimension three using [Brandenburg et al.’s stabilization](https://arxiv.org/pdf/2610.09939v1#page=27) (October 2026).

For $p=(x,y,z,w)\in\mathbb R^4$, intersect the unit six-cube with the two image flats
```math
p\mapsto (p,y-z+w,(1+x+z-w)/2),\qquad
p\mapsto (p,(x+2y+z)/2,x+z+w-1).
```
For the seven-cube append $1/2$ to both maps. The paper uses this stabilization in §7.1. Both flats meet the open cube. The [proof](proof.md) gives the matched vertices, proves the lists complete by interpolation, and explains how replacing two facets by one preserves every adjacency.

## Evidence and scope

**Trust level — complete paper proof, independently checked exact certificates, and a Lean 4 kernel proof of the negative answer.** The specific slabs and permutation came from the supplied shortlist (scout notes, not included) and scout verifier (scout notes, not included). No scout program or output is trusted by the proof or the replay.

* [check.py](check.py) computes directly in both ambient cubes. It enumerates vertices by invertible column minors and Cramer's rule, evaluates face dimensions by exact ranks, checks the bijection on all pairs, checks the facet sets and verifies the six-label argument. The optional paper check compares both tables literally.
* [Cube.question73](lean/Result.lean) proves `Failure 2 ∧ Failure 3` over the reals, including the section dimensions, graph isomorphisms and nonexistence of face-poset isomorphisms. The finite data are checked inside Lean. The reported axioms are exactly `propext`, `Classical.choice`, `Quot.sound`. See [faithfulness.md](lean/faithfulness.md) for the mapping of definitions, in particular the use of atoms and two-atom faces for vertices and edges. The numerical edge count is supplemental to the Lean theorem and checked in Python.
* There is no conjectural step in the answer. The examples concern affine sections as in Question 7.3. They do not settle a restriction to central sections. I found no earlier answer in the [prior-work review](PRIOR_WORK.md) of 19 December 2026. Priority cannot be guaranteed.

## Replay from this directory

Use a built Lean 4.33.1 formal-conjectures tree with Mathlib, Bash and Python 3. The Python programs use only the standard library. All checks run locally.

```bash
FC="$HOME/lean/formal-conjectures" ./recheck
```

The runner compiles all local Lean sources serially from scratch using the prebuilt imports, checks the axiom report, and runs both mutation tests. To run each component separately use

```bash
python3 -I -B check.py --paper
python3 -I -B mutate.py
export FC="$HOME/lean/formal-conjectures"
./lean/run
python3 -I -B lean/mutate.py
```

The last test uses the local modules produced by the preceding command. [mutate.py](mutate.py) requires rejection for both damaged vertex lists, a nonbijection, an incorrect permutation, a fake edge and two facet errors. [lean/mutate.py](lean/mutate.py) flips one tight-incidence bit in a temporary copy and requires a false-proposition diagnostic from the kernel decision test. Neither edits the valid certificate.

In [pair.json](certificates/pair.json), `P2` and `Q2` store **twice** the first four coordinates in separate lexicographic orders. `image[i]` is the zero-based index in `Q2` matching index $i$ in `P2`. The proof and Lean use the matched order throughout. `edges` lists increasing pairs in P order. `Pfacets` and `Qfacets` give the coordinate bound indices $2j+b$ for coordinate $j$ at $`b\in\{0,1\}`$. To check a different copy run `python3 -I -B check.py path/to/pair.json`. The embedded Lean certificates are [Finite.lean](lean/Finite.lean) and [Example.lean](lean/Example.lean).
