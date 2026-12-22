# What the Lean theorem says

Run `bash check.sh` in this folder. It uses the toolchain and the compiled Mathlib of a checkout of [formal-conjectures](https://github.com/google-deepmind/formal-conjectures) and changes nothing there. Set `FC` to its place. The default is `~/lean/formal-conjectures`. We used Lean 4.33.1.

`Shortfall.lean` proves one step of [proof.md, section 3](../proof.md): in a triangulation with a small deficit, either all edges have degree six, or one has degree five, one has degree seven and all others have degree six. **The main theorem is not formalised.** Lean knows nothing here about manifolds, tetrahedra or volumes.

## The objects in `Shortfall.reduction`

| Lean | Meaning in the proof |
|---|---|
| `E`, `I` | Arbitrary finite types. They stand for the edges and the tetrahedra of the triangulation |
| `d e` | The degree of the edge `e`, a natural number |
| `hit i e` | How many of the six edges of tetrahedron `i` are glued to `e`. Repeated occurrences are allowed |
| `dev i e` | The sum, over these occurrences, of the dihedral angle minus π/3 |
| `loss i` | The deficit of tetrahedron `i`, that is, v₃ minus its volume |
| `R` | Stands for π/3. Only `R ≥ 1.047` is assumed |

## What is assumed

* `degree`: the degrees add up to six times the number of edges.
* `incidence`: the occurrences of `e` over all tetrahedra add up to `d e`.
* `turn`: the angle deviations at `e` add up to `(6 - d e) R`.
* `support`: in each tetrahedron, the weighted deviations minus the charges are at most the loss. Edges of degree below six have weight 0.081 and charge 0.00818 per occurrence. Edges of degree above six have weight −0.005 and charge 0.0006. Edges of degree six have neither. This follows from inequality (2) of the proof.
* `budget`: the losses add up to at most 0.088167.

Each assumption is proved outside Lean. The first three and the last come from section 2 of the proof. The fourth rests on 216 numerical inequalities, which `check.py` verifies with integer intervals.

## What is proved

Either every `d e` is 6, or there are edges `a` and `b` with `d a = 5` and `d b = 7`, and every other edge has degree 6. The proof uses the constants 0.0439 and 0.001 per unit of missing and excess degree. Their sum 0.0449 is slightly below the 0.044958 of the text.

## What is outside Lean

The straightening of triangulations, the angle identities, the 216 inequalities, the finite search, the descent argument, the volume of the example, the nonorientable bound and all knot rows.

The file contains no `sorry`. The only axioms are `propext`, `Classical.choice` and `Quot.sound`.
