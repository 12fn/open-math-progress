# From the papers to the Lean statement

The entry points are [Half.fourteen and Half.located](Main.lean).
From the workspace root run `FC=~/lean/formal-conjectures ./lean/check.sh`.
This uses the pinned Lean toolchain and the prebuilt Mathlib package tree, with
new temporary build products under `lean/`. No project update is needed.

## Meaning of the theorem

* [Ferrario, §1 and Remark 3](https://arxiv.org/pdf/math/0204198) uses complex
  coordinates, with real planar forces. `Plane` is $\mathbb R\times\mathbb R$,
  the real coordinates of the same plane. `len2 u` is $u_1^2+u_2^2$.
  Every physical length in the statement uses **this** Euclidean formula.
  The sup metric on functions is used to enclose coordinates during the proof.
* `I = Fin 7 × Bool` has cardinality 14 as proved in `fourteen`.
  `Function.Injective q` excludes every collision and `(∑ i, q i) = 0` is the
  center condition with all masses one. The point set is `Set.range q`.
* In [Physics.lean](Physics.lean), `field u` is
  $(1/\sqrt{\mathrm{len2}(u)})^3 u$. `Newton q` says at each $i$ that the sum
  of `field (q i - q j)` over all $j$ except $i$ equals `q i`. Thus the masses
  and gravitational constant are one and the actual acceleration is $-q_i$.
  This is Ferrario's $\widehat f(q)=\lambda q$ with $\alpha=-3$ and $\lambda=1$.
  The potential gradient there has the opposite sign. The scale is unrestricted in
  the existence question. Lean's convention for inversion at zero plays no
  role in this statement. Internally the zero self force can be included
  and `physical` removes it explicitly.
* [Montaldi, §1 and §3.1](https://arxiv.org/pdf/1408.5854) uses the action of
  $O(2)$ on an unordered set with masses. Mass preservation is automatic.
  `Sym q f` in [Geometry.lean](Geometry.lean) is preservation of all squared
  distances on the plane together with `f '' Set.range q = Set.range q`.
  This quantifies even over maps with no assumed linearity or surjectivity on
  the plane. It includes every Euclidean isometry stabilizing the set.
  The equivalence in `fourteen` proves the two maps work and exhaust these
  symmetries. `Neg.neg` is coordinatewise negation, rotation through $\pi$.
  Both maps are in $O(2)$ and are distinct, for example on $(1,0)$.
  This settles the full group question, including possible permutations of labels.

## Proof map

In `located` the variable `x : V` lists the two coordinates of each of seven
representatives. The second index `false` selects horizontal and `true` vertical.
When indexing a body, `false` selects the representative and `true` its negative.
`pts x` forms all fourteen bodies. The bound `dist x (liftV pInt) ≤ ρ`
means every coordinate is within $10^{-20}$ of its scaled integer center.
`Shape x` gives positive frame coordinates and distinct positive squared radii.

| File | Role in [proof.md](../proof.md) |
|---|---|
| [Model](Model.lean), [Data](Data.lean) | The five families of finite checks in §2 using `decide +kernel`. `total_eq` proves that the explicit sum runs over the whole index type. |
| [Bounds](Bounds.lean), [Lift](Lift.lean) | Scaling, casts and the proof of `Good` at the actual data. `res 1` and `jac 1` give $f,A$ and `defect 1` gives $I-BA$. |
| [Scalar](Scalar.lean), [Edge](Edge.lean) | §3, from the scalar mean value theorem to the two-point estimate for each force. |
| [Linear](Linear.lean), [Fixed](Fixed.lean) | §3, assembly, injectivity of $B$ and existence of a fixed point solving $F=0$. |
| [Physics](Physics.lean) | §1, force equations, center of mass and the torque identity. |
| [Geometry](Geometry.lean) | §§3 and 5, separation, injectivity and full symmetry. |
| [Main](Main.lean) | Concrete enclosure followed by the existential theorem in physical terms. |

`generate.py` only transcribes data. The accepted Lean file contains the integers
themselves. A mistranscription would still have to satisfy every inequality to
yield a theorem. The runner checks the transcription against the JSON, compiles
the modules in order, checks the printed axiom sets, and runs [mutate.py](mutate.py).
No result from the floating-point search or the separate interval calculation
is assumed in the formal derivation.
