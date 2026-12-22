# What the Lean theorem certifies

The main theorem is `Star.tall` in [Star.lean](Star.lean). It proves (1) of the [written proof](../proof.md) for all natural numbers $`n,v`$ with $`3\le n`$, $`1\le v`$, $`2v\le n`$, $`\gcd(n,v)=1`$, and real $`h>\cos\phi/\sqrt{\sin\phi}`$. There is also an instance argument saying $`n\ne0`$, implied by $`3\le n`$. It derives the signs needed for the proof, including $`h>0`$. No rank oracle, size cutoff or symmetry restriction on the velocity appears.

The reference is [Zhang, Guest, Connelly and Ohsaki](https://doi.org/10.1016/j.ijsolstr.2009.05.018), §§2, 3, 4.3 and 5. Section and equation numbers are those of the [author preprint](https://www3.eng.cam.ac.uk/~sdg/preprint/Star.pdf). The journal numbering was not checked.

**Not formalised:** the match with the paper's node labels, coordinates and definition of prestress stability. The theorem numbers the nodes along the circuit of struts and crossing cables. That this describes the paper's star, and that the inequality proved is the paper's test, is argued in prose here and in the written proof.

## Labels and placement

* `I n` is $`\mathbb Z/n`$. Following a crossing cable then a strut advances one circuit step, equation (13) of the paper. `numbering` proves that $`i\mapsto vi\bmod n`$ is a permutation taking the circuit step to the physical step $`v`$. The first conclusion of `tall` includes this fact.
* `Field` has one scalar at each upper and lower boundary node (a and b) and at both centres (u and l). A velocity `Vel` consists of three arbitrary such fields. `Node` selects exactly the evaluations at those joints.
* `phi` is $`\pi v/n`$. `coord` applied to cosine and sine gives the two horizontal fields, at upper angle $`2i\phi`$ and lower angle $`2i\phi-\pi/2-\phi`$, with centres at zero. These are the physical angles of proof §1 in circuit order, since changing a label by a multiple of $`n`$ changes its angle by a multiple of $`2\pi`$. `Star.tall` does not state this step. The referee proved this piece of arithmetic in a separate short file, [label_bridge.lean](../audit-opus/label_bridge.lean), which `verify.sh` does not run. `height` places the upper plane at $`h`$, lower at zero. The change of units, origin and azimuth from paper (12) is explained in proof §1.
* `turn` handles modular wraparound. `geom` proves the two boundary balance recurrences, unit radii, both dot products and both signed area identities in `Geometry` directly from the angles. They are conclusions in the theorem about stars.

## Test and reduction

* `top, bot, rod, cab` take oriented scalar differences on the two radial cables, strut and crossing cable of index $`i`$. There is no centre edge. `rate` is the derivative of half squared length. `Feasible` imposes the three cable inequalities and one strut inequality at each index. `Bars` imposes equality.
* `term` weights the products of differences by $`2s,2s,-1,1`$ respectively. `B` sums these to give the bilinear form of (15). `Q` sums its three diagonal evaluations, giving the unrestricted velocity form of $`I_3\otimes E`$ in (36). `null_xy, null_z` prove it annihilates all three coordinate fields against arbitrary test fields, including the centre components. `balance` is the vanishing of negative virtual work for all velocities. `taut` proves the inequality-to-equality step.
* `Rigid` specifies translation $`(d,e,z)`$ plus angular velocity $`(-b,a,t)`$ crossed with the position at every node. `gauge` subtracts the two tilts and horizontal translation. `fix_centres, bars_gauge, energy_gauge` prove existence of the frame, preservation of the equations and invariance of energy. `rigid_of_spin` restores the six-parameter formula.
* `resolve` gives tangent speeds. `identity` is (5) multiplied by $`h^2`$, with the crossing vertical term left as $`h^2\sum_i(z_i-y_{i+1})^2`$ in circuit indexing. Only the strut substitution is needed. The horizontal cancellation in `horizontal` has a telescoping remainder. `part_zero, connected, zero_spin` recover the vertical translation and axial rotation. `stable` proves positivity at every nonrigid feasible velocity under $`c^2<sh^2`$.
* Thus `tall` proves the required strict inequality on the full space modulo rigid motions. This is the positive-definite restriction in (36), regardless of the orientation chosen for a basis matrix.

The formal statement uses the explicit normalized configuration and the stress criterion as definitions. The identification with the publication, uniqueness among all self-stresses, the sharper Fourier result, its consequences and the rational interval examples are in the written proof. They are outside the Lean theorem. So is the balance at the two centres, which is proved in supporting lemmas and is not a conclusion of `tall`.

## Running it

Run the top-level verification script in Lean mode, or run `bash lean/run.sh lean/Star.lean` from the main folder. The launcher reads the pinned toolchain and built dependencies of the checkout named by FC. The expected toolchain is Lean 4.33.1. The source ends with axiom reports for both balance and tall.
