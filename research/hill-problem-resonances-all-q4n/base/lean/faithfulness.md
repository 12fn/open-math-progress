# What the Lean code checks

Run from the project root with the supplied read-only Mathlib build.

~~~sh
FC=~/lean/formal-conjectures systemd-run --user --scope -q -p MemoryMax=6G bash lean/run.sh
~~~

The runner sets Lean 4.33.1 and uses the dependency search path under
FC. It does not invoke Lake or modify that project. Branch.lean prints
the dependencies of the main results. All are within the requested
three. This is a partial formalization of the mathematical argument,
with no numerical solver in the trusted input to these abstract lemmas.

| Lean name in Hill | Interpretation in proof.md |
|---|---|
| V | A real ordered pair. The coordinates are those of one symmetry block, or the two real components of a complex number where indicated. |
| unique_height | In §4 put s equal to the smaller stability index versus height, l and r equal to the certified endpoints and c equal to the target index. Negativity uses the chain rule with g decreasing. |
| reflect, two_return | In §3 put the shooting space first in a pair of blocks. The reverser fixing that space is reflect. U is the linearized return. The hypothesis is the reversing identity in the form U R U = R. The conclusion is (6) evaluated on an arbitrary vector. |
| two, det_two | a,b,c,d are the entries of the chosen diagonal block of the one-return derivative. Its trace and determinant come from the two indices s and t. The lemma computes the determinant of (6). |
| changeRows, row_zero, edge_rows | Here a,b,c,d are entries of H in §5. The row operation preserves zeros for nonzero b and changes the image of (1,k) into the first component paired with the determinant. |
| upper, branch | The function f is the **divided and row-transformed** residual of §5. Inputs are amplitude, slope, height. The first row entries of H are a and b. The condition edge gives its restriction at zero amplitude using det_two and edge_rows. The functions s and t are the stability indices, and ds and dt are their height derivatives at the critical point. The proof derives partial invertibility and uses the analytic implicit function theorem with local uniqueness. Only the germ matters, so functions defined locally may be extended arbitrarily outside the relevant neighborhoods. At zero amplitude the expression for the restriction can be used for every finite slope. |
| eight | In §5 P is the nonlinear first return at the branch height, R the section action of the first reverser and Z the half-turn. The two boundary conditions are start and finish. Only local identities at specified points enter. The map may be extended arbitrarily away from the local evaluations. This proves least return count. |
| position_projection | In §6 (x,y) and (c,d) are real coordinates of B and W. The two slope relations describe the resonant plane at C. A nonzero vector has nonzero B. |
| clears | b i is the two-real-component b coordinate at collision-section hit i as a function of signed amplitude. Its derivative w i is the B component just discussed. The conclusion is simultaneous nonvanishing at all eight hits in a punctured neighborhood. |

The script does not formalize the Hamiltonian reduction, analytic
dependence and division that supply f, construction of the local returns,
interval calculations, spectral decomposition, the application of the
lemmas to concrete orbit data, or the passage from section hits back to
physical time and geometry. Those are proved on paper and in the two
standalone checkers. No large finite test is performed in Lean.
