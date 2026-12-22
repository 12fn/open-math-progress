# Formal coverage

Run `bash run.sh` in the Lean source directory. The script uses the FC checkout only for its pinned Lean toolchain and built Mathlib packages. The two files are independent. The printed axiom lists are part of the run.

## Spectrum.lean

* `eq4` is the four original right hand sides set to zero. The four arguments supplied by `parent` are the even block in proof §1. `D`, `H` and `forcing` are (1). `parent` checks the equations for either sign of each radical.
* `minor3` and `det4` explicitly expand determinants by the first row. `chi` takes the entries of the displayed matrix in §2 in row order. The argument `s` is +1 or −1, and `L` is the spectral variable. `branchChi` substitutes the block. `plus_expand` and `minus_expand` first collect products unchanged by a shift of two. `spectrum` proves both full polynomial formulas multiplied by the square of t−2. Setting L to zero gives (2).
* `unique` proves that on this parametrization for t < −1 the even determinant never vanishes, and the odd determinant vanishes precisely at −3 with forcing −33/5. `family` constructs real positive e and x for every such t and combines the equilibrium and determinant conclusions. `critical` gives (3) for all real L. `noOtherImag` tests the real and imaginary parts after substituting i times a nonzero real frequency. `direction` checks the two rational signs and the quotient in §4.

## Jet.lean

* `C` stores the coefficients of 1, e, z, ez for z = 5x. Then e² = 17 and z² = 85 − 20e. The lemmas for `ev` prove that these integer operations evaluate correctly over the reals under exactly those relations.
* `V` is a four-vector. `quad s` takes the first four entries of Q applied twice to the same parity-s extension. `cross s` takes the first four entries of the polarization with the first input even. `jac` is the scaled Jacobian action and `leftJ` is the transposed odd action. Their wrap signs are visible in the definitions.
* Compared with proof §3, the variables `U, V₀, P, R, W` stand for 10 times the parent, 167458 v, 7420 p, 3196 r₀, 824568 w. The extra factor of five on the left vector compensates for z = 5x. Thus `jac 10` at U acts as 10 times the actual block. In `checks` the equilibrium residual before adding forcing is 660 after scaling by 100. The pairing is 7420 times 167458. The tangent equation has right side −31960. The complement equation is multiplied by 10 times 824568 times 167458². The last two equalities clear the denominators of (4), using the pairing to cancel both nullvector scales.
* `certificate` proves the closed integer equalities by `decide +kernel`. `realJet` transports them to the real operations. No numerical root selection or irreducibility assumption is used.

## Boundary

The files work in the parameter t < −1. That F(t) maps this range one-to-one onto F < −3 is in the paper only. The link between the explicitly written blocks and the differential of the cyclic vector field is by inspection and the paper computation. There is no formal theorem translating a Mathlib matrix determinant into the displayed expansion. The converse classification, analytic continuation, simple-eigenvalue interpretation, implicit functions, counting, stability and repetition arguments are in the paper. These files formalize the main algebraic ingredients, not the full bifurcation theorem.
