# What the Lean files prove

The source is Conradi, Mincheva and Shiu (CMS), [arXiv:1809.02886v2](https://arxiv.org/pdf/1809.02886). Lean covers the spectral part of Theorem B, which is Conjecture 6.2(1). It covers nothing about periodic orbits.

The formal target is the **positive-real-part eigenvalue criterion** for instability in the paper. The theorem Kinase.highKinase proves the following stronger quantifier at the spectral level.

```math
\exists K_0>0\ \forall K>K_0\ \exists X,\quad
 X>0,\quad X\text{ is steady},\quad
 (\forall Y\text{ steady},\, Y=X),\quad
 J_{\rm red}(X)\text{ has an eigenvalue with }\Re z>0.
```

## Mapping

- The State fields in Result.lean, in order, are $`s,k,b,c,d,f,e,g,l=x_1,\dots,x_9`$ in Table 3. All are real. Positive is coordinatewise strict positivity. Steady.nn imposes nonnegativity even on competing equilibria.
- The next three Steady fields encode (3) at the quantified kinase total $`K`$ and the fixed totals $`2063/450,6029/225`$. The remaining six fields are rows 1, 3, 4, 5, 7 and 9 of (2) with Table 1 rates $`1,1,1,1,100,1,9/10,3,1,100`$. The omitted derivatives are minus the sums of rows 3 and 4, rows 7 and 9, and all six retained rows respectively. This equivalence follows by adding (2) and is also checked reaction by reaction in the Python checker.
- The complex variables of Growing in Eigen.lean are $`z`$ and perturbations $`x,b,c,y,e,l`$ of those six retained coordinates, in that order. The omitted perturbations are $`-b-c,-e-l,-x-b-c-y-e-l`$. For example the three bilinear rates have differentials $`kx-a(b+c), By-T(e+l), -D(x+b+c+y+e+l)-E(e+l)`$, with arguments $`k=X.k,\ a=X.s,\ B=100X.f,\ T=100X.d,\ D=3X.f,\ E=3X.g`$. Substitution gives exactly the six equations of Growing. The extra condition $`c\ne0`$ ensures a nonzero eigenvector. These equations encode a tangent eigenmode, not a mode in a conserved direction.
- The functions f, d, g, a and h in Kinase.lean return equilibrium $`x_6,x_5,x_8,x_1,1/x_2`$ at flux $`q`$. The value at 4 describes a limit, and is never used to claim a finite equilibrium. The construction point in Result.lean is checked directly by realize. The comparison no_lt and unique do not assume an a priori flux parametrization of competing states.
- The polynomial test, its specialization value and the norm square score implement §4 of [proof.md](../proof.md). The constants u, v, w in test specialize to $`9/10,19/10,1/100`$, respectively. The proof of reflect uses the fundamental theorem of algebra, limit_test uses exact rational arithmetic, choose_flux uses continuity and the intermediate value theorem, and grow constructs the eigenmode. No computational oracle is imported.

## Boundary of the formal proof

The identification with (2) and its differentiation above are mathematical translations. Lean proves the displayed steady equations, uniqueness, and spectral conclusion, directly over the real and complex numbers. The application of the linearization instability theorem to the nonlinear flow is in [proof.md](../proof.md). The subcritical Hopf argument for Theorem A is a separate paper proof with checked interval arithmetic. No formal claim about Hopf bifurcation, periodic solutions, or asymptotic behavior of a flow is made.

## Running it

From the main folder, with `lean` on the path and a checkout of formal-conjectures (Lean 4.33.1) with a built Mathlib:

```sh
FC=/path/to/formal-conjectures bash lean/check.sh
```

The script compiles the three files in a temporary folder. It fails if Lean reports an error, if `sorry` is used, or if `Kinase.highKinase` depends on anything other than `propext`, `Classical.choice` and `Quot.sound`. It needs about 2.5 GB of memory.
