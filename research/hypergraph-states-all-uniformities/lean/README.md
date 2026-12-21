# Formal scope and replay

From the project root with the prebuilt Mathlib dependencies in FC, run

~~~sh
FC="$HOME/lean/formal-conjectures" systemd-run --user --scope -q -p MemoryMax=8G taskset -c 0-3 bash lean/check.sh
~~~

[check.sh](check.sh) reads the FC toolchain and dependency directories and builds the five modules locally in a fresh directory removed on exit. The clean run used Lean 4.33.1. [Audit.lean](Audit.lean) reported only **propext**, **Classical.choice** and **Quot.sound** for each of the seven declarations below. There are no project axioms or unfinished proofs.

## Correspondence with the paper

Fix a center \(j\) in [proof.md](../proof.md). Use a finite index type of nonzero differences modulo \(D\), set \(c=c_j\), \(d_i=c_{j+i}\), \(a_i=\alpha_i\), \(b_i=\beta_i\). Thus **chart** is \(P\), **slope** is \(B=\sum_i d_i b_i a_i^{n-1}\), and **score** is \(S\). The Lean variable \(n\) is the full length. All disk points are complex.

* [Taylor.lean](Taylor.lean) proves **diskTaylor** by differentiating the squared norm on the segment and twice using monotonicity. The half-second-derivative bound is \(\lVert P\rVert\lVert P''\rVert+\lVert P'\rVert^2\).
* [Peak.lean](Peak.lean) proves **peakBound**, the radius estimate and (7) for any disk maximizer subject to the derivative bound and the smallness and trial-radius inequalities. The proof uses the complex witness \(\overline{B/A}\). Zero slope gives radius and error both zero.
* [Rays.lean](Rays.lean) proves **chartMax** by compactness and **chartPeak** for the actual finite sum of powers with the constant center term separated. For \(n\ge2\), take \(q\in[0,1]\) bounding \(|a_i|+1/n\), assume \(|b_i|\le1\), and use \(\sum_i |d_i|q^{n-2}\le E,\ 64nE\le |c|\). These hypotheses imply the derivative and trial bounds. For sufficiently large \(n\), one can use \(q=\rho+1/n\) and the paper's \(E\). This \(q\) in the Lean module bounds off-center bases on a disk. The paper uses a separate quantity for global localization.
* [Leading.lean](Leading.lean) proves **leading**. At the selected largest base \(l\), \(u,v\) denote the coefficients of \(U,V\) in §4. The finite set of smaller bases is shared by the two expansions, allowing zero coefficients. The normalizer **extent** is \(l^n\) if \(v=0\), and \(nl^n\) otherwise. Given the squared peak error bounded by \(e_n nV\) with \(e_n\to0\), the normalized unsquared limit is \(u/(2C)\) or \(v/(2C)\), respectively. The theorem permits any filter refining the limit at infinity, such as its restriction to a residue class.
* [Local.lean](Local.lean) defines **localNorm** to be the positive square root of the optimized score (zero allowed). It proves **chartLeading** and **chartPlateau** by combining the modules. For this limit step a fixed intermediate geometric bound \(q=(1+\rho)/2<1\) suffices, so the discrete estimates apply eventually. The only expansion inputs are identities for the center and the slope, with no hypothesis about the asymptotics of the optimizer. If the center square is exactly \(|c|^2\) and the slope square is zero eventually, **chartPlateau** proves eventual equality on the disk.

The formalization covers the local analytic argument and extraction from the grouped identities. The symmetric-product reduction, global localization, strict concavity, Fourier identities, algebraic ranking across centers, closed tables and the varying-\(k\) extension are paper proofs. The separate [certificate](../checks/README.md) checks grouped identities through their leading outcomes on the finite range requested.
