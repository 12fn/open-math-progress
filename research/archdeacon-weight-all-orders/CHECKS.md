# Verification guide

Run in the work directory. No package installation or network is needed. The scripts use the Python standard library and Lean 4.33.1 with Std. The wrapper `run` applies the 8 GB scope, pins to at most four CPUs, and keeps temporary files here. Use Python with assertions enabled.

```bash
./run python3 certify.py
./run python3 optimize.py
./run python3 diagnostics.py
./leancheck Local.lean
```

* [certify.py](certify.py) checks the exact integer inequality (6) and finite constants. [certificate.txt](certificate.txt) contains the complete slack histograms. The vector D in the program is defined in [OPTIMUM.md](OPTIMUM.md). Its dot product with (289,−306,324,665,2835,3780,5040,0) is exactly the pair sum in (6). Indeed the first three coefficients are \(17^2,17(-18),(-18)^2\) and the corresponding signed coefficients are \(315(9,12,16)\).
* [optimize.py](optimize.py) imports the same enumeration and certifies the stronger supplementary result using rational intervals. Output in [optimization.txt](optimization.txt) shows rounded approximations. All comparisons in the certificate use exact fractions, including the root brackets and determinant test. Neither Python proof script depends on an optimization solver.
* [diagnostics.py](diagnostics.py) is separate exploratory evidence for the original polynomial proof. See [DIAGNOSTICS.md](DIAGNOSTICS.md).
* [Local.lean](Local.lean) is a second implementation of the **rational** five-vertex certificate. The main finite theorem is `Local.five`. The scalar simplification is `Local.finish`. The correspondence of encodings, the all-orders proof, the crossing theorem it invokes and the optimization supplement are outside the Lean formalization.

## Lean encoding

All labels are zero-based. In a row at \(a\), index the four neighbors in increasing order, from 0 through 3. For \(b\ne a\) take the sign of the increasing triple remaining after omitting neighbor \(b\), multiplied by \((-1)^{\operatorname{pos}_a(b)}\), where \(\operatorname{pos}_a(b)=b-[a<b]\). These four boundary signs sum to zero. To check this, expand each triple sign as a cyclic sum of the three linear comparison signs as in §2 of the proof. Each pair occurs twice with opposite coefficients. Thus there are two positive slots, encoded by the pair in `rows`. It suffices to cover all possibilities even if some codes were redundant. Relabeling so that the rotation at 0 is increasing makes its positive slots (0,2). This leaves \(6^4=1296\) cases, in 36 blocks of 36.

The adjusted sign at \(a\) on the quad omitting \(b\) is the boundary sign multiplied by \((-1)^{a+b-1}\), since the sum of the two slot indices is \(a+b-1\). This gives `adj`. For an ordered tuple we also apply its permutation parity from the six comparisons. For extensions \(x,y\), the raw outsider sign product is the product of the two sorted adjusted signs times \((-1)^{x+y-1}\), as used in `B`.

In `pairCost`, the missing label for a shift is computed by subtracting four labels from 10. A random sign has coefficient 1 before the subtractions in (3), and the two occurrences of the same edge use the same sign. If either difference of random coefficients is nonzero, conditioning on the other edge leaves a fair parity. Otherwise the deterministic total alone determines parity. This differs from the Python loop over all four outcomes. The program counts twice the excess over the original crossing cost on each pairing, taking three pairings per root. It uses cyclic permutations of the final three entries for the three pairings, which give the same costs by skew symmetry. Each comparison `gap R ≥ 0` is therefore (6).

The kernel run finished in about four minutes here and both declarations printed only `propext` and `Quot.sound`. See [kernel.log](kernel.log).

An optional regression test, `./run python3 switches.py`, evaluates the gauge change and verifies that performing the indicated binary switches on the convex vector reproduces the corrected parities. It uses every normalized order-five system and ten random systems at each order from six to nine, testing all roots with one sampled rule and sign assignment per root. See [switches.txt](switches.txt). This is a consistency check separate from the proof.
