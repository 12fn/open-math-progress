# Checkpoint — 21 December 2026

## State

**DONE.** No earlier top-level checkpoint existed. [TARGET.md](TARGET.md) requires exact decisions on all 39 original orbits. [README.md](README.md) and [proof.md](proof.md) settle them using the frozen base value theorem. There are 15 exact self-tests, including 14 second-order robust ones. Row 383 is exact with Hessian rank four. Its sharp angle-distance exponent is one quarter. The 24 exclusions have explicit witnesses. [geometry.md](geometry.md) also proves the maximum counts or dimensions, existence or absence of nonreal physical tuples, and ranks at all maxima. The evidence for each pattern is listed in [CONJECTURES.md](CONJECTURES.md).

PRIOR.md (unpublished note) records the initial quick search. It found no prior complete table of self-tests. OpenAlex citing-work queries returned 429 and the fallback citing-title search covered Werner–Wolf only. No claim of priority or independent refereeing. This is a paper proof with exact computations, without new Lean files.

## What worked and what was insufficient

* Treating a value tie as a self-testing equivalence fails for 24/383 and 300/317/318. Passing to five **lines** gives a bijection to the five-angle maxima, preserves reflection and transports Hessian rank. Test the physical axes after transport.
* Stabilizer images give exclusions but cannot prove completeness alone. In particular the finite images for 301 and 857 lie on continuous sets. The naive global symmetric replacement in the value proof guarantees only some diagonal maximum. Connecting both replacement endpoints within the same component and maximizing the auxiliary objective there forces every component to meet the diagonal.
* A nonsingular Hessian proves isolation at each of six irrational winning parameters by small modular evaluations. It cannot prove isolation for 129. Instead the nonzero pair traces exclude nondiagonal maxima nearby, and the quartic on the diagonal fixes the two lines up to reflection. The signed maps put its unique axis in a physical slot for 24 and the auxiliary slot for 383.
* The one-dimensional parity kernels solve 23, 300, 6014 including zero components. Higher-dimensional kernels do not determine a product tensor directly. Multiplying their equations by monomials gives finite codimension bounds for 25, 27, 854. For 301 two singular two-by-two matrices reduce the system to a smooth curve. For 857 addition formulas give two independent equations defining a surface. The other continuous cases reduce by free angles.
* The direct Walsh check uses rational polynomial remainders, independent of the five-slot Hessian computation. No symbolic algebra package or numerical solver is required.

## Verification and next steps

From the working directory these all passed with bytecode disabled and the requested four-core, 8 GB wrapper.

~~~sh
sh base/run.sh python -B verify.py
sh base/run.sh python -B walsh.py
sh base/run.sh python -B stabilizers.py
(cd base && sh run.sh python -B crosscheck.py && sh run.sh python -B mutate.py)
~~~

The first rechecks the base bounds, maps and orbit coverage, then the new certificates including [hilbert.py](hilbert.py). The second checks the result tables against the printed orbit sizes and exact scores, gradients, axis status at the supplied witnesses and full ranks in the original coordinates. The third checks all 10,196 signed stabilizer maps over the seeds. The final two base checks passed 6,120 principal minors and 972 direct evaluations and rejected 864 symmetric Gram changes plus other corruptions. All new files are here, outside the unchanged base tree.

**Remaining distance to the requested result is zero.** No further research step is required for this target. If auditing, first replay the three top-level scripts. The highest-value paper checks are the component argument in proof §2, the trace and quartic argument in §§3–4 and the differential ranks for 301 and 857 in geometry §4.
