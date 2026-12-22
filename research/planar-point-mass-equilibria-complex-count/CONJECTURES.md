# Claim inventory

Here $N_n=2^{n-2}(9n^2-n+4)$ and $D=2^{n-1}$. The candidate in the target is now a theorem. No conjectural step is needed for the degree.

| Pattern | Status and evidence |
|---|---|
| Length $`6,38,164,576,\ldots=N_n`$ for distinct real centers off the origin with positive masses | **Proved for all $`n`$**, including specializations with multiple roots. [Intersection argument](proof.md), [independent generic proof](continuation.md), [exact first three examples](checks/README.md). |
| Cover factor $`2^n`$, $`D`$ points in each infinity or finite branch fiber, lengths $`1`$ and $`3`$ | **Proved** in §§1–3. [Lean](lean/README.md) checks free rank and local algebra. |
| Generic roots are simple | **Proved** by translation and separability in §5 and by the independent deformation. |
| All sufficiently small nonzero mass scalings give $`2^n`$, $`4n2^{n-1}`$ and $`9n(n-1)2^{n-2}`$ solutions in the three groups | **Proved** in [the scaling argument](continuation.md). For real centers and positive masses this yields $`n+1`$ positive-distance equilibria for sufficiently small positive scaling. The value $`n+1`$ is already known to be attainable in the [source problem](https://arxiv.org/abs/2106.11416). |
| The formal mixed volume exceeds the physical degree by $`2^{n-2}(9n^2+3n)`$ | **Proved** by subtraction from the [supplied result](base/README.md). Their ratio tends to two. |
| A center at zero changes the signed degree | **Proved** in §7. With at least two distinct real centers and positive masses the generic value there is $`N_n-18\cdot2^{n-2}`$, with further losses precisely at the indicated signed cancellations. With only the central site the system has curves. |
| Degree constant over all positive masses on the central stratum | **False in general**. The same centers $0,1,4$ on the axis give $`128`$ and $`116`$ for masses $(2,3,5)$ and $(2,1,2)$. Both the local correction and [exact elimination](checks/README.md) prove this. |
| Maximum real positive-sheet count grows linearly | **External conjecture, unresolved here.** See [Left to Solve](https://lefttosolve.com/p/arxiv-2106.11416) and the [original paper](https://arxiv.org/abs/2106.11416) for the question and examples. Small mass scaling is only one regime. The exponential signed degree gives no linear upper bound. |
