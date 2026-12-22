# Verification of the Y result

From the directory containing [proof.md](../proof.md), with Python 3 and the standard library, run

```sh
systemd-run --user --scope -q -p MemoryMax=8G taskset -c 0-3 bash checks/replay.sh
```

This command runs on CPUs 0–3. If a different set of CPUs is available, change the affinity list to at most four available CPUs. The programs themselves are single-threaded. Regeneration uses pipes for byte comparisons and requires no writes to the project.

**Dependency boundary.** The fixed-$`r`$ equivalent and error estimate in §§1–2 use no computation. For the exact all-length result, §6 uses one finite certificate. The second term in §9 uses the all-length result. The checks of individual states supply no premise for any theorem. No Lean environment is required.

## Compact inequality certificate

[tree.txt](tree.txt) contains six lines, one for each row of Theorem 2 in order. [boxes.py](boxes.py) proves the box lemma by integer arithmetic and generates the tree. [read.py](read.py) independently verifies the certificate with rational arithmetic. The verifier alone suffices to check the numerical lemma.

```sh
python3 -B checks/read.py checks/tree.txt
```

Each line is a preorder traversal, with the root domain fixed by the theorem. A letter x, b or d splits the indicated interval at its midpoint rounded down to the grid of step $`10^{-4}`$. Both child intervals include the split point. The reader checks that the point is strictly interior and reads the lower child and then the upper. A dash discards the whole box by $`b_0^2+6d_0^2>1/4`$. An integer $`i`$ certifies the overlap test at $`t=i/10000`$ using (7) and (8), including the option $`L=1/2`$. The reader checks the witness range, all four corners, and exact consumption of each tree. There are **482** discards and **6,156** witness leaves.

For a witness leaf write the right side of (8) as $`W-\sqrt J`$, with
```math
W=L(1+x_0^2/16)^8-3/10000,\qquad
J=(1/4-b_0^2-6d_0^2)(103x_1^5/1000)^2.
```
The verifier works on the entire cosine interval $`[-1,1]`$. With $`f`$ the cubic in §6, the Bernstein coefficients on that interval are
```math
f(-1),\qquad f(-1)+2f'(-1)/3,\qquad
f(1)-2f'(1)/3,\qquad f(1).
```
Indeed setting $`v=(1+u)/2`$, the basis functions are $`\binom3j v^j(1-v)^{3-j}`$ for $`0\le j\le3`$. The displayed coefficients give the correct values and derivatives at both endpoints, determining a cubic. These basis functions are nonnegative and sum to one. Their largest coefficient $`C`$ bounds $`f`$ above. The reader requires $`W>0`$, $`W^2>J`$ and checks
```math
W^2+J-C>0,\qquad (W^2+J-C)^2>4W^2J.
```
These imply $`f\le C<(W-\sqrt J)^2`$. If the coefficient bound is too large, it splits at the midpoint. For coefficients $`A,B,C,D`$, the left half has coefficients $`A,(A+B)/2,(A+2B+C)/4,(A+3B+3C+D)/8`$, from substitution of $`v/2`$. The right half follows by reversal. Both children must pass. Failure to establish a bound by depth 24 is a rejection. Across 24,624 corner checks, the reader visits 108,830 angular intervals including internal nodes.

[constants.py](constants.py) separately checks the elementary rational roundings, Taylor polynomial values and geometric series bounds in §§3–8. [mutations.py](mutations.py) requires explicit rejection of eight damaged certificates. It uses the reader as a subprocess, replacing only the input stream.

## Finite checks of the state and root equation

[values.py](values.py) tests all 63 states with $`N\le512`$, comparing all 17,727 coefficients of $`2^N P`$ including zeros, and checks inversion and normalization. [values.txt](values.txt) gives outward-rounded rational enclosures for selected cases.

1. For each computational weight $`j`$, compute the original sign by integer binomial arithmetic. The coefficient at degree $`m`$ is obtained by summing over $`j`$ with weights $`\binom Nj s(j)`$ against $`[z^m]\,(1+z)^{N-j}(1-z)^j`$, then multiplying by $`\sigma^m`$. The recurrence for the extracted coefficients follows from $`(1-z^2)F'=(N-2j-Nz)F`$.
2. Separately, for $`m=2v+1`$, $`u=N/2-1-v`$, reduce $`(2+X+X^{-1})^u(2-X-X^{-1})^v`$ modulo $`X^{D/2}+1`$. Its constant term is the average over all odd $`D`$-th root indices, since the positive powers in the reduced polynomial average to zero. Evaluations are $`2^{N-2} c_j^{2u}s_j^{2v}`$, equal on conjugate pairs. Twice the constant term times $`(-1)^v\binom Nm`$ is therefore exactly the scaled coefficient from (2). This adapts the ring arithmetic of [the X checker](../base/checks/spectral.py).
3. Check the coefficients of $`(1+z^2)P'-NzP`$ in two ways. Evaluate its sign by integer homogeneous Horner evaluation and isolate its first positive root on the grid $`2^{-96}`$ inside $`0\le z\le .75/\sqrt N`$. This uses the uniqueness in §7. The absolute overlap at the lower endpoint is a lower bound for $`M_N`$. Adding $`N2^{-96}`$ gives an upper bound because the derivative norm of the normalized single bra is $`1/(1+z^2)\le1`$, hence the tensor derivative norm is at most $`N`$ by the product rule. Check these enclosures strictly inside the gain bounds of (3) up to $`NB_N^2`$.
4. The printed ratio uses the gain divided by $`4N(\cos^2 a)^{N-2}/D^2`$. The half-angle identity starts at $`\cos(\pi/2)=0`$, with integer square roots and outward dyadic rounding at each step, to enclose $`\cos(2a)`$ and then $`\cos^2 a`$.

The checks use integer and rational operations throughout. They do not numerically search over a grid of phases.
