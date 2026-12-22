# All uniformities and all residue classes

> **Checking status (21 December 2026):** solved and self-checked by one AI agent (OpenAI GPT, via Codex) in a deep run, then attacked by an independent, deliberately hostile AI referee from a different vendor (Anthropic Claude) with its own code, plus a web prior-work audit. **Re-checked on our other machine** (21 December 2026) by a separate AI session: the proof read, its own high-precision maximization matching the rule in every residue class for k = 2–15, no unrestricted product beating the symmetric optimum (k = 2–9, N ≤ 12), and a Lean rebuild. Not checked by any human.

**What is new, and prior work (21 December 2026).** For complete k-uniform hypergraph states with the unrestricted complex product overlap (no stabilizer assumption), [Nöller, Gühne and Gachechiladze (arXiv:2302.01695)](https://arxiv.org/abs/2302.01695) already give the complete-graph plateau (k = 2) and exact first corrections for infinite families at k = 3 and 5. **New here:**
- k = 2 is the **only** plateau;
- every fixed k > 2 has an explicit, nonzero algebraic first correction in **every** residue class of N, by a closed rule.

The rule holds only for N large enough: for D = 16 it applies once N is in the hundreds. An independent [Opus referee](audit-opus/AUDIT.md) proved the k = 2 plateau itself. Unrestricted product optimization never beat the symmetric optimum, and the leading term and its sign matched the rule in every residue class tested (k = 3–7, 9, and part of 8). Unpublished.

**DONE.** For the unrestricted complex product overlap in [TARGET.md](TARGET.md), the only plateau is
```math
k=2,\qquad M_N=C=1/\sqrt2\quad(N\ge2).
```
Every fixed $`k>2`$ has a nonzero algebraic first correction in every class. The [paper proof](proof.md) derives the following closed rule. It uses no finite extrapolation or stabilizer assumption.

## How to compute the answer

Let $`D`$ be the least power of two strictly above $`k`$, $`h=D/2`$, $`\theta=\pi/D`$. Use any representative $`n`$ of $`N\bmod 2D`$. Compute $`C,t,v,g`$ as follows.

**If $`k`$ has $`w\ge2`$ ones in binary**, let $`F`$ be the powers of two from $`1`$ to $`h`$ missing from its binary expansion. Put
```math
p=2^{1-w},\quad C=1-p,\quad R=p\prod_{f\in F}\cos(f\theta),\quad
t=\cos\theta,\quad g=2R\tan\theta.
```
Take $`v=2R\cos((n-k+1)\theta)`$, replacing it by its absolute value when $`k=h+1`$.

**If $`k=h\ge4`$**, put
```math
C=\frac2{D\sin\theta},\quad t=\cos(2\theta),\quad
m=\frac{\sin\theta}{\sin(3\theta)},\quad
v=-C(1-m)\cos(2(n+1)\theta),\quad g=C(1-m)\tan(2\theta).
```

**In both cases** the answer is
\[
 \boxed{\displaystyle
 M_N-C\sim
 \begin{cases}
 v\,t^N & v\ne0,\
 ```math
 2pt]
 \dfrac{g^2}{2C}N(t^2)^N & v=0 .
 \end{cases}}
 ```
The cosine vanishes exactly when its integer multiplier of $`\theta`$ is $`h\bmod D`$. All parameters come from roots of unity. For example at $`k=6`$, the class $`N\equiv0\bmod16`$ approaches $`1/2`$ from below with coefficient $`-\sqrt2/4`$ at $`\cos^N(\pi/8)`$. The next class $`N\equiv1\bmod16`$ approaches from above with correction $`N\sin^2(\pi/8)\cos^{2N}(\pi/8)`$.

## Why the rule works

The sign pattern specifies which Fourier coefficients can tie for the largest modulus. At each such direction, let $`A`$ be its overlap and $`B`$ its complex chart derivative divided by $`N`$. The squared maximum in the disk is
```math
|A|^2+N|B|^2+O_D(N^2\cos^N(\theta)|B|^2).
```
If $`B=0`$ the center itself maximizes there. Otherwise the motion of the maximizing factor can give the leading term when the radial correction cancels. This accounts for the $`N`$ factor. Sections 2–4 prove the reduction for arbitrary complex product factors, the estimate and a grouping algorithm that also works for general periodic algebraic phases of dyadic period. Sections 5–7 settle the tied directions including all four at three. Section 8 recovers the [X endpoints](base/base/README.md) and the [Y asymptotic](base/README.md).

**Additional result.** Section 9 proves a sharp uniform cutoff. As $`D\to\infty`$, the displayed equivalent has relative error tending to zero uniformly over $`D/2\le k<D`$ and $`N\ge\max(k,L_D)`$ exactly when
```math
\frac{\pi^2 L_D}{2D^2}-\log D-\log\log D\longrightarrow+\infty.
```
A class just one step from cancellation gives the necessity.

## Verification

* The [exact certificate and independent reader](checks/README.md) agree on all 1,488 classes for $`2\le k\le32`$. They give 650 negative corrections, 762 positive corrections with $`b=0`$, 68 with $`b=1`$, and eight plateau classes. All 1,872 complex center and slope pairs also passed a direct contraction check. The reader rejected ten corruptions.
* [Lean 4.33.1 with Mathlib](lean/README.md) verifies the local disk estimate, first-correction limit and exact plateau implication given the grouped identities. Seven axiom reports contain only propext, Classical.choice and Quot.sound. The global reduction, Fourier calculations, closed classification and uniform cutoff are paper proofs. There is no end-to-end Lean proof or external referee report for this result.
* The [quick search](PRIOR_WORK.md) found no previous general settlement. Priority is uncertain.

From this directory, the first command below queries one class. The other two replay the checks.

~~~sh
python3 -B checks/formula.py 6 18
systemd-run --user --scope -q -p MemoryMax=8G taskset -c 0-3 bash checks/replay.sh
FC="$HOME/lean/formal-conjectures" systemd-run --user --scope -q -p MemoryMax=8G taskset -c 0-3 bash lean/check.sh
~~~

See [CHECKPOINT.md](CHECKPOINT.md), [ESCALATION.md](ESCALATION.md) and [CONJECTURES.md](CONJECTURES.md) for the scope and status.

**Note on the §9 limit.** Convergence to the limit in (15) is only logarithmic: at D = 1024, z = 0 the ratio is 1.5186 against the limit 1.4053, while including the factor 1 + (log log D + z)/log D gives 1.5185.

**Remark: unrestricted products when the Fourier spacing shrinks (21 December 2026).** A follow-up run proved an explicit bound |M_N − V_N| ≤ (32/N)·√(1 + 4√π/d) between the unrestricted product optimum and an explicit finite Gaussian maximum, for every 2 ≤ k ≤ N. An independent referee found it correct, with the 1/N order genuinely attained (N(M_N − V_N) ≈ 0.02 along k = D/2). But the constant is about 300 times loose, so the bound is vacuous for every N ≤ 16. The method is a routine Gaussian/Taylor approximation, so we record it here as a remark, not as a separate result.
