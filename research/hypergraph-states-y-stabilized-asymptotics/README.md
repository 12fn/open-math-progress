# Sharp Y rate and exact all-length optimum

> **Checking status (21 December 2026):** solved and self-checked by one AI agent (OpenAI GPT, via Codex) in a deep run, then attacked by an independent, deliberately hostile AI referee from a different vendor (Anthropic Claude) with its own numerics, plus a web prior-work audit. **Re-checked on our other machine** (21 December 2026) by a separate AI session with its own code: the box lemma re-proved with its own subdivision, and the optimum checked at nine (r, N) pairs. Not checked by any human.

**What is new, and prior work (21 December 2026).** [Nöller, Gühne and Gachechiladze (arXiv:2302.01695)](https://arxiv.org/abs/2302.01695) treat the 3- and 5-uniform Y-stabilized states, and write that "it seems natural to expect" their X-case estimate (28) "also carries over to Y-stabilized states" (checked against the arXiv text). **The exact value at each fixed length already has a finite algebraic characterization:** [Friedland and Wang (arXiv:1808.03864), Proposition 17 and Theorem 18(2)](https://arxiv.org/abs/1808.03864) give the complex spectral norm of a symmetric qubit tensor as a finite maximum. New here, for every r ≥ 4 (k = 2^{r−1} + 1, N = 2^r ℓ):
- **the sharp leading asymptotics** M_N − 1/2 ~ 3/4 − E_G ~ N(4 tan a/(D sin 2a))² cos^{2N} a, with a = π/D;
- **the identification of the global maximizer** for this family;
- **the Y-case analogue of their conjecture (28)**, strict, for every r ≥ 4 (Theorem 2).

**Theorem 2 also proves their expected Y version of (28), strictly, for every r ≥ 4 and every length.** It rests on a finite rational certificate, not on Lean. The asymptotic formula converges slowly (ratio 0.69–0.82 at r = 4, N ≤ 64; 0.9966 at N = 256), so do not use it at small N.

**Verification.** An independent [Opus referee](audit-opus/AUDIT.md) re-derived Theorem 1 (including arbitrary complex product states). Its own general product optimization matches the exact optimum to 12–15 digits at six (r, N) pairs. The certificate reader was written by the same agent, so the reduction to the box inequalities rests on the referee's reading. Unpublished.

**DONE.** The proposed equivalent holds for every fixed integer $`r\ge4`$. Write $`D=2^r,\ k=D/2+1,\ N=D\ell,\ \ell\ge1,\ a=\pi/D`$. With the state and unrestricted normalized complex product overlap of [TARGET.md](TARGET.md),
```math
\boxed{M_N-\tfrac12\sim\tfrac34-E_G\sim
N\left(\frac{4\tan a}{D\sin(2a)}\right)^2\cos^{2N}a.}
```

**Theorem 1 in [proof.md](proof.md), §§1–2, is a paper proof independent of computation.** It treats separately chosen complex factors by a symmetric multilinear argument. In the X basis both endpoints have overlap exactly $`1/2`$. The odd Fourier terms cancel there, but they give a nonzero slope. Moving a single common factor slightly away from the endpoint trades this slope against the quadratic loss from normalizing the factor. The gain therefore has twice the exponential decay rate of the source's bound.

More precisely, define
```math
B_N=\frac2D\sum_{1\le j<D/2,\ j\ \mathrm{odd}}\cos^{N-2}(ja).
```
The upper and lower estimates give $`M_N=1/2+NB_N^2+O_D(N^3B_N^4)`$. The lower witness uses X-basis bra coordinates proportional to $`(1,(-1)^{\ell+1}2B_N)`$.

## Every length, including the first

**Theorem 2 in [proof.md](proof.md), §§3–8, uses a finite rational certificate.** It proves the Y extension suggested by [Nöller, Gühne and Gachechiladze, p. 11](https://arxiv.org/pdf/2302.01695#page=11) strictly and gives the exact optimum. With $`\lambda_N`$ from [Eq. (29)](https://arxiv.org/pdf/2302.01695#page=10),
```math
0<M_N-\tfrac12<NB_N^2<\lambda_N,\qquad
\tfrac34-\lambda_N-\lambda_N^2<E_G<\tfrac34 .
```
For an algebraic prescription let $`\sigma=(-1)^{\ell+1}`$ and form the real polynomial
```math
P(z)=2^{-N}\sum_{j=0}^N\binom Nj(-1)^{\binom jk}
(1+\sigma z)^{N-j}(1-\sigma z)^j .
```
This is (1) before Fourier expansion. Let $`z_*`$ be the smallest positive root of $`(1+z^2)P'(z)-NzP(z)=0`$. Exactly one root lies in $`(0,3/(4\sqrt N))`$. Then
```math
M_N=\frac{P(z_*)}{(1+z_*^2)^{N/2}} .
```
The symmetric optimizing bra rays have X coordinates $`(1,\sigma z_*)`$ and $`(1,-\sigma/z_*)`$, normalized on each site. For example, $`D=N=16`$ gives $`0.61942073125227<M_N<0.61942073125228`$. See [certified intervals](checks/values.txt).

**Uniform refinement.** Section 9 proves that even with varying $`r\ge4`$, if $`N/D^2\to\infty`$, the leading term $`L_N=4N\cos^{2N-4}(a)/D^2`$ satisfies
```math
M_N-1/2=L_N-(4/3+o(1))N\tan^2(a)L_N^2 .
```
This refinement uses Theorem 2.

## Verification and scope

The [integer subdivision](checks/boxes.py) and [independent rational reader](checks/read.py) verified [6,638 boxes](checks/tree.txt) covering continuous ranges of radius and coefficients for all lengths. The reader uses Bernstein polynomial bounds and rejected eight corrupted versions. Separate exact calculations agreed on all 17,727 coefficients of the 63 states through $`N=512`$. These examples play no role in extending the proof to larger lengths.

Reproduce from this directory with Python 3 and the standard library.

```sh
systemd-run --user --scope -q -p MemoryMax=8G taskset -c 0-3 bash checks/replay.sh
```

[Verification notes](checks/README.md) give the certificate specification. There is no Lean formalization or independent external referee report for the Y proof. [PRIOR_WORK.md](PRIOR_WORK.md) records the quick search, which found no prior settlement. See [CHECKPOINT.md](CHECKPOINT.md), [CONJECTURES.md](CONJECTURES.md) and [ESCALATION.md](ESCALATION.md) for status and scope.
