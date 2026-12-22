# All 23 exceptional heights of the vertical Hill family

*Later result: [two families exist at every resonance and every height](../hill-problem-every-vertical-resonance/README.md), including the heights left out here (22 December 2026).*

> **Checking status (21 December 2026):** solved and self-checked by one AI agent (OpenAI GPT, via Codex) in a deep run, then attacked by an independent, deliberately hostile AI referee from a different vendor (Anthropic Claude) with its own 384-bit integrator, plus a web prior-work audit. **Re-checked on our other machine** (21 December 2026) by a separate AI session. It read the tail lemma line by line and rebuilt it as a truncated double series: this matches direct integration to 6·10⁻¹³, and the largest bidisk-boundary entry it found was 5.5, against the 10⁸ bound. Its own zero search over heights 0.30–6.6 found exactly the 31 zeros at 23 heights. The 1,546 enclosures were not rerun there, and models.py was read only. Not checked by any human.

**What is new, prior work and verification (21 December 2026). Read this first.** This locates the exceptional set E left unlocated in our [elliptic-range result](../hill-problem-elliptic-range/README.md). For the vertical collision orbit of Hill's lunar problem, E has **exactly 23 points** (31 zeros of the 15 tests, counting coincidences), each a simple zero. Past the Krein collision at about h = 1.31808, no simple elliptic index returns. The indices become real again in (2.92766909, 2.92766910) and stay above 1 for every larger height.

**Prior work. Several of these events were already known.**
- **Rigorous interval bounds:** [Belbruno, Frauenfelder and van Koert](https://doi.org/10.1007/s10569-019-9882-8) ([arXiv:1811.05897](https://arxiv.org/pdf/1811.05897v1#page=15)), who call this the *polar orbit*, gave them for five of the events: the period-doubling at about 0.7607 and 1.3080, the degeneracies at about 0.8321 and 1.2831, and the collision at about 1.31808.
- **Numerical results:** [Aydin and Batkhin (p. 21)](https://arxiv.org/pdf/2410.21245v2#page=21) already describe eight of the 23 events: the four crossings of ±1 near 0.7607, 0.8321, 1.2831 and 1.3080, the collision at 1.31808046, the minimum value 0.8722 of the larger index, its maximum near height 1.16, and the minimum of the smaller index near 1.12. They say they cannot rule out further stability intervals. [Joung, Koh and van Koert (arXiv:2512.03849)](https://arxiv.org/pdf/2512.03849v3#page=20) recover the five events.

What we add is the complete list of 23 points, the global picture, and the return to real multipliers near 2.92767. After converting energy to height with their turning-point equation (height 2.92767 corresponds to energy about 3.944), this return appears to contradict one part of Observation 1 of the 2018 preprint (p. 16): "The orbit is elliptic for h < −1.03 and complex hyperbolic for h > 0.11". Their h is energy, and they note: "we have checked the statement for some finite intervals using interval arithmetic, we do not have a full proof that works for all energies." The observation closes their section on Hill's lunar problem, and they present it as based on numerical experiments, not as a theorem. Only "complex hyperbolic for h > 0.11" is affected, and only above energy about 3.944. The indices that return are real and above 1, so the orbit stays unstable, which agrees with their remark that the eigenvalues do not appear to return to the unit circle.

*Corrected 21 December 2026: an earlier version of this page said their observation concerned the restricted three-body problem and not Hill's problem itself. That was our misreading. It also credited Aydin and Batkhin with only one of the eight events.*

**What is rigorous.**
- **The finite range (0, about 512]** is a computer-assisted proof. It uses a validated Taylor integrator on GMP integer balls with Cauchy-majorant truncation bounds, rigorous interpolation in the parameter, and certified root isolation.
- **The unbounded tail** is rigorous *conditional on* a short paper-only holomorphy lemma (a bidisk bound of 10⁸) and on the interval-polynomial code in models.py. The referee checked that lemma's ingredients numerically but not line by line.
- **Lean** covers only ring identities.

**Verification.** An independent [Opus referee](audit-opus/AUDIT.md):
- re-derived the integrator's recursion and truncation bound;
- replayed all 1,546 enclosures byte for byte;
- placed its own 384-bit integrations inside every published enclosure;
- found exactly 31 sign changes on [0.06, 57], with all zeros inside the claimed brackets and no extra zeros on [0.002, 10⁵].

Unpublished.

**Computer-assisted theorem.** In the convention of [the base theorem](base/proof.md),
$h>0$, $\Gamma=2/h-h^2$, $\epsilon=h^{3/2}/\sqrt2$, the union $E$ of the
zero sets of the fifteen tests of its §5 has **exactly 23 elements**.
There are 31 individual zeros counting coincident tests separately.
Every vanishing test has a simple zero. No simple elliptic index ever
returns after the collision in $(1.31808046,1.31808047)$. The indices
become real again in $(2.92766909,2.92766910)$, at a common value
between 87 and 88. Both stay above one thereafter.

The [proof](proof.md) combines analytic estimates with integer interval
arithmetic. It includes a convergent two-variable representation in
the collision layer and an explicit bound for the entire unbounded tail.
Prior work (unpublished note) records the limited search. The companion resonance
condition depending on $q$ remains a separate exclusion.

## Simple elliptic arcs and rotations

Let $h_i$ denote the events numbered below. Write $\sigma<\tau$ for
the real indices and $u,w$ for their respective rotations
$\arccos(\lambda)/(2\pi)$. The full simple elliptic arcs are

| Index | Height intervals | Rotation in increasing height |
|---|---|---|
| $\sigma$ | $(0,h_4)$ and $(h_{18},h_{19})$ | $u$ increases on the first and decreases on the second |
| $\tau$ | $(0,h_6)$ and $(h_{16},h_{19})$ | $w$ increases to a strict maximum at $h_1$, then decreases on the rest of the first arc. It increases on the second arc. |

For the complement of $E$ cut these arcs at every intervening event.
There is **one rotation fold** at $h_1$ and **one simple inflection**
of the two-rotation curve at $h_3$. The graph of $w$ against $u$ is
strictly concave up to $h_3$, strictly convex from $h_3$ to $h_4$,
and strictly convex throughout $(h_{18},h_{19})$. At $h_{19}$ the
limiting graph slope is $-1$. The common index belongs to $(-1/5,0)$.
The other zeros of the symmetric curvature test have no two simple
elliptic rotations, except the fold where the curvature is nonzero.

## Certified isolators, coincidences and signs

The height column is the **lower endpoint of an open interval of
width $10^{-8}$**. Each such interval contains just the listed event.
The two P slope tests with slope $+2\epsilon$ are denoted by $S_+$,
the two with slope $-2\epsilon$ by $S_-$, and the two zero-slope
tests at C by $S_C$. Each symbol names **both blocks**. In the slope
rows the index label refers to the plus block (0,3). The minus block
(1,2) has the other index. In particular event 2 cancels the P1
first-order crossing velocity for $\sigma$.

The signs in a row apply **from that event to the next**, with the last
gap extending to infinity. The first row starts at zero. The three
groups give, in order, $\Delta,P(1),P(-1)$, then $S_+,S_-,S_C$, then
$D_l,K_s$. The four remaining signs, in order $M_{03},M_{12},N_{03},N_{12}$,
are always `-+-+`. At an event all unlisted tests keep their signs.
Letters $R,W,H$ indicate the factor responsible for a zero of $K_s$
as defined in the proof.

| Event | Height lower endpoint | Vanishing tests | Interpretation | Gap signs |
|---:|---:|---|---|:---:|
| 0 | 0 | outside domain | both elliptic | `+++ --- -+` |
| 1 | 0.58672266 | $D_l,K_s$ | maximum of $w$ | `+++ --- +-` |
| 2 | 0.66044938 | $S_+$ | P plus block $\sigma$ | `+++ +-- +-` |
| 3 | 0.71900864 | $K_s$ | inflection | `+++ +-- ++` |
| 4 | 0.76070116 | $P(-1)$ | $\sigma$ leaves at $-1$ | `++- +-- ++` |
| 5 | 0.82236823 | $K_s$ | $R=0$, only $\tau$ elliptic | `++- +-- +-` |
| 6 | 0.83211105 | $P(1)$ | $\tau$ leaves at $+1$ | `+-- +-- +-` |
| 7 | 0.85015968 | $K_s$ | $W=0$ | `+-- +-- ++` |
| 8 | 0.89756007 | $K_s$ | $H=0$, both hyperbolic | `+-- +-- +-` |
| 9 | 0.99041341 | $S_C$ | C plus block $\sigma$ | `+-- +-+ +-` |
| 10 | 0.99857226 | $K_s$ | $W=0$ | `+-- +-+ ++` |
| 11 | 1.11715535 | $D_l,K_s$ | minimum of $\sigma$ below $-1$ | `+-- +-+ --` |
| 12 | 1.11968579 | $S_-$ | P plus block $\tau$ | `+-- +++ --` |
| 13 | 1.14014397 | $K_s$ | $W=0$ | `+-- +++ -+` |
| 14 | 1.16406061 | $D_l,K_s$ | maximum of $\tau$ above 1 | `+-- +++ +-` |
| 15 | 1.25026401 | $K_s$ | $W=0$ | `+-- +++ ++` |
| 16 | 1.28311768 | $P(1)$ | $\tau$ enters at $+1$ | `++- +++ ++` |
| 17 | 1.29645492 | $K_s$ | $R=0$, only $\tau$ elliptic | `++- +++ +-` |
| 18 | 1.30802935 | $P(-1)$ | $\sigma$ enters at $-1$ | `+++ +++ +-` |
| 19 | 1.31808046 | $\Delta$ | collision, then nonreal | `-++ +++ +-` |
| 20 | 2.87525050 | $K_s$ | $R=0$, nonreal indices | `-++ +++ ++` |
| 21 | 2.92766909 | $\Delta$ | collision, then both above 1 | `+++ +++ ++` |
| 22 | 2.97598687 | $D_l,K_s$ | minimum of $\sigma$ above 1 | `+++ +++ --` |
| 23 | 3.50592559 | $S_+$ | P plus block $\sigma$ | `+++ -++ --` |

## Consequence for the shooting count

For $q>2$ let $N(q)$ count qualifying height–index pairs on the
entire positive axis as in [base §1](base/proof.md), including the
companion exclusion. There are 14 open pieces with their index
labels after the cuts. The two copies of the limiting collision
angle cancel in the summed variation, giving
$$
 \left|N(q)-\varphi(q)\big(1+2w(h_1)\big)\right|
 \le 4+14\big(2^{\omega(q)}+6q^{2/3}\big).
$$
Here $\omega(q)$ counts distinct prime divisors.

## Reproduction

Run from this directory on Linux with Python 3.11 or newer, a C++17
compiler, the GMP 6 runtime with the LP64 ABI, and the stated Lean
installation. No Python packages are needed.

```sh
./scope bash run.sh
```

This recomputes all 1,546 samples, replacing the local
[data](data/) files, then performs the isolation, cross-checks and Lean
supplement. The scope wrapper uses four cores and an 8 GB memory limit.
For a short replay from the supplied samples use

```sh
./scope python3 -B verify.py
./scope python3 -B crosscheck.py
./scope bash lean.sh
```

The short replay assumes the sample enclosures. The full replay
establishes them. The [verification log](verification.log) includes
the uncompressed signs in the order of the spectral triple, four
off-diagonal entries, six slope tests grouped in pairs, $D_l,K_s$.
The [redundancy checks](crosscheck.log) include agreement with the
earlier band data and the analytic large-height limit. The [Lean
4.33.1 check](lean.log) covers the algebraic identities in
[Factors.lean](Factors.lean). The entire result is a paper and
interval proof with that formal supplement.
