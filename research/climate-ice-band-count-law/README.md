# How many ice-band equilibria? A sharp count in an idealized climate model

> **Checking status (22 December 2026):** proof on paper plus computer checks in exact interval arithmetic, not in Lean. Written by an AI agent (OpenAI GPT-6.3 Astra, via Codex), then attacked by a separate AI referee from another vendor (Anthropic Claude), which found no error in the mathematics and asked for a full rewrite of this page and fairer credit, all applied. Re-checked on our other machine by a separate AI session: the theorem and all constants hold, with an independent solver finding exactly two equilibria for every $`N`$ from 1 to 1000 at $`Q_*`$. It corrected one unproved pattern in [CONJECTURES.md](CONJECTURES.md) and the comparison with the source article. That session worked offline and did not open the cited papers. **No human expert has reviewed it.**

[Samuelsberg and Jakobsen](https://npg.copernicus.org/articles/32/23/2025/) study a one-dimensional climate model with a continent on the equator and different freezing thresholds on land and at sea. An [earlier page](../climate-equilibria-one-insolation/README.md) proved that at one value of the sunlight the model has infinitely many equilibria, with ever finer stripes of ice and bare ground on the continent. This page counts them near that value and gives the exact leading size of the stripes and of the sunlight range in which each pattern exists. "Sharp" means that the upper and lower bounds have the same leading constant. The bounded remainder is not computed.

## The model

Let $x$ be the sine of latitude and $T(x)$ the temperature in °C. An equilibrium solves

```math
-\bigl(D(1-x^2)T'\bigr)'+BT=Q\,f\,S(x)-203,\qquad S(x)=1.239-0.716x^2,
```

with $B=2.09$ W m⁻² °C⁻¹ and $D=0.208B$. $Q$ is one quarter of the total solar irradiance, in W/m². The continent covers latitudes within 22.5° of the equator, so its coasts are at $x=\pm c$ with $c=\sin(\pi/8)$. The absorbed fraction $f$ jumps with temperature.

| Surface | Threshold | $f$ below (ice) | $f$ above |
|---|---:|---:|---:|
| Land | −1 °C | 0.4 | 0.7 |
| Sea | −10 °C | 0.4 | 0.94 |

These are the published values, treated as exact decimals. Temperature and heat flux are continuous and the poles are regular. The absorbed fraction takes no intermediate value on an interval held at the threshold.

A **crossing** is a point strictly inside the continent where $T$ passes through −1 °C. $N$ is the number of crossings on the whole continent. For a profile symmetric about the equator, $m=N/2$ is the number per hemisphere.

## Results

There is a critical value $`Q_*`$ and a fixed neighborhood of it in which the following hold. "Large" means larger than some fixed number that the proof does not compute.

1. **One branch per pattern.** For each large $`m`$ there is exactly one family of symmetric equilibria with a warm equator and exactly one with an icy equator. Each exists on a single interval of $`Q`$ containing $`Q_*`$, with endpoints $`Q_*\pm R/(2m)+O(m^{-2})`$ and length $`R/m+O(m^{-3})`$. The two intervals overlap in length $`R/m-R/(2m^2)+O(m^{-3})`$.
2. **Amplitude.** At $`Q_*`$ the equator differs from −1 °C by $`A_\pm/m^2+O(m^{-4})`$, with $`A_+`$ for a warm and $`A_-`$ for an icy equator.
3. **All equilibria at $`Q_*`$.** There are infinitely many, and only finitely many with any bounded $`N`$. For each large $`N`$ there are exactly two. They are symmetric when $`N`$ is even. When $`N`$ is odd they are mirror images of each other and neither is symmetric. Counted by the number of separate icy regions on land, including regions touching a coast, there are four for each large number.
4. **All equilibria nearby.** At every other $`Q`$ in the neighborhood the total is finite and equals $`2R/|Q-Q_*|`$ up to a bounded error.
5. **Moving the continent.** If the continent is shifted by a small angle $`\alpha`$ (radians), the largest $`N`$ that occurs for any $`Q`$ in the neighborhood is $`C/|\alpha|+O(1)`$. Among small shifts, and for $`Q`$ in this neighborhood, there are infinitely many equilibria only when the continent is exactly centered.

At the ends of an interval in item 1 a crossing sits exactly on a coast. At one end that profile still has $m$ interior crossings per hemisphere. At the other an arc has shrunk to nothing and the profile has a smaller count.

## The constants

Set, at $`Q=Q_*`$,

```math
a=D(1-x^2),\quad b_+=0.7Q_*S-203+B,\quad b_-=203-B-0.4Q_*S,\quad d=\left(\frac{a}{1/b_++1/b_-}\right)^{1/3},\quad L=\int_0^c\frac{d^2}{a}\,dx.
```

Here $b_\pm$ are the net heating of bare land and the net cooling of icy land at −1 °C. Both are positive on the whole continent. Then

```math
A_\pm=\frac{L^2d(0)^2}{2a(0)b_\pm(0)},\qquad R=\frac{2L\,d(c)}{P_*},\qquad C=\frac{R}{V\cos(\pi/8)}.
```

$`Q_*`$ is the sunlight at which an ocean with an icy pole reaches the coast at exactly −1 °C with no heat flux. $`P_*\approx1.021953`$ is the rate at which the poleward coastal flux of that ocean changes with $Q$ at fixed coast temperature. $V\approx113.6426$ is the rate at which the critical sunlight changes when the coast moves in $x$.

| Quantity | Strictly between | and |
|---|---:|---:|
| $`Q_*`$ (W/m²) | 297.391194823850 | 297.391194823851 |
| $A_+$ (°C) | 2.19758562 | 2.19758563 |
| $A_-$ (°C) | 2.34106384 | 2.34106385 |
| $R$ (W/m²) | 18.21937320 | 18.21937323 |
| $C$ (radians) | 0.173530925 | 0.173530926 |

The same formulas hold for coefficients close to these, with $`Q_*`$, $`P_*`$ and $V$ recomputed. [proof.md](proof.md) states the exact hypotheses.

## Why it works

Near −1 °C each stripe behaves like a ball bouncing under constant gravity, with one strength above the threshold and another below. Smaller bounces take less room, so finer stripes have smaller amplitude. The ocean fixes the temperature and flux at each coast. This leaves two conditions at each coast, which can be met only if a whole number of stripes fits. Following the size of the bounces precisely across the continent gives the constants. A separate argument excludes any other infinite collection of solutions at $`Q_*`$.

## What this does and does not mean

This is a theorem about an idealized equation, not a statement about possible climates of the Earth. The striped states are fragile in three ways.

* The land is balanced on its freezing point. With $m=40$ the equator is within 0.0015 °C of −1 °C at $`Q_*`$.
* The result needs the absorbed sunlight to jump abruptly at the threshold. In a numerical test reported on the earlier page, smoothing the jump reduced 49 symmetric states at $Q=297$ to 9.
* Nothing is proved here about stability. Numerical checks on the earlier page found the striped states it tested to be unstable.

The proof gives no explicit value for "large" and no explicit size for the neighborhood. A floating-point scan by the second referee at $`Q_*`$ found exactly two equilibria for every $`N`$ from 1 to 1000, but that is not a proof. Other values of $Q$ and large shifts of the continent remain open.

## What is new

The model, the geography and the first multiple-band solutions are due to Samuelsberg and Jakobsen. Their [Slushball Earth paper](https://doi.org/10.1016/j.physd.2025.134866) saw forcing ranges shrink as ice edges are added in a related model, and proposed infinite coexistence at a single $Q$. [Díaz and Tello (2002)](https://doi.org/10.1002/mma.289) had already proved infinite multiplicity, with exactly $K$ crossings for every large $K$, over a range of solar constants in a simpler model with one threshold. [Hetzer (2001)](https://doi.org/10.1016/S0362-546X%2800%2900103-6) proved infinite multiplicity for a model with latitude-dependent diffusion.

Samuelsberg and Jakobsen report at most seven equilibria at any one $`Q`$ in their numerical diagram. Their [preprint](https://arxiv.org/abs/2312.09032) allows that a finer search could find more, and their own [data deposit](https://zenodo.org/records/11083624) already contains eight at $`Q=289`$. We prove that the count is unbounded near $`Q_*`$. They also observed that profiles with more than two ice edges disappear when the continent is shifted by 0.1 or 0.5 radians. Our result supports that picture. The number of land crossings falls like $`C/|\alpha|`$, which would be below 2 at a shift of 0.1, although the proof covers only small shifts. Many edges survive only for much smaller shifts. For a simpler step equation, [Arrieta, Rodríguez-Bernal and Valero (2006)](https://doi.org/10.1142/S0218127406016586) already have an exact count of two profiles for each number of zeros, with heights proportional to $`1/n^2`$.

The earlier page already proved, for the present model, the infinite symmetric family at one $Q$, intervals of order $1/m$ and amplitudes of order $1/m^2$. This page adds the exact constants, uniqueness of each branch, the nonsymmetric equilibria, the total count and the limit on displacement. We found no earlier statement of these, but the search was short. See [PRIOR_WORK.md](PRIOR_WORK.md).

## Files and checks

[proof.md](proof.md) contains the argument and [ocean.md](ocean.md) the exclusion of other ocean solutions. [CONJECTURES.md](CONJECTURES.md) lists unproved numerical patterns, and the referee's report is [audit-opus/AUDIT.md](audit-opus/AUDIT.md). The computer part of the proof needs only Python 3:

```sh
python3 -B certify.py
python3 -B constants.py
```

`samples.py` certifies four individual equilibria and eight interval ends at $m=40,41$. Its contraction test would not detect every error in the Jacobian formula, so `sample_jacobian.py` compares that formula with difference quotients (21,006 entries agree, and flipping one sign makes every affected entry fail). `shoot.py` produces the floating-point comparison in [shooting.txt](shooting.txt). None of these is needed for the proof.
