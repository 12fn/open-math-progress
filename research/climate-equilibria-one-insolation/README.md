# Infinitely many ice-band equilibria at one insolation in an idealized climate model

> **Checking status (22 December 2026):** computer-assisted proof with exact interval arithmetic, not in Lean. Written by an AI agent (OpenAI GPT-6.3 Astra, via Codex), then attacked by a separate AI referee from another vendor (Anthropic Claude), which found no error in the main results and asked for corrections to the credit and the physical interpretation, all applied. **Re-checked on our other machine** (22 December 2026) by a separate AI session, which found the same 48 states with its own solver. **No human expert has reviewed it.**

At exactly **297 W/m²** the symmetric Samuelsberg–Jakobsen model has **at least 48 equilibria**. At **one fixed forcing between 297.38 and 297.41 W/m²** it has **infinitely many**. Every profile constructed here is north–south symmetric and has finitely many ice boundaries.

A [second page](../climate-ice-band-count-law/README.md) counts the equilibria near that forcing and gives the exact leading size of the stripes.

## The question

In [*Effects of Symmetry in a Diffusive Energy Balance Model*, p. 31](https://arxiv.org/pdf/2312.09032#page=31), Samuelsberg and Jakobsen write

> With a higher resolution in the bifurcation diagram, there is a possibility that yet more solutions may exist within this regime.

Their [2025 article, §3, p. 27](https://npg.copernicus.org/articles/32/23/2025/npg-32-23-2025.pdf#page=5) reports that “the number of equilibria for any given Q is at most seven for ε = 0 and ε = 0.1” in discussing the numerical diagram.

The authors' own [data deposit](https://zenodo.org/records/11083624) already goes past seven. Eight of its ε = 0 files have a profile at exactly Q = 289 W/m², and these are eight different symmetric states. The deposit does not comment on this, and it is numerical evidence rather than proof. We therefore do not claim to be the first to find more than seven. What is added here is a computer-assisted proof, a much larger certified count at one Q, and a proof that at one Q the number is infinite. Table 1 and Eq. (34) are unchanged with ε = 0, and the question imposes no stability or monotonicity condition.

## What is proved

The continent spans colatitudes $3\pi/8$ to $5\pi/8$. The stationary equation uses the discontinuous albedos with freezing at −1 °C on land and −10 °C at sea. Temperature and flux match, including at coasts. Equilibria solve the equation on the open pieces and weakly across the joins, with regular poles. A coast-induced change of ice status does not count as a temperature crossing.

* At 297 the certified counts of crossings **per hemisphere** are 0 through 23 with ice at the equator, and 0 plus 2 through 24 with a warm equator. One profile thus has 48 crossings worldwide. The 48 profiles have disjoint equatorial temperature enclosures. Their area-weighted global means differ pairwise by more than 0.0005 °C. The article's deposited plotting code uses an unweighted average over colatitude, so these means should not be read against its Figure 2.
* There is a $`Q_*\in(297.38,297.41)`$ such that for **every sufficiently large integer $`m`$** both equatorial states occur with $`m`$ land crossings and one ocean crossing per hemisphere. This remains true for $`|Q-Q_*|\le b/m`$ with a uniform $b>0$. An upper bound of the same order holds locally for small oscillations matched to this ocean family. The interval locating $`Q_*`$ does **not** assert infinite multiplicity throughout the interval.

The first proof superposes exact solutions for prescribed albedo jumps. It uses interval contraction to place each unknown edge, then the maximum principle and concavity to certify the ice signs between edges. The second proof finds an ocean whose coast temperature equals the land threshold with zero slope. Small land oscillations turn faster as their amplitude shrinks. A continuous angle argument matches them to nearby oceans at the same forcing. The limiting constant land temperature is never counted as a solution.

## What this does and does not mean

This is a statement about an idealized equation, not a prediction that Earth has 48 or infinitely many possible climates. Most of these states are fine stripes of ice and bare ground on a continent held almost exactly at its freezing point. In the most striped ones the land stays within 0.008 °C of −1 °C and each stripe is about one degree of latitude wide.

Separate numerical checks, which are not part of the proof, indicate that of the 48 states only the fully frozen and fully ice-free ones are stable. The others would not persist under small disturbances. The large count also depends on the albedo jumping abruptly at the freezing temperature. With a smooth transition as steep as 5 per °C in a tanh profile, the same numerical search finds 9 symmetric states at 297 W/m² instead of 49. The infinite family relies on the exact jump.

## Verification and trust

This is a computer-assisted mathematical proof. The analytic argument and correspondence with the code are in `proof.md`. Verification uses Python 3.12 with its standard library only, offline, from the directory containing the distributed files. Run

```sh
python3 -B check_297.py
python3 -B check_limit.py
python3 -B mutate.py
```

The first checker reads `profiles.txt`, verifies all 48 profiles and prints the table reproduced in `temperatures.txt`. Equatorial labels have error less than $10^{-6}$ °C, mean labels less than $10^{-5}$ °C. Edge coordinates are box centers in $x=\cos\theta$ with radius $10^{-10}$. The second checker reads `limit.json` and verifies the inequalities for the limiting ocean and its derivatives. Both print PASS. The mutation test first requires both intact certificates to pass and then requires six damaged versions to fail for the expected reasons.

Both checkers use `bounds.py` for integer interval arithmetic and rigorous series tails. Neither imports the search code. Verification relies on the written analysis, the correctness of these short programs and standard Python arithmetic. There is no Lean formalization.

Optional reproduction of the search and diagram uses

```sh
python3 -B candidates.py > trial.txt
python3 -B check_297.py trial.txt
python3 -B diagram.py
```

The first command uses untrusted floating-point shooting. The last redraws `bands.svg` from the distributed certificates, showing one hemisphere per row. These are unnecessary for the proof.

## Limits and related work

There is no completeness claim at 297, and no proved stability classification, result for a smoothed albedo, or count for ε = 0.1. The list of 48 is known to be incomplete numerically. An independent search found a 49th symmetric state, with T(equator) ≈ −18.99733 °C, T(pole) ≈ −10.07356 °C, frozen land and two sea crossings per hemisphere. It has not been certified. The certified states coexist whether or not asymmetric branches exist.

We found no earlier proof, no count near 48 and no infinite family for this exact table and geography. The authors' data deposit already contains eight coexisting numerical states at Q = 289, and seven of the 48 states listed here at Q = 297.

Infinite multiplicity in this kind of model is not new. [Díaz and Tello (2002), "Infinitely many stationary solutions for a simple climate model via a shooting method"](https://doi.org/10.1002/mma.289), already prove it, with any large number of threshold crossings, for a range of solar constants in a simpler model with one threshold. Samuelsberg and Jakobsen's later [Slushball Earth paper](https://doi.org/10.1016/j.physd.2025.134866) proposes infinite coexistence at a single Q in a related model and leaves it open. The geography, the boundary integral analysis and the original configurations are Samuelsberg and Jakobsen's. [PRIOR_WORK.md](PRIOR_WORK.md) has the details. Unproved patterns are in [CONJECTURES.md](CONJECTURES.md) and the referee's report is [audit-opus/AUDIT.md](audit-opus/AUDIT.md).
