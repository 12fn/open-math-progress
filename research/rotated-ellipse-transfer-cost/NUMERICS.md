# Size of the effect and independent checks

Avendaño, Martín-Molina, Martín-Morales and Ortigas-Galindo correctly describe the finite scan in their Fig. 4. On the authors' eccentricity grid with **exact degree** inputs at 5° intervals the largest numerical ratio using the lower cost formula is 1.5433 at $`e=0.9`$, 45°. Below 0.6 on the authors' eccentricity grid it is 1.0544 at $`e=0.5`$, 30°. These agree with the quoted rounded comparison. The [proof](PROOF.md) addresses the limiting regime. Here we also check which intermediates are elliptic, as required by the authors' (12).

The 55% figure is right for the plotted formula. At $`e=0.9`$ and rotations from 35° to 110° the cheaper formula in (30) corresponds to a nonelliptic orbit. Using only elliptic intermediates, the largest numerical ratio on the same grid is about 2.264, at $`e=0.9`$, 110°. Up to $`e=0.8`$ nothing changes.

**The practically relevant content is the table at fixed eccentricity, not the divergence.** Along the path in the theorem, ratios of about 5 or more need an apoapsis outside Earth's sphere of influence for a low periapsis.

## What the ratio means in practice

The entries below are the simple cost divided by the **lowest cost found** in an independent three-variable search. A ratio of 1.50 means the simple transfer costs 50% more, so switching saves one third of its velocity budget. The first column after eccentricity gives the exact fixed-eccentricity limit from (8) evaluated numerically. The angle columns are estimates. An asterisk marks use of the more expensive plus branch because the minus branch fails ellipticity.

| Eccentricity | Limit at 0° | 1° | 5° | 20° | 45° | 90° | 180° |
|---:|---:|---:|---:|---:|---:|---:|---:|
| 0.01 | 1.000 | 1.000 | 1.000 | 1.000 | 1.000 | 1.000 | 1.000 |
| 0.20 | 1.007 | 1.007 | 1.007 | 1.007 | 1.006 | 1.004 | 1.000 |
| 0.50 | 1.051 | 1.051 | 1.052 | 1.054 | 1.053 | 1.037 | 1.000 |
| 0.60 | 1.082 | 1.082 | 1.084 | 1.089 | 1.089 | 1.064 | 1.000 |
| 0.724 | 1.147 | 1.148 | 1.152 | 1.164 | 1.170 | 1.128 | 1.000 |
| 0.80 | 1.220 | 1.222 | 1.229 | 1.249 | 1.262 | 1.205 | 1.000 |
| 0.8182 | 1.245 | 1.247 | 1.255 | 1.278 | 1.293 | 1.232 | 1.000 |
| 0.90 | 1.450 | 1.453 | 1.468 | 1.511 | 1.852* | 2.165* | 1.000 |
| 0.9084 | 1.488 | 1.492 | 1.507 | 1.554 | 1.910* | 2.238* | 1.000 |
| 0.95 | 1.826 | 1.832 | 1.852 | 2.084* | 2.391* | 2.839* | 1.000 |
| 0.99 | 3.649 | 3.654 | 3.753* | 4.100* | 4.718* | 5.682* | 1.000 |

![Sampled ratios with the branch choice marked](map.svg)

[Full numerical grid](map.csv) · [Verified bounds](bounds.csv) · [Grid maxima and dimensional examples](summary.txt)

**Branch choice matters.** Using $`b^2=e^2-a^2`$, the minus branch requires $`a(1-a)<1-e^2`$. This holds at every angle below $`e=\sqrt{3}/2`$. At or above that eccentricity, exclude the closed interval between $`a=(1\pm\sqrt{4e^2-3})/2`$. At $`e=0.9`$ and 45°, for example, $`a\simeq0.3444`$, $`b^2\simeq0.6914>1-a\simeq0.6556`$. The formal minus ratio is 1.5433. The other branch gives 1.8520. This switch explains jumps in the map. The paper's numerical description of the formula comparison and the ellipticity question are distinct. The CSV contains both formulas, including the formal value where inadmissible. None of the 1° examples or the seven shrinking rotations needs a switch.

**Practical scales.** On the sampled low-eccentricity orbits through 0.2 the estimated penalty is under 0.7%. For a Molniya-like ellipse it reaches about 17% (numerical, near 40° rotation). At 1° it is 15% (certified between 14.8% and 17.0%, rounded outward). The [JPL Mission Planning Guide, §7.5.9](https://spsweb.fltops.jpl.nasa.gov/portaldataops/mpg/MPG_Docs/MPG%20Book/Release/Chapter7-OrbitalMechanics.pdf#page=47) gives an illustrative semimajor axis of 26,658 km and eccentricity 0.724. The [NASA MMS navigation paper, Fig. 5 and accompanying text](https://ntrs.nasa.gov/api/citations/20180003360/downloads/20180003360.pdf#page=4) gives radii in Earth radii of 1.2 and 12 for Phase 1, and 1.2 and 25 for Phase 2B. These give $`e=(r_a-r_p)/(r_a+r_p)=9/11`$ and $`119/131`$ respectively. Even with both branches admissible, the latter has a penalty near 50% for small rotations.

These are hypothetical 1° rotations at those scales. In the middle columns, directed interval arithmetic gives enclosing bounds on **the true ratio**, rounded further out below. The last columns give approximate velocity changes and coast times using the found solution.

| Geometry | Lower | Upper | Simple → found, m/s | Saving, m/s | Coast in original periods, simple → found |
|---|---:|---:|---:|---:|---:|
| Molniya-like | 1.1482 | 1.1693 | 35.36 → 30.80 | 4.56 | 0.94 → 0.80 |
| MMS Phase 2B-like | 1.4918 | 1.5818 | 41.33 → 27.70 | 13.63 | 1.05 → 0.85 |

The eccentricity in the second row is $`119/131\simeq0.9084`$. The rounded bounds hold for exactly 0.9084 as well. A single burn at an intersection of the two ellipses would cost about 70.8 and 82.8 m/s, so the simple transfer already saves half of that.

For illustration use a rounded Earth radius of 6378 km and $`\mu=398600`$ in km and seconds, with $`p=r_p(1+e)`$. Multiply the normalized costs by $`\sqrt{\mu/p}`$. The coast estimates use the near-symmetry observed in these solutions. For intermediate eccentricity $`g`$, semimajor axis $`A`$ and contacts at angular offsets $`\pm d`$ about apoapsis, the eccentric anomaly offsets are $`\pm E`$ where $`E=2\arctan(\sqrt{(1+g)/(1-g)}\tan(d/2))`$. By Kepler's equation the fraction of the original period spent coasting is $`(E+g\sin E)(A/A_0)^{3/2}/\pi`$, with $`A_0`$ the endpoint semimajor axis. Departure waiting time is excluded.

These scales illustrate potential savings. They do not describe maneuvers performed by those missions. In actual design the departure phase, permissible radii, coast time, perturbations and burn execution all matter. In particular the plus branch can pass near or inside a central body. Even a strictly elliptic solution here has no guaranteed surface clearance. The large ratios at 0.98 and 0.99 are stress tests. For fixed periapsis the apoapsis scales as $`(1+e)/(1-e)`$ and the period as $`(1-e)^{-3/2}`$. Along the proof path, the absolute saving goes to zero at fixed $`p`$ or fixed periapsis. For a periapsis radius of 7378 km around Earth:

| $`x`$ | Endpoint apoapsis, km | Simple → construction, m/s | Ratio |
|---:|---:|---:|---:|
| 0.2 | 724,000 | 41.7 → 17.1 | 2.4 |
| 0.1 | 2,940,000 | 5.2 → 1.05 | 5.0 |
| 0.02 | 74,000,000 | 0.042 → 0.0017 | 25 |

Already the second row is beyond Earth's Hill radius of about 1.5 million km, where the two-body model fails.

## Shrinking-angle test

Use $`x=2k/(k^2+1)`$ with $`b=(k^2-1)/(k^2+1)`$ and $`a=x^3`$. Write $`T=2x^4/b`$ and $`C_f`$ for the numerical result. The last two columns should tend to one. The simple example is feasible and asymptotically sharp, with room for finite improvements.

| $`k`$ | $`e`$ | Degrees | $`B/T`$ | $`B/C_f`$ | $`C_f/(2x^4)`$ | $`2xB/C_f`$ |
|---:|---:|---:|---:|---:|---:|---:|
| 5 | .924829 | 7.0542 | 1.1824 | 1.6134 | .793959 | 1.241067 |
| 10 | .980229 | .90773 | 2.4702 | 2.6780 | .941024 | 1.060601 |
| 20 | .995013 | .11431 | 4.9863 | 5.0874 | .985027 | 1.014948 |
| 40 | .998751 | .014315 | 9.9934 | 10.0436 | .996251 | 1.003732 |
| 100 | .999800 | .00091664 | 24.9975 | 25.0175 | .999400 | 1.000598 |
| 200 | .999950 | .00011459 | 49.9987 | 50.0087 | .999850 | 1.000150 |
| 400 | .999988 | .000014324 | 99.9994 | 100.0044 | .999963 | 1.000037 |

[Path runs](path.csv) and [interval output](certified.txt) distinguish rounded results from certified lower bounds. For instance the true ratio at $`k=100`$ is between 25.01745 and 25.53812. The construction alone gives over 24.9974.

## Search method [floating point]

[optimize.cpp](optimize.cpp) searches in polar coordinates independently of the proof. It uses neither the constructed orbit nor the source's polynomial solutions. Let the two longitudes be $`m+jd`$ with $`j=-1,+1`$ for departure and arrival, $`0<d<\pi`$. No axis is prescribed for their midpoint. Put $`c=\cos d`$, $`s=\sin d`$. Write the reciprocal-radius law of the transfer as

```math
q(\theta)=P+U\cos(\theta-m)+V\sin(\theta-m).
```

The two endpoint values are $`q_j=1+b\cos(m+jd)+ja\sin(m+jd)`$. They give $`V=(q_+-q_-)/(2s)`$ and $`P=(q_++q_-)/2-Uc`$. Search over $`(m,d,z)`$ with $`U=b\cos m+za/s`$ for conditioning. Require $`P>\sqrt{U^2+V^2}`$. For either angular momentum $`h=\pm1/\sqrt P`$, the radial and tangential velocities are $`(-h q',h q)`$ by differentiating the orbit law. At the contacts the transfer radial component is $`h(jUs-Vc)`$ and the endpoint radial component is $`b\sin(m+jd)-ja\cos(m+jd)`$. The objective sums lengths of the two polar velocity differences.

This includes antipodal directions. Exactly coincident directions require equal radii, and by the velocity triangle inequality cost at least $`2a`$, worse than the plus branch by (2). The search tries both senses on a deterministic 20 by 29 by 7 grid, refines sector winners by three-dimensional Nelder–Mead and adds ten prograde starts near the apsidal region. No equality of contact radii, burns or transfer orientation is enforced. Every returned winner was prograde and close to symmetric. This local search has no global convergence guarantee.

The 800 cases use 20 eccentricities and 40 rotations each, namely 0.01°, 0.1°, 1°, 2° and 5° through 180° in 5° steps. At 0.01° the numerical ratios agree with the fixed-eccentricity limit within 0.0001. At 180° they agree with unity within $`10^{-7}`$. Those are tests. A separate [brute-force program](brute.py) samples signed $`L`$ and both coordinates of $`S`$ directly. For each endpoint it intersects $`(LS-s_\sigma)\cdot t=1-L^2`$ with the unit circle, trying every contact pair and computing the actual velocity jumps. Coincident ellipses have minimum jump zero in the same sense or twice apoapsis speed in opposite senses. [Nine checks](brute.txt) found no cheaper grid sample. This coarse grid misses narrow minima, sometimes by over 40%.

## Certificate method [integer and rational computation]

[certify.py](certify.py) reconstructs a feasible orbit near each numerical answer, independently checking both contacts and costs in Cartesian coordinates. It also checks the construction on the seven rational inputs by exact fractions. The hypotheses are the angles and eccentricities specified above, including the two exact MMS fractions. For the path rows the integer $`k`$ determines the exact inputs. The printed angle and eccentricity in those rows are labels.

* All interval endpoints are integers in units of $`10^{-36}`$. Products use the minimum and maximum of four products, then floor and ceiling. Reciprocals require a positive interval. Roots use integer square roots with one upper unit added.
* For the angle grid, use $`\pi=16\arctan(1/5)-4\arctan(1/239)`$ (Machin's identity, obtained by tangent addition). Thirty alternating terms leave error at most $`1/(61\cdot5^{61})<10^{-36}`$ per arctangent. Taylor polynomials through degrees 48 and 49 enclose cosine and sine with an extra unit each since $`2^{49}/49!<10^{-36}`$ on these arguments.
* Pick rational half-angle tangents near $`m-\pi`$ and $`d`$ using the floating-point outputs. Any such choices define exact unit directions by $`((1-t^2)/(1+t^2),2t/(1+t^2))`$. Use the recorded decimal $`U`$ exactly. Solve for $`P,V`$ again from the two radii as above. This algebraic identity enforces contact exactly. Merely containing zero in a computed residual would not prove equality.
* Rotate $`(U,V)`$ by $`m`$ to get $`(X,Y)`$. Verify strict ellipticity and use $`L=\sqrt P`$, $`S=(-Y,X)/L`$ for the Cartesian check. The recomputed costs agree within relative $`10^{-6}`$ on every row. The lower endpoint of simple cost divided by this feasible cost is a lower bound on $`R`$. The other lower bound is 1 by feasibility of the simple choice.
* For (9), evaluate $`M`$ at an upper endpoint of $`b`$ by monotonicity. Bisect its cubic on $`[-1,0]`$ only when the sign is certified, then evaluate (8) on the enclosing interval. The CSV rounds lower bounds down and upper bounds up to seven decimal places. An empty upper column means (9) was inapplicable. There are 807 verified feasible comparisons and 508 two-sided bounds including the seven path rows. The upper bounds are sharp for small rotations and weak elsewhere. Upper divided by lower is below 1.02 in 97 rows and below 1.1 in 149, but above 2 in 182.

These checks do not use the optimizer as an oracle for optimality. The continuum result rests entirely on the hand proof.
