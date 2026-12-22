# Hostile re-audit: repaired proof of Theorem 20

22 December 2026. Target: `theorem20.md` (1075 lines), published here as `../proof.md`.
One AI referee trying to break it. This is not a formal proof and not a human referee report.

## Verdict

**Theorem 20: SOUND.** I read every line once closely, redoing the algebra, then once more faster. I found no false step and no missing step that needs a repair. G1-G5 are closed.

The claim that survives is: an absolute, ineffective constant C such that there are at most Cn **distinct** real equilibria when all sites lie on one line. It covers degenerate equilibria, every force centre and all positive masses. It is not a bound counted with multiplicity, and it says nothing about general planar sites.

"SOUND" means one hostile reader found every step correct. The argument is long and delicate, and a human expert should read it before it is called established.

| Part | Verdict |
|---|---|
| §1.1 identities (1), (37), (40) | SOUND, also checked numerically |
| §1.2 extension operator, (50)-(53), (83), (84) | SOUND |
| §1.3 gap descent (2), (70), (87), bottom disks | SOUND |
| §1.4 energy (85), (86), (88), (89) | SOUND |
| §2.1 axis, one lower root, at most 2 low roots per gap | SOUND, also checked numerically |
| §2.2 O(n) occupied squares | SOUND |
| §3.1-3.2 normalization, (9), (20)-(22), compactness reduction | SOUND |
| §3.3 real contact, (HI), bounded density | SOUND |
| §3.4 (17) and the mass-removal count | SOUND |
| §3.5 density on exceptional graphs, (28) | SOUND, also checked numerically |
| §4.1-4.2 forest, (80), (81) | SOUND |
| §4.3-4.4 windows, penalties, (65), (47) | SOUND |
| §4.5 (66), (67), (82), (69) | SOUND |
| §5 (91)-(97), uniqueness | SOUND |
| §6 packing (99)-(102), (106) | SOUND |
| §7 boundary exclusion (103), (104), (107) | SOUND |
| §8 deficit E, (105), (108), Green's identity | SOUND |

## The five old gaps

| Gap | Status | Why |
|---|---|---|
| G1, lower bound (87) | CLOSED | The disk D' uses the same weights on the same opposite set, so the two derivatives agree literally on the overlap. The correction there is d h^(-51/100) = O(h^0.48) = o(1). Bounded M' is treated separately through the atom background. Depth <= 4h takes a fixed number of three-circles steps. |
| G2, one extension operator | CLOSED | It is one linear, convex rule fixed on the opposite set, independent of the free variable and its disk. §5.2 leaves that set only by integrating the actual mixed derivatives. |
| G3, absorption in (89) | CLOSED | The full Laplacian is displayed. I re-derived it and checked it numerically. |
| G4, smoothing and support of E | CLOSED | Bumps live on their own graphs. Threshold K gives (93) with eta/2, so E vanishes near the eligibility edge. The tube interpolation finishes inside the tube. |
| G5, "exactly as before" transfers | CLOSED | (81) is proved in place with its factor beta. h is defined once, in (82), and (69) is verified for that h. |

## The points most likely to hide an error

- **Uniform constant.** Constants are fixed along one contradicting sequence. n enters only through O(n) squares, N_B = o(k) and 1/h = o(k). Lower bounds on radii "for each fixed array" are used only for finiteness and compact support, never as a rate.
- **Offset to 0.** This is beta -> 0. (65), (81) and §7 assume no rate for beta, including beta much smaller than h.
- **Offset to infinity.** This is kappa -> 0. T = 3 kappa/2 + i beta/(z-w) stays away from 0.
- **Colliding or escaping sites.** Handled by weak compactness on the compactified line, with an atom at infinity allowed, plus the mass and representative penalties.
- **Branch cuts.** The Rolle arguments in §2 are real-variable on one real branch. The argument-principle counts in §6 are for functions holomorphic on the whole enclosed disk. Continuations across real gaps agree on overlaps.
- **Curves of equilibria.** Excluded, not assumed away. The proof bounds every finite selection.
- **Multiplicity.** Only distinct zeros are used, in the Blaschke step. No simplicity is assumed.
- **Zeros on the line.** For b > 0 there are none. For b = 0 there are exactly n+1, plus at most 2 off it.

Editorial only: the introduction could say outright that multiplicity is not counted.

## Numerics (my own code)

**Counts.** `count.hpp` is a full-plane quadtree with exclusion, uniqueness and Morse tests. It has no outward rounding, so it is evidence and not a certificate. `run.cpp` ran random plus hill-climb search over 9,676,722 configurations with offset b in [e^-9, e^6]. There were 0 unresolved cases, 0 Morse mismatches, 0 wrong lower-root counts and 0 failures of y <= d <= sqrt(101) y.

| n | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10 | 11 | 12 |
|---|---|---|---|---|---|---|---|---|---|---|---|
| most equilibria found | 5 | 8 | 11 | 14 | 17 | 18 | 21 | 24 | 27 | 26 | 33 |
| 3n-1 | 5 | 8 | 11 | 14 | 17 | 20 | 23 | 26 | 29 | 32 | 35 |
| most low roots in a gap (bound 2) | 2 | 2 | 1 | 2 | 1 | 1 | 2 | 1 | 1 | 1 | 1 |
| occupied squares / n, side factor 0.05 | 2.00 | 2.33 | 2.50 | 2.60 | 2.67 | 2.43 | 2.38 | 2.44 | 2.60 | 2.27 | 2.67 |

Nothing exceeds 3n-1. The earlier audit found 23 at n=8, so the shortfalls from n=7 up are at least partly search limits. 3n-1 is only an observed ceiling, not a proved bound.

**Exceptional limit.** `except.cpp` discretises the continuum law of §3.5, the one place the proof has to fight, for n = 4 to 64 (1,920 arrays, all usable). The most found was 71 at n=64, with ratio at most 1.16 for n >= 24.

**Lemmas.**

| Check | Result |
|---|---|
| (1), (5), (6), (9), (21), (40), (HI), L_zz rule, reflection symmetry, pair sum for D | residual <= 1e-37 at random points, 40 digits |
| (28), both equations, by quadrature | error < 1e-4; moment identities exact for j < 12 |
| §3.5 vertical law, vertical force | error < 2e-21 |
| (89), Laplacian formula against finite differences, 200 cases | relative error 5e-7; inequality held in all 4,000 cases with C = 4 |
| (2), bisector projection at z' | minimum 0.711 over 20,000 trials |
| (65), (47), beta from 1e-4 to 1e-150 | tau/beta^1.5 between 0.06 and 0.69; sign in (47) held at every sampled wall point |
| (52), (53), (83) on synthetic arrays, 160 samples | constants at most 0.96, 0.006, 0.002; fixed point independent of the start |
| §6.3 second jet; nested grids; interval penalty >= 2; Re v/(d+v) >= 1/2 | all hold |

Limits of these checks:

- **(87).** I tested a simplified model: positive masses chosen by least squares to make the kernel sum small. The log of the ratio was -10.7, -19.1, -27.9 at d/h = 1, 2, 3, which fits exp(-C d/h). From d/h = 4 the solver hits its precision floor and shows nothing.
- **Extension test.** It used inverse-square convex weights, not the Whitney weights of the text. My first run flagged 31 of 160 samples as non-convergent. That was my stopping tolerance (1e-15). Every iteration reaches 6e-14 or better.
- **Not tested numerically.** (17), (81), (86), (99)-(100), (105) and (107) rest on reading alone.
- Numerics at this size cannot confirm a linear law or an unknown constant.

## Not read closely

- `proof.md`, the 830 KB original: not read. My verdict covers `theorem20.md` as a standalone text, not its match with the original.
- `CHECKPOINT.md`, `README.md`, `lean/`, `checks/`, `base/`: not read or run.
- Every other numbered theorem: NOT CHECKED.
- Novelty and prior work: NOT CHECKED.
- I read `CHANGES.md` (a list of the repairs, not published) and the earlier audit (also not published) first, so this is not a blind review.

## Commands

`S` is a scratch directory; `$S/v` is a Python venv with mpmath, sympy, numpy and scipy. At most two heavy jobs ran at once; the short Python checks ran without a memory cap. The two searches ran in the background.

```
g++ -O2 run.cpp -o $S/run ; g++ -O2 except.cpp -o $S/except    (optimisation flags may have differed)
$S/run 90 > run.txt
timeout 1500 $S/except > except.txt
$S/v/bin/python lemmas.py > lemmas.txt
$S/v/bin/python local.py  > local.txt
$S/v/bin/python ext.py    > ext.txt        (first run kept in ext-tight-tol.txt)
```

## Suggested public wording

> We give a proof that there is an absolute constant C such that, for n >= 2 positive point masses on a line in the plane, the equation X - O = sum m_i (X - c_i)/|X - c_i|^3 has at most Cn distinct real solutions, for every choice of centre O, masses and positions. Degenerate solutions are included but not counted with multiplicity. The constant is not computed, and the argument does not provide one. The case of sites not on a line remains open here. The proof was AI-generated and has been checked line by line by AI referees. It has not been formally verified or reviewed by a human expert.

Do not write "verified", "3n-1", "linear bound for planar equilibria" without "collinear sites", or "counted with multiplicity".
