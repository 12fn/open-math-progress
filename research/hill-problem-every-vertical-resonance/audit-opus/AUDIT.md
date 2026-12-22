# Hostile referee report: symmetric branches at every vertical Hill resonance

> *This report was written on an earlier draft. Its required corrections have been applied since. Some files it names were working files and are not published here; `RESULT.md` is now `README.md`.*

22 December 2026. Referee: Claude Opus (AI). The author is also an AI (an OpenAI model).
This is not a human or journal referee report.

## Verdict

**SOUND WITH FIXES.** I found no mathematical error. Every number I recomputed
with my own code agrees with the certificate. The fixes are one real gap in the
verifier's coverage check (the present data and ranges are correct, but shrinking
the scan range is not detected) and wording on scope and provenance.

| # | Claim | Verdict |
|---|---|---|
| 1 | Moving section, quartic integral, circle averages A, B, C | SOUND |
| 2 | 4AC-B^2<0 on both two-mode arcs | SOUND (interval proof, spot-checked at 9 heights) |
| 3 | Simultaneous return, ordinary case, including a zero of one detuning | SOUND |
| 4 | Angle-sum resonance u+w=1/2; quarters; equal rotations | SOUND |
| 5 | Third harmonics with a mixed tangent | SOUND |
| 6 | Hyperbolic or parabolic companion (events 4 and 18) | SOUND |
| 7 | Fold of the rotation (event 1) | SOUND; one clarity edit |
| 8 | Lost P1 velocity (event 2) | SOUND |
| 9 | Repeated elliptic index (event 19) | SOUND |
| 10 | Symmetry table, least period, distinctness, nonplanarity, no collision | SOUND |
| 11 | Interval arithmetic and error constants | SOUND |
| 12 | Coverage of the slabs | SOUND as shipped; **verifier needs FIX 1** |
| 13 | This settles the local form of the Aydin-Batkhin conjecture | SOUND WITH FIXES (scope, FIX 2) |
| 14 | Statements about the base pages | SOUND WITH FIXES (status wording, FIX 3) |
| 15 | Novelty | NOT CHECKED beyond the arXiv source |

## 1. Proof reading

I read proof.md in full with the parts of base/ it cites, and re-derived the main steps.

* **Which harmonics survive.** For a quartic average the possible extra relations are
  4u=1, 4w=1, u+w=1/2, u=w, 3u=+-w and 3w=+-u mod 1. Orders q=3 and q=4 add
  nothing outside this list for the integral used. q=4 changes the selected mode's own
  coefficient, but only the companion's detuning is needed. My own scan of u(h), w(h)
  finds exactly the relations the author certifies: 4u=1 near h=.6095, 3w=u near .6020,
  3u+w=1 near .6692, 3u-w=1 near .7091, u+w=1/2 in (.7497,.7605), 3w=u near 1.3083,
  3u-w=1 near 1.3123, 3w+u=1 near 1.3161 and 4w=1 near 1.3177. No u=w before event 19.
* **Two elliptic modes.** The Lagrangian projection gives two scalar equations. If both
  detunings vanished, 4AC=B^2 would follow, so at least one is nonzero. A zero of the
  other leaves a cubic with nonzero leading term. The Puiseux root is real and simple.
* **One elliptic, one not.** A hyperbolic companion never satisfies the linear shot. The
  parabolic companion matters only at events 4 and 18 with q=2 mod 4, and is handled.
* **Third harmonics.** The driver has order q and q>12. The reduced cubic has a certified simple
  root. The clearance tests cover every phase.
* **Fold.** Dividing the two equations by s^3 and s^2 is right. The two roots +-t are one curve
  under s to -s, so they do not create an extra family and are not claimed to.
* **Event 2.** The fifth-order calculation needs only frequencies 1, 3 and 5. The third-order
  velocity term is nonzero, so the hit is still a normal crossing.
* **Event 19.** The analytic matrix-function argument gives a rank-one kernel and a simple
  zero. No eigenvector is differentiated at the collision.
* **Least period and distinctness.** For odd q an extra vertical reflection would force a
  shorter return. For even q the two families have different hit types. Nonplanarity uses
  more than six zeros of a degree-three trigonometric polynomial, valid since q>12 there.

I looked for a division by a vanishing quantity and an implicit-function step at a
degenerate point. I found none that is not dealt with.

## 2. Independent computation

My code is in indep/: an order-34 Taylor integrator in quad precision, sharing no code
with the author's.

**Coefficients.** At h=.05, .2, .425, .6, .66044938, .75, 1.309, 1.3125 and 1.317 the
determinant 4AC-B^2 is negative (from -5.9e-12 to -2.2e3). The h=.425 values lie in the
author's band. s1 changes sign between h=1.3125 and 1.317, as the author says. Near events 4
and 18 my s1 and s2 tend to the certified values (-86.86, 37.29) and (-161.45, 404.28).

**Event constants.**

| Quantity | Mine | Certified |
|---|---|---|
| Event 2 dimensionless velocity cubic | 3.960749 | [3.960257, 3.961241] |
| Event 1 weight Omega | -1.20986189 | [-1.209863, -1.209861] |
| Event 1 self coefficient | .50390340 | [.503902, .503904] |
| Event 19 discriminant slope in e | -51.09, simple zero | nonzero |

**Third-harmonic roots.** All six are inside the certified brackets.

| Relation | h | Mine | Bracket |
|---|---|---|---|
| 3u+w=1 | .669217 | .07614 | [.0742, .0781] |
| 3u-w=1 | .709128 | .21198 | [.2031, .2188] |
| 3w=u | .602005 | 6.73e-6 | [3.8e-6, 7.6e-6] |
| 3w=u | 1.308293 | -.04934 | [-.0508, -.0469] |
| 3u-w=1 | 1.312279 | -.52224 | [-.52246, -.52197] |
| 3w+u=1 | 1.316088 | -1.30274 | [-1.3125, -1.2969] |

**Orbits found by shooting.** Both families were found in every case below, with closure
of 1e-26 or better, no earlier return, and exactly the reflections in the table.

* First index u: 1/3, 1/4, 1/5, 2/5, 1/6, 1/8, 3/8, 2/7, 3/10, 5/12. On the upper arc, 1/3
  with u, and 1/5 and 1/4 with w.
* Near a double resonance: 4/13 at h=.669234, where 13w=1.0007, and 9/37 at h=.601574,
  where 37w=3.0048. Also 5/14 at h=.709214, where 14w=.9946. There the companion ratio follows
  my reduced two-mode cubic from -.006 at amplitude .003 to .30 to .32 at amplitude .03, for
  both families, towards the certified mixed tangent .212.
* Near the fold: w=10/123 on both sides (h=.578627 and .594736), and 3/37 at h=.607647.
  The quantity ((e-e1)^2-(e*-e1)^2)/s^2 is .286 and .328 on the two sides at s=.01.
  The fold formula predicts .3065 at the fold itself.
* Near event 2: 17/57 at h=.66041175. The measured velocity cubic there is 3.95354, and the
  forced linear solve gives 3.953539.
* Near event 19: u=11/40 (1.1e-8 below in h) and w=14/51 (6.4e-8 below).
* Without regularization: six orbits (q=3 both families, then 4, 5, 6, 8) integrated in the
  plain Hill equations with DOP853 close to 1e-9 or better. The energy matches to 1e-15.

## 3. Interval certificate

Arithmetic rounds outward in both C++ and Python. I checked the disk radius, quadrature
remainder, interpolation node bound and derivative bound. The disk bounds 10^13 and 10^33 hold
with room: from the stated formula and the proof's majorant I get entry bounds 40, 2.5e3 and 2.2e5,
then about 1.2e11 and 5e29. The slabs abut and the end points
pass events 4, 18 and 19 correctly (e=.46915<.47, 1.05781>1.057, 1.07003<1.071).

A full rebuild took about 3 minutes. It reproduces all six data files, verification.log and
checks.log byte for byte.

**Mutation tests** (mut/run.sh, mut/mut.log). "Caught" means a nonzero exit.

| Mutation | verify | checks | crosscheck |
|---|---|---|---|
| None (control) | pass | pass | pass |
| Map entry in slab 3 shifted by 2^-8 or 2^-20 | caught | caught | caught |
| Same entry shifted by 2^-45 | missed | caught | missed |
| Quartic coefficient, slab 3, shifted by 2^-10 | caught | caught | missed |
| Quartic coefficient, slab 5, shifted by 2^-10 | no result in 8 min (normally 8 s for everything), stopped | missed | missed |
| Row deleted, rows swapped, or slab file deleted | caught | caught | caught |
| Sign of the whole quartic | caught | caught | caught |
| Sign of B, sign of C, or sign of the reversal | caught | caught | missed |
| Sign of the h0 term in E | missed | caught | missed |
| Sign of the theta-dot weight | caught | missed | missed |
| **Slab 4 dropped from the loop** | **missed** | **missed** | missed |
| **Slab 4 stopped at e=.46, before event 4** | **missed** | **missed** | missed |

The last two still print the final PASS line. Only comparison with the stored
log shows the difference. The end-point assertions in verify.py use typed constants that
are not connected to the range actually scanned. The shipped range is right, so the theorem
is unaffected, but the check does not test what it appears to test.

The short replay (--check) trusts the data files. A small edit to a data file can pass
verify.py. Only the full rebuild tests the enclosures themselves.

## 4. Source and base claims

I read arXiv:2410.21245v2, section 2.4.2. The conjecture prints subscript 2, but the paragraph
before it and its closing sentence use reflections 1 and 3. Reading 2 as 3 is well supported
and TARGET.md is fair. The apex and collision locations match the table row by row. The
paper also makes remarks for q=1 and q=2, which this theorem does not treat.

What the page says about base/ agrees with the base RESULT files. The base audits, also by
an AI, are "sound with gaps", with no mathematical error found.

## 5. Required fixes

**FIX 1. Connect the end-point checks to the scan.** In scan.py replace the start of
`intervals` with

```python
def limits(i):
 a,b=slabs[i]
 if i==0:a=Q(0)
 if i==4:b=Q(47,100)
 if i==5:a,b=Q(1057,1000),Q(1071,1000)
 return a,b
def intervals(i):
 x=scaled_x(i,box(*limits(i)))
```

and in verify.py replace the three integer assertions with

```python
 r=[limits(i) for i in range(6)]
 assert r[0][0]==0 and all(r[i][1]==r[i+1][0] for i in range(4))
 # e^2=h^3/2, so h<h(e) is the same as h^3<2e^2
 def below(h,e):return h**3*e.denominator**2<2*e.numerator**2*10**24
 assert below(76070117,r[4][1])
 assert not below(130802935,r[5][0])
 assert below(131808047,r[5][1])
```

I tested this in a copy. The log is byte-identical on the shipped data, and moving either
tested end point now fails (.47 to .46, and 1.057 to 1.058). Also publish SHA-256 sums of the six data files and
have run.sh compare the new log with the stored one.

**FIX 2. Scope, in RESULT.md.** After "using its two vertical planes." add:

> The paper prints reflection 2 in the conjecture. We read it as 3, in line with the
> paragraph before it and its closing sentence. The theorem covers q>2 only, not the paper's
> remarks for q=1 and q=2. It proves that the two families exist near the vertical orbit. It
> does not count all nearby families or follow them globally. Heights above event 19 have
> no such index, so the statement says nothing there.

**FIX 3. Status, in RESULT.md.** Replace the last two sentences with:

> The proof uses the supplied base results as lemmas. Those are also computer-assisted and
> have had AI audits only. These commands recheck the new work only. An AI referee
> read this proof, rebuilt the certificate and found sample orbits with separate code, and
> found no mathematical error. No human expert has refereed it, and there is no end-to-end
> formal verification.

**FIX 4. Prior-work heading, in TARGET.md.** "Vertical Hill resonances — TAKEN" contradicts
the text under it, which found no settlement. Replace with:

> ## 3. Vertical Hill resonances — no settlement found (target assigned) · 2026-12-22

**FIX 5. Data trust, in RESULT.md.** After the `--check` command add:

> The short replay trusts the supplied data. Use the full replay to test the enclosures.

Optional edits:

* proof.md, event 1. After "relabel it first." add "So $\theta_1$ and $A$ below belong to the
  larger index, which the code stores as mode 2 with coefficient $C$."
* proof.md, event 2. Say that the cubic constant belongs to the event height only. It changes
  by about 200 per unit of e nearby.
* RESULT.md. Note that at 3w=u near h=.6020 the certified mixed ratio is only about 1e-5. The
  tangent there is mixed in name only.

## 6. Not checked

* The base lemmas were read and spot-checked, not re-proved from scratch.
* No formal verification. I trust Python integers, GMP, the compiler and the LP64 GMP layout.
* No orbit exactly at a double resonance was computed. None is known to exist at a rational
  pair, so I tested near misses. Some searches seeded on the upper third harmonics moved
  to another branch at finite amplitude; this neither supports nor contradicts the theorem.
* The prior-work search was not repeated, and I read the arXiv version, not the journal version.
