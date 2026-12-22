SOUND WITH FIXES

*[Note added for publication: this report was written on an earlier draft. Its corrections have been applied since. Some files it names are not published here, and RESULT.md is now [README.md](../README.md). The text below is unchanged.]*

The mathematics holds: I found no error in proof.md, the formula is exact, and the statement proved is the one conjectured in the preprint. The fixes concern one gap in the rejection tests, one missing credit and some internal wording.

## Required fixes

**1. checks/mutate.py never tests the upper-bound check.** Thresholds are only raised, so only the lower endpoint is challenged. I replaced the line `require(determinant(high,*args)[0] > 0, "upper bound")` in check.py with `pass`, and mutate.py still printed "original accepted, all 37 corruptions rejected". In mutate.py replace

```
            d[n][1][v] += 1
            yield d
```
with
```
            d[n][1][v] += 1
            yield d
            d = deepcopy(data)
            d[n][1][v] -= 1
            yield d
```
On a scratch copy this gives 52 corruptions, all rejected, and disabling the upper check is now detected. In RESULT.md replace "The mutation test changes individual root hints and thresholds, removes a pair and reverses root order." with

> The mutation test shifts individual root hints, moves each threshold both up and down, removes a pair and reverses root order.

**2. RESULT.md omits the authors' own threshold table.** Table 1 of the 2010 paper already lists numerical thresholds for every indivisible star with 3 <= n <= 10. Replace

> The authors also established the superstable subfamily. Their [2011 four-strut study](https://www3.eng.cam.ac.uk/~sdg/preprint/multi-stable-star.pdf#page=3) reports a numerical cutoff of 0.5. This suffices but overestimates the exact threshold for the prestress test.

with

> The authors also established the superstable subfamily, and their Table 1 lists numerical thresholds for all indivisible stars with \(3\le n\le10\). Each entry equals the exact value here rounded up to two decimals, for example 0.46 for \((4,1)\) and 0.32 for \((7,2)\). Their [2011 four-strut study](https://www3.eng.cam.ac.uk/~sdg/preprint/multi-stable-star.pdf#page=3) reads a cutoff of 0.5 from a plot, which is a coarser value for the same \((4,1)\) star.

**3. Internal wording.**

[Replacement text for a few sentences that named working files. All replacements are made on the published pages.]

**4. RESULT.md should say what the Lean theorem leaves to the prose.** Replace "The interpretation of the source's physical definitions is documented in the faithfulness note." with

> The Lean theorem numbers the nodes along the strut and cable circuit. The match with the paper's node labels and coordinates, and with its definition of prestress stability, is argued in the proof and the faithfulness note and is not formalized.

## What I checked

**Source.** I read the 2008 author preprint and the 2011 paper.
- The quotation is exact. It is the first part of a sentence that continues with the numerical evidence, whose ranges (100 and 1000) are evidently swapped in the preprint.
- Members match section 2.1: n struts N_i to N_(n+i), n "vertical" cables N_i to N_(n+i+v), 2n radial cables, and no centre member.
- Force densities match (9) and (11). The ring offset -pi/2 - phi follows from (2) and (12). "Indivisible" is gcd(n,v) = 1, and the range 1 <= v <= n/2 is the paper's.

**Definition of prestress stable** (preprint section 4.3, eq. (36)). The reduced matrix M K_G M^T must be positive definite on the infinitesimal mechanisms, with K_G = I_3 tensor E. It contains no member stiffness and no unilateral condition. The folder's version adds cable and strut inequalities, but proof section 2 shows that they force equality, so the two tests agree. The paper does not say that rigid motions are removed. They must be, or the minimum eigenvalue could never be positive. With them removed, my eigenvalues reproduce its Figs 7 to 9 and Fig. 4 of the 2011 paper by eye. So the folder proves what the paper conjectures.

**proof.md, line by line.** All of these are correct:
- uniqueness of the stress, inequality to equality, invariance under rigid motions, and the frame;
- (3), (4), (5), and the parametrization (6), whose 2n+1 nonrigid dimensions match the numerical rank;
- the mean modes (7) and the block (8);
- the worst mode. The determinant over 4 is affine in t = sin^2(theta/2) and positive at t = 0. Since t runs over sin^2(pi j/n) for j = 1..n-1, no mode is worse than t = B;
- the solution (2), and failure at equality through an explicit nonrigid zero mode;
- even n: v = n/2 is never coprime for n >= 3, and (2v,v) is coprime only for (2,1), which the paper excludes. For n = 3, A = B and h* = 0;
- monotonicity in v and n, the asymptotics, and the certificate polynomial and determinant.

**Independent numerics** (`frameworks.py`). I built the frameworks from the paper's (2) and (12) only, and took the stress from a numerical null space. For all 244 coprime pairs with 3 <= n <= 40:
- there is one self-stress and there are 2n+1 nonrigid mechanisms;
- the sign changes once on a 14-point grid around h*. Bisection then agrees with the formula to 3e-13 in the 225 pairs with h* > 0;
- the other 19 pairs were stable at all six sampled heights from 0.03 to 10;
- the sufficient bound c/sqrt(s) always worked.

**Differences from published numbers.**
- Table 1: all 11 numerical entries equal the exact threshold rounded up to 0.01.
- 2011 cutoff 0.5 for four struts: the exact value is 0.45509. At H/R = 0.48 the least eigenvalue is already +0.045, and at 0.5 it is +0.081. My curve has the shape of their Fig. 4, whose plotted zero lies near the dashed line at 0.5. The 0.5 is a coarse reading of the plot and not a different criterion.

**Lean.** It rebuilds on a scratch copy with only propext, Classical.choice and Quot.sound. `Star.tall` states: for n >= 3, 1 <= v, 2v <= n, gcd(n,v) = 1 and h > cos(phi)/sqrt(sin(phi)),
- multiplication by v permutes Z/n;
- sin(phi) > 0;
- the explicit coordinates satisfy the boundary balances and the listed length and angle identities;
- every velocity that satisfies the cable and strut inequalities and is not rigid has positive stress energy, with densities 2 sin(phi), -1, 1.

It does not state the exact threshold, necessity, stress uniqueness or asymptotics, and RESULT.md says so. Centre balance is proved in supporting lemmas and is not a conclusion of `tall`. The link between circuit angles and the paper's labels is prose only, and `label_bridge.lean` here proves it in a few lines.

**verify.sh.** It passes on the scratch copy. It fails, as it should, with a `sorry`, a broken proof, a halved height bound or a dropped coprimality hypothesis. Disabling the root check, the lower-bound check or the pair-completeness check in check.py is detected by mutate.py. Disabling the upper-bound check is not (fix 1).

## Optional remarks

1. Below h* the failure is physical. The bad motion changes no length to first order, so member stiffness contributes nothing and the tangent stiffness is negative along it for any elastic material and any prestress level. This could be added to RESULT.md. It does not cover h = h*.
2. Proof section 2 could say that "infinitesimal mechanisms" in (36) must exclude rigid motions, and that the figures confirm this reading.
3. PRIOR_WORK.md could credit Connelly and Terrell (1995), whom the source cites for the parent prismatic structures. The source says those have the same equilibrium positions and the same strut and vertical-cable forces.
4. The working notes list the centre-member family as open. `EXTENSION.md` here gives an exact criterion for it. For a fixed centre offset, height still stabilizes every indivisible star. If the offset is scaled with the height this can fail: for (10,1) with offset equal to height, stability holds only for about 0.4406 < H/R < 2.396.

## Not checked

- The published journal text. ScienceDirect returned 403 and I did not get access another way. So the journal numbering (section 4.4) and "tests through n = 1000" rest on the author's reading. The preprint has section 4.3 and the garbled ranges.
- The 2015 book, section 7.4, and the other later papers cited in PRIOR_WORK.md. The book's chapter page was not accessible.
- The prior-work search, beyond one web search that found no earlier proof. I did not revisit the listed boards, deposits and repositories.
- Nonlinear stability at h = h*.
- EXTENSION.md has had no independent review.
