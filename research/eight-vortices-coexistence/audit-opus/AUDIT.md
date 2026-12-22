**SOUND WITH FIXES**

> *This report was written on an earlier draft. Its required corrections have been applied since. Some files it names were working files and are not published here. `RESULT.md` is now `README.md` and `PRIOR.md` is now `PRIOR_WORK.md`.*

> *The referee is an AI model (Anthropic Claude). Notes in square brackets were added for publication. They stand in for replacement texts that are now in the pages themselves.*

# Referee report: two stable eight-vortex patterns on the sphere

I found no error in the theorem, the proof, the certificate or the checker. Every enclosure in RESULT.md's two tables, and the energy crossing, was reproduced by unrelated code. The coexistence at mu = 3.12, and on almost all of F < mu < P, was re-proved in ball arithmetic with a different formulation. The required fixes concern the quotation, a missing prior source, one unexplained mismatch with the paper, and wording. No fix changes a mathematical statement.

## Required fixes

**1. RESULT.md, the quotation.** It stops mid-sentence with no ellipsis and drops the authors' reason. RESULT.md also never says what becomes of the conjecture. [Replacement with the full sentence, and with the statement that the result supports and refines the conjecture. Applied.]

**2. RESULT.md and PRIOR.md, missing prior source.** Tobias Dirksen's 2012 master's thesis is not cited. It computes 43 relative equilibria of eight identical vortices on the sphere, four with no symmetry at all, at one fixed speed. Its C = 1 is ω = 1/2 in the present units. It says stability is "still undetermined". It does not anticipate the theorem, but it is earlier numerical evidence for asymmetric N = 8 solutions. [Citation text. Applied.]

**3. RESULT.md, mismatch with the paper at ω = 1.9, and what the authors certified.** The paper says 1.62 ≤ ω ≤ 1.9 corresponds to 2.62 ≤ µ ≤ 3.05. The theorem puts the twofold solution of speed 1.9 at 3.065 < μ < 3.066 (my value is 3.0655). At μ = 3.05 the speed is 1.88969. The paper's other printed pairs that I checked agree after truncation. A reader will notice this. [Neutral note. Applied.]

The authors' energy diagram also shows existence, but not stability, certified somewhat past ω = 1.9. [Sentence giving the certified stability range 1.62 ≤ ω ≤ 1.9. Applied.]

**4. RESULT.md, the factor of two.** The remark is correct. It should say which sum, and that the paper's own later formula uses the consistent normalization. [Replacement texts for RESULT.md and for proof.md §2. Applied.]

**5. RESULT.md, "independently written".** The same author wrote both programs. [Replacement: a checker that shares no code with the search and treats its output as untrusted. Applied.]

**6. RESULT.md and PRIOR.md, process language.** [Several changes of wording. Applied.]

**7. RESULT.md, undefined terms and the mutation claim.** [Three replacements: the quantity on the vertical axis of the diagram, the interval in which the energies are compared, and what the mutation test does and does not test. Applied.]

**8.** [About packaging the files. Not relevant here.]

Optional: in diagram.svg the word "Asymmetric" is crossed by its own curve. Move it up about 15 units. [Done.]

## What was checked

**Source.** I read arXiv v2 §2.3, §2.4, §3 around (3.9), and §6.2, with page 45 viewed as an image. The authors certified the fourfold segment for 0.2 ≤ ω ≤ 1.6 and the twofold segment for 1.62 ≤ ω ≤ 1.9, and only observed the loss near 1.94. Their N8.m gives the same ranges. Factor of two: differentiating (2.7) gives v̇ⱼ = 2 Σ vᵢ×vⱼ/|vᵢ−vⱼ|², twice (2.8). Formula (3.9) uses −¼ over ordered pairs, which is −½ over unordered pairs, and matches (2.8). The paper's N = 4 speed formula also matches (2.8).

**Independent numerics** (`numerics.py`, `branches.py`, 60 digits, unit vectors with multipliers, random starts, no symmetry assumed, no author data):

| Quantity | My value | Printed enclosure |
|---|---|---|
| ω, asymmetric, μ = 3.12 | 1.919011706975633 | holds |
| ω, twofold, μ = 3.12 | 1.936467121660692 | holds |
| P and speed | 3.12520429492762, 1.93997232133626 | holds |
| F and speed | 3.05135154455323, 1.87855144590900 | holds |
| t at F | 1.373062036127766 | holds |
| Minimum speed, its μ and t | 1.87814811836435, 3.05192197017120, 1.507014474335571 | holds |
| Energy crossing | 3.07355313113699 | holds |
| Speeds at μ = 3.06 | 1.88154132343615, 1.89633085794957 | holds |

At μ = 3.12 the smallest eigenvalues of the constrained Hessian modulo rotation are 0.02816 (asymmetric) and 0.000899 (twofold), in the metric of unit tangent vectors. Both linearizations have purely imaginary spectrum. The arm from P to F has one negative direction and a real growth rate up to 0.139. The twofold branch past P has one negative direction and a real growth rate.

**Independent rigorous proof** (`rigorous.py`, `at312.py`, `paths.py`, `events.py`, python-flint 0.9.0, 160 bits, full 34-variable Krawczyk test). No symmetry is imposed when testing the Hessian.
* μ = 3.12: both solutions exist, with enclosure radius below 1e−43. The Hessian is positive definite on both the 14-dimensional (Z fixed) and the 12-dimensional (J fixed) reductions. The twofold and mirror symmetries, and the separated singleton heights of the asymmetric one, are proved. H(twofold) − H(asymmetric) = 0.000787133468803.
* Twofold: existence, connection and definiteness on 3.04 ≤ μ ≤ 3.125 (1,863 cells). Index one on 3.1254 ≤ μ ≤ 3.15 (1,520 cells). Index 0 at 3.12520429 and 1 at 3.12520430.
* Asymmetric stable arm: one connected path with increasing μ, from 3.05135196 to 3.12836, positive definite throughout (3,166 cells).
* Asymmetric unstable arm: one connected path with decreasing μ, from 3.12437 to 3.05135204, index exactly one (9,987 cells).
* Signs of the energy difference at 3.0735530 and 3.0735535 agree with the claim.

So coexistence for 3.051352 ≤ μ ≤ 3.125 now rests on two unrelated programs. Only the small neighborhoods of F and P rest on check.py alone.

**Theory.** I re-derived each step of proof.md.
* Reflection and parity reduction, equations (1), (3), (4), and the envelope identity E_d = dR are correct.
* The 13-dimensional complement includes mirror-breaking and half-turn-breaking directions, so no symmetry class is missed.
* R_m ≠ 0 does follow from invertibility of the full Jacobian. Then E_dd = −200 d² R_m M′ gives the signs on both arms.
* Pitchfork: R_m(0,P) < 0 and M′(0) < 0, so it is nondegenerate and subcritical. Fold: M″ > 0 and R_m ≠ 0, so it is nondegenerate.
* Stability is modulo rotation about the vertical axis and covers perturbations that change the momentum, because positivity is proved with only Z fixed and a term L(Z−m)² is added. Nonzero momentum matters: the horizontal rotation directions contribute wμ|a|², which needs wμ > 0. The checker verifies w > 0 and m > 0.
* The instability argument at the degenerate points (leading terms of order 4 at P and 3 at F) is correct. The error terms are of order q^k against a main term of order q^(k−1).
* The energy ordering argument is correct, since the slope inequalities at 0.66 and 0.68 cover all intermediate slopes.

**Checker, line by line.** Nothing is trusted from the certificate except polynomial centers. Rounding is outward in products, inverse, composition, square roots and Cauchy derivative bounds. Integer scaling 1e22 to 1e30 is exact. Array sizes and integer types are enforced. The approximate inverse is only a preconditioner. Joins test the previous root against the next uniqueness ball, at 144 + 54 common endpoints plus the junction at P. Real parameter ranges cover [0, 2.9] and [0, 1.1] without gaps. The bracket disks contain the whole bracket.
* `python3 -I -S check.py cert.json` on a scratch copy: PASS in 7 s. `mutation.py`: passes.
* `generate.py` with NumPy 2.5.5 and SciPy 1.18.1 reproduced cert.json byte for byte.
* `fuzz.py`: 64,000 enclosure tests and 6,000 derivative tests in exact rationals, no failure. `system()` and `hessian()` agree with numerical derivatives of the energy to better than 1e−22.
* `more_mutations.py`: 19 further changes to physics, certificate, enclosures and Hessian logic were all rejected. The unmodified baseline and one harmless 1e−13 shift were correctly accepted.

**Earlier claims.** No earlier proof of the coexistence found. arXiv still shows v2. Semantic Scholar lists the same two citing papers. Crossref shows one citation. OpenCitations is empty. Zenodo and arXiv topic searches gave nothing relevant. The Dirksen thesis (fix 2) is the only addition.

## Not checked

* The two unidentified OpenAlex citing records (HTTP 429). The published journal text: only a stub page was returned, so whether (2.7) and the 3.05 were corrected in print is unknown. The wording above therefore refers to arXiv version 2.
* Rigorous second proof inside about 1e−6 of F, of the twofold branch between 3.125 and 3.1254 (apart from the two point checks at P), of the unstable asymmetric arm between μ = 3.12437 and P, of the join at P, and of uniqueness of the energy crossing. These rest on check.py and proof.md, which I read in full.
* The unproved statements in CONJECTURES.md, `survey.py`, and the links in PRIOR.md beyond those named above. My 60 random starts at 3.12 found only the two known minima.
* That the twofold branch below μ = 3.04 is the authors' certified one. I traced it numerically to 2.62 and the values fit. RESULT.md rightly makes no claim.

## Rerun

Use a Python environment with python-flint, numpy, scipy and mpmath, from this folder: `at312.py`, `events.py`, `branches.py`, `fuzz.py`, and `paths.py` with argument `A-`, `A+`, `S-` or `S+`. Run `more_mutations.py` with a scratch directory as argument. Outputs are in the `.log` files.
