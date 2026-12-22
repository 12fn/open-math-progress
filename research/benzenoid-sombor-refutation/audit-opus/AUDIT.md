# Hostile referee report: benzenoid Sombor refutation

> *This report was written on an earlier draft. Its required corrections have been applied since. Some files it names were working files and are not published here; `RESULT.md` is now `README.md`.*

**Verdict: SOUND WITH FIXES.** The mathematics survives. I found no fatal issue and no wrong step in proof.md §§2–7 or §9. The required fixes are to wording, credit and what gets shipped. No formula, number or theorem changes.

I read every step of the proof by hand and wrote my own code for every numerical claim. My scripts import nothing from the author's code. They read the author's certificate and Lean source only to compare patches.

## Fixes

### Fatal

None.

### Must fix

1. **RESULT.md overstates what the finite check shows.** It says "Both transition points have mathematical proofs and independent finite checks" and "The endpoint results are cross-checked by exact integer comparisons through 213,333 hexagons." `levels()` in check.py compares values of B(C(S+d)-h) - lambda d. It never tests that those values are the true optima, so it assumes the bound (4) and attainment. proof.md §8 is accurate ("independent arithmetic cross-check").
   - Replace the first sentence with: "Both transition points have mathematical proofs. The arithmetic after the area bound and the attainment lemma is checked separately by computer."
   - Add to the second: "This check takes the formula above as given."
   - In the reproduction paragraph, change "every winning deficit from 2 to 213,333" to "the arithmetic selecting the winning deficit, given the formula, for every size from 2 to 213,333."
   - The author may also cite the enumeration below, which does test (4) directly.
2. **RESULT.md does not credit Harary and Harborth.** The maximum interior count 2h+1-S is used throughout ("The deficit from the maximum interior count 2h+1-S") with no attribution. proof.md and PRIOR_WORK.md have it. Add "(Harary and Harborth, 1976)" at first use.
3. **RESULT.md omits what the paper says about the maximum-interior case, and the problem being answered.**
   - P. 266, Problem 1, credited to Cruz, Gutman and Rada, asks which hexagonal systems with h hexagons minimise SO. The theorem gives the minimum value and the exact parameters for that problem.
   - P. 281 says the conjecture would mean that the minimiser is anacondensed (maximum interior). P. 282 adds "we guess that U_h ... attains the minimum Sombor index", where U_h is the best anacondensed system.
   - By the author's own criterion, that guess is true at h exactly when d=0. It therefore first fails at 7,905 and last holds at 159,166. Say this in one or two sentences and credit the problem.
4. **"The supplied scout" means nothing to an outside reader.** It is used as a credit in RESULT.md ("came from the supplied scout", "The supplied prior-work audit") and in proof.md §3 and §6. State who or what produced the 10,981 example (for example, "an earlier automated search in this project"), or use a neutral name for the patch.
5. **Do not ship the working files.** The folder holds `.sweep-prompt.txt`, `NOTES.md`, `ESCALATION.md`, `sources/` and `scout/`. RESULT.md speaks of a "distribution root", so define the release as RESULT.md, proof.md, PRIOR_WORK.md, CONJECTURES.md, check.py, mutate.py, generate.py, recheck.py, certificates/ and lean/. PRIOR_WORK.md points to "the original audit" and "the supplied shortlist", so those phrases must go or be explained.

### Optional

1. CONJECTURES.md: "Failures first appear at the top of a block of sizes with fixed S". This can be read as saying that failures in a block form a top segment. They do not: 781 blocks up to h=230,000 have failures that are not a top segment. Say "a block that contains any failure fails at its largest size".
2. RESULT.md could say what happens between the endpoints. From 7,905 to 159,166 there are 91,297 failures and 59,965 successes. Without this, "last success 159,166" can suggest that the conjecture mostly holds up to there.
3. RESULT.md could add "planar, so helicenes are excluded". "Finite, 2-connected plane systems ... with no holes" already implies it.
4. proof.md §4a, final estimate: the case split behind "Thus Delta >= 7" is worth a line. For k=0, c>=1 it is c^2+6c >= 7. For k>=1, K>=k>=1 gives 4Kk+12k >= 16.
5. proof.md §9: state that the attainment argument is where rho>2 is used. The upper bound (4) and the location of the peak need only rho>2/sqrt(3).

## What I checked

### Source

I read the open-access PDF.

- **Conjecture 1 (p. 281)** matches the quotation word for word, apart from typesetting.
- **HS_h (p. 264)** is "finite, 2-connected plane graphs in which all interior regions are mutually congruent hexagons". The word "plane" excludes non-planar helicenes. A hole larger than one cell would be a non-hexagonal interior region, so it is excluded. A one-cell hole is itself a hexagonal region and counts as a cell. The paper also says the external edges form a single cycle. It does not say "regular", and proof.md §2 states that convention openly.
- **Theorem 2** agrees with the edge counts in §2. The paper's K = 20.198 is lambda - 1.

### 1. The two refutations: correct

`patches.py` builds real molecular graphs with Euclidean integer vertex coordinates.

| h | maximum interior: n_i, b, (m22,m23,m33) | challenger: n_i, b, (m22,m23,m33) | SO change |
|---:|---|---|---:|
| 7905 | 15503, 0, (6,610,23407) | 15502, 22, (28,568,23428) | -0.112302 |
| 10981 | 21600, 0, (6,720,32580) | 21599, 24, (30,674,32603) | -0.392372 |

I listed all bounding boxes (a,A,l,u) with semiperimeter at most S and room for h cells. At 10,981 there is one. At 7,905 there are six, all orientations of the spans 102,103,103. Every one has exactly h sites, so any system with more interior vertices is a full box with b=0. The certificate and Lean patches are congruent to mine. The 7,905 patch differs only by a lattice symmetry, because the prose does not fix the starting corner.

### 2. The universal bound (4): correct

By hand:

- **Area identity.** A_W = n_i/2 = h-1-(s-3)/2, including across repeated edges.
- **Chord table.** Gains 0, 1/2, 3/2, 5/2 follow from determinants -1, -1, 0 at separations 1, 2, 3.
- **Runs.** Five steps would surround a missing cell, which is a hole, so runs have length at most four.
- **Sorting.** Exchanging adjacent blocks changes the area by det(U,V). In a maximiser every cyclic triple of vertices is therefore nonnegatively oriented, so each edge lies on the hull and is traversed forwards. Two circuits would give a reversed triple. Ties and collinear walks are handled.
- **Diagonals to unit steps.** Each direction adds n_i^2/2, and the length is L' = L-c-2k. The resulting polygon is a tight box with p = L'+3, so §2 applies.
- **Delta.** Direct expansion gives (2L-E)E+K^2-b^2 >= 4Kk+c^2+4ck, hence Delta >= 7. The smallest value found by enumeration was 9.
- **Rounding.** s^2+3-12C(s) <= 7 and 12T(b)-b^2-6b <= 9, so 12(h+T(b)-C(s)) <= 7+9-7 = 9 < 12.

By computer:

- `enum.cpp` enumerates every fixed polyhex up to 14 cells: 189,492,795 at h=14, of which 184,353,219 are hole-free. It covers all b up to 18 and 223,830,097 systems with coves or fjords. There were no violations of (4), of (1), or of the inequality with Delta. Equality in (4) occurs 517 times.
- The brute-force minimum of SO matches the theorem for every h from 2 to 14.
- `walk.py` traces the actual centre walk on all 4,697 benzenoids with 2 to 7 cells and on 2,500 random shapes of 8 to 150 cells (b up to 69, e up to 85). It asserts the area identity, right turns, run lengths, chord gains, sorted maximality, the expansion and both area bounds. Where there were at most seven chords it tried every permutation (3,096 shapes).
- `anneal.cpp` tried to break (4) at sizes up to about 450 cells. The best slack was 0, never negative.

### 3. The gap bound (1) and contiguous rows: correct

I checked the support marks and their cyclic order, the pairing of negative x steps, the count m-2E, the height bound i-E and the area difference N-h+e/2 by hand. `walk.py` also asserts the per-arc inequality, the sum of the arc integrals and the sum of the excesses on every shape above.

The competitive-level algebra (277b+2016 < 42s, then T(b+1) <= D) is right. `gap.py` tested 8,421,173 competitive (h,d,e) triples. The largest b allowed by (1) was always at least 4 below B(D), so gaps never occur in a minimiser. For d=0, e=0 is automatic.

### 4. Attainment: correct

The condition m >= 2w follows as stated, including D = 1 to 9 and the d >= 1 case. Sizes h = 2 to 24 are covered by the certificate and, for h <= 14, by my enumeration. `build.cpp` implements the construction and measures s, b, e, connectivity and holes on the cell set. It built 12,146 levels for every h <= 12,000 with s >= 18, and 995 more sampled up to 213,333. All had exactly the predicted values.

### 5. Transitions: correct

`levels.py` uses exact integers over 2 <= h <= 230,000. The first failure is 7,905 and the last success is 159,166. The scan covers d up to S/100+2, and all d < S at every 997th h. The winner always satisfied 220d < S.

The proof of 220d < S gives 2Sd >= 440d^2+168d. Nothing is missed beyond the table:

- S >= 1384 gives a gain of at least 231, which covers both j_0 <= 49 and j_0 >= 50.
- At S=1383 the cases h >= 159,167 and h = 159,166 check out. The last inequality is 20(22d-5)(d-1) > 0 for d >= 2.
- The block criterion (gain >= 52) held for every completed block. S=309 is the only block without a failure after 308.

### 6. Asymptotics and other weights: correct

The rounding, curvature and gap arguments in §7 hold, as does the counting argument for sharpness. Numerically (`asym.py`, sampled sizes) the largest error divided by S^(1/3) stays between 0.05 and 0.11 for S from 10^3 to 10^7.

§9 holds for fixed rho > 2. The modified residual step keeps the rows strictly decreasing, and 2w < side length needs b/s -> 1/rho < 1/2. The §9 construction worked at every numerical winner tested for rho = 2.05, 2.1, 2.2, 2.5, 3 and 5. At rho = 1.8 it failed in all 17 cases tried, so the restriction matters for this construction.

### 7. Lean: says what the text says

It compiles in 7 s under a 4 GB cap. There is no sorry, no added axiom and no `native_decide`. Both theorems print only `propext`, `Classical.choice` and `Quot.sound`.

- `conjecture h` is the paper's statement at fixed h in the axial model. `ceilRoot` is the ceiling.
- `valid` is not vacuous. Its second branch admits every connected hole-free patch, and the shell branch is a sound sufficient test. The competitor H ranges over all valid patches.
- The definitions of s (row gaps) and b (occupied triples around deleted cells) are right, given the support marks.
- The link from plane graphs to this model is prose only, and RESULT.md says so.

### 8. Credit and priority

Two general web searches found no earlier refutation. This is weak evidence, and "Priority uncertain" is the right label.

## Not checked

- Cruz, Duque and Rada (2022), Theorem 4.4 and Procedure 5.1. The publisher page returned 403. The abstract confirms that they find the extreme bay counts among maximum-interior systems and give constructions. The theorem and procedure numbers rest on the author's reading of a preview.
- The original texts of Harary–Harborth and Cruz–Gutman–Rada. I relied on how the source paper cites them.
- The citing papers and archive searches listed in PRIOR_WORK.md. I did not run recheck.py.
- The "eventually" threshold in §9 for a given rho. The author does not claim one.

## Reproduce

    g++ -O3 -march=native -o enum enum.cpp && ./enum 14        # about 90 s
    python3 patches.py ; python3 walk.py ; python3 levels.py 230000 ; python3 gap.py ; python3 asym.py
    g++ -O3 -march=native -o build build.cpp && ./build so 12000 1 && ./build rho 2.05 25 6000 7
    g++ -O3 -o anneal anneal.cpp && ./anneal 4000000
