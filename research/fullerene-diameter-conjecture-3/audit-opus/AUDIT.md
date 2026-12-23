# Hostile referee audit: Conjecture 3 (Silva–Nicodemos–Ponciano–Dantas, MATCH 96 (2026) 669–691)

Auditor: Opus 5.5 (independent), 2026-12-21. Everything I ran lives in `audit-opus/`.

## Verdict: **SOUND WITH GAPS**

The counterexample is real. I built the graphs from scratch with a different construction, and D(1,2)=14 and D(2,4)=28
both check out, along with every other number the sweep uses. So Conjecture 3 *as literally stated* (k1, k2 in N\*) is
false. There are no mathematical errors. The gaps are about scope and provenance:

1. **Every counterexample needs a slope of 1 or 2.** That holds for the headline, (2,6), (2,7), (5,11), (4,7) and the
   infinite family, whose first row uses (1,2). [Correction, 23 December 2026: the infinite family does not
   say which of its splits fails, and three of its four splits have both slopes at least 3.] The paper's Theorem 4 assumes k>2. Its formula
   D(i,ki)=6ki+2i-1 for k>=3, extended to rational slopes >=3 (unproved, but it matches every one of the 16 computed values with
   j>=3i in my independent table), makes the additivity *identity automatic* when both slopes are >=3. So the refutation
   hits the literal statement but very likely not what the authors meant. [Correction, 23 December 2026: p. 690
   proposes the rule for "all graphs", since "every pair (i, j) can be decomposed", so the full range is the stated one.] README.md does say "no verdict for slopes
   strictly greater than 2", but that's buried. Any write-up or email to the authors has to say up front that this is a
   boundary-case (k in {1,2}) refutation, or it'll read as overclaiming.
2. **I couldn't check the convention and the verbatim quote against the PDF myself** (no network). The evidence that
   the conventions match is strong but indirect; see section 1.

## 1. Conventions

- proof.md uses lattice corners 0, p=(i,j), q=(-j,i+j), with 60 degrees between the basis vectors. That gives N=i²+ij+j²,
  20N vertices, and standard Goldberg–Coxeter (i,j). G_{1,2}=C140(I) and G_{2,4}=C560(I).
- The other reading (120 degrees between forward vectors, N=i²-ij+j²) would make "G_{1,2}" equal to C60, with diameter 9,
  and "G_{2,4}" equal to C240, with diameter 19. Neither fits anything the sweep quotes from the paper: the j=2i "14i"
  rule (14 and 28), Table 2's 13 at (1,2), or the k>2 formula 6ki+2i-1.
- The formula quoted from the paper, 6ki+2i-1, matches my independent standard-convention diameters at every k>=3 entry
  I computed. Examples: (1,3)=19, (1,8)=49, (2,6)=39, (3,9)=59, (4,12)=79. That's the strongest evidence the
  conventions agree. The "plus sign in Corollary 1" argument in proof.md is consistent with this, but I couldn't read it
  in the source.
- **Robustness point:** the paper's own quoted rule D(i,2i)=14i already gives 28 ≠ 14+14+1 at (2,4). Its Table 2 value of
  13 at (1,2) gives 27 ≠ 28. So the paper contradicts its own conjecture at (2,4) whichever of its numbers you take, and
  this doesn't depend on our construction at all. (It does depend on the sweep transcribing p. 672 and Table 2
  correctly, which I haven't seen.)
- "Icosahedral symmetry": all G_{i,j} with i,j>0 have at least the rotation group I, so the hypothesis holds.

## 2. Independent construction (`indep.py`, does not import or copy their code)

Method: I placed the Eisenstein lattice on each face of a flat 3D icosahedron (faces oriented outward, so the handedness
is consistent) and merged coincident points by 3D coordinates. Two points are joined iff their **surface** distance
equals the lattice unit. Within a face that's the Euclidean distance; across a shared edge I unfold the neighbouring
face about that edge. The fullerene is the dual, built from the triangles of that triangulation. Checks per graph:
V=10N+2, E=30N, degree 5 at exactly the 12 icosahedron corners and 6 elsewhere, exactly 20N triangles (so there are no
separating triangles), every edge in exactly 2 triangles, cubic dual, networkx planarity, node connectivity 3 (for
n<=600), 12 pentagons and 10N-10 hexagons, |Aut| from pynauty, and diameter by BFS from every vertex.

| graph | n | cubic | planar | κ | pent/hex | \|Aut\| | diam |
|---|---|---|---|---|---|---|---|
| G_{1,0} (C20, control) | 20 | yes | yes | 3 | 12/0 | 120 | 5 |
| G_{1,1} (C60, control) | 60 | yes | yes | 3 | 12/20 | 120 | 9 |
| **G_{1,2}** | **140** | yes | yes | 3 | 12/60 | **60** (chiral, I) | **14** |
| **G_{2,4}** | **560** | yes | yes | 3 | 12/270 | **60** (chiral, I) | **28** |

The controls match the literature: C20 has diameter 5, C60 has 9, and Andova–Škrekovski's D(k,k)=10k-1 gives 9, 19,
29, 39, 49 for k=1..5, which I reproduced. Diagonal graphs give |Aut|=120 (I_h) and off-diagonal ones give 60 (I,
chiral), as they should.

**Full table:** all 46 (i,j) values in proof.md's finite lemma, i=1..5, reproduced exactly by my construction, with zero mismatches
(`indep-table.log`). The mirror images (2,1) and (4,2) give the same diameters, 14 and 28, so chirality doesn't matter.

## 3. Other examples and the infinite obstruction

Using only my independent values:

- (2,6)=(1,2)+(1,4): 39 vs 14+25+1=40. Fails.
- (2,7)=(1,2)+(1,5): 45 vs 14+31+1=46. Fails.
- (5,11): the actual value is 77. I re-derived the decompositions as exhaustive: i1+i2=5 with i1 | j1 and i2 | j2 leaves
  exactly the four listed, with predictions 78, 83, 79 and 81. **No split works.**
- (4,7)=52: the only admissible splits are (1,1)+(3,6), predicting 53, and (1,4)+(3,3), predicting 55; a 2+2 split gives
  an even j. **No split works.**
- (3,6): the full diameter is 43, but the max distance with an endpoint on a pentagon is 42 (`pent.py`, independent).
  That confirms the claim that the paper's 42 / "14i" is a pentagon-restricted value, not the graph diameter.
- **Infinite obstruction:** I checked the index arithmetic by hand:
  (1,2)+(n-1,4(n-1)) = (2,6)+(n-2,4(n-2)) = (n,4n-2), and (1,6)+(n-1,4(n-1)) = (2,10)+(n-2,4(n-2)) = (n,4n+2), valid
  for n>=3. If Conjecture 3 held, then A-B=39-14=25 and A-B=63-37=26, which is a contradiction. The inputs are D(1,2)=14,
  D(2,6)=39, D(1,6)=37 and D(2,10)=63, all reproduced independently. Different n give different totals, so there are
  infinitely many failing instances. The argument is valid. (Caveat: it doesn't name *which* split fails for a given n,
  and the first row uses slope 2, as noted under gap 1.)

## 4. Their own code and Lean

- `check.py`: output identical to `checked.txt` ("All checks passed"). `mutate.py`: exit 0, all corruptions rejected.
  `audit.py`: "All 46 diameters and 46 differences agree". Logs are `their-*.log`.
- Lean 4.33.1, `run.sh core`, run on a copy in `audit-opus/lean-run` under a 4G cap and 2 cores: exit 0.
  `core_refutation : ¬ Additivity` depends only on [propext, Quot.sound]. There are no sorry, axiom or native_decide
  (grepped), and all three Lean mutation controls behaved. `Additivity` matches the conjecture faithfully: positive
  i1, i2, k1, k2, with real `Diameter` witnesses.
- Lean full suite (`run.sh all`): exit 0 in 4m31s under the 4G cap. All 16 modules check, including `not_additive`, `distinct`, `nonmultiple`, `figure4`, `G2_10.result` and `forced` (the infinite obstruction, which uses [propext, Classical.choice, Quot.sound]). The mutation controls pass. Log: `lean-full.log`.
- Limitation: Lean proves facts about *their* `goldberg` definition. The claim that it is the paper's graph sits outside
  Lean, and section 2 covers it instead (an independent construction gives identical numbers).

## Verified (by me)

- D(1,2)=14 and D(2,4)=28 on an independently built C140(I) and C560(I): cubic, planar, 3-connected, 12 pentagons,
  |Aut|=60, chiral.
- All 46 finite-lemma diameters, including D(1,6)=37, D(2,10)=63, D(3,6)=43 and D(5,11)=77.
- The (2,6), (2,7), (4,7) and (5,11) failures, and that the split lists for (4,7) and (5,11) are exhaustive.
- The pentagon-restricted value at (3,6) is 42, while D=43.
- The infinite-obstruction algebra.
- Their Python checker, mutations and audit, and the Lean core with clean axioms.

## Unverified

- The verbatim text of Conjecture 3, Theorem 4 (k>2), the j=2i "14i" line and Table 2, all quoted from the PDF. I
  had no network access.
- The convention argument from Figure 3 and Corollary 1, as a reading of the source. It is supported indirectly
  (section 1).
- That the authors *intended* k in N\* rather than k>=3. Under the k>=3 reading, nothing in this folder refutes the
  conjecture, and the data suggests it holds there.
- The P=E closed formula in proof.md beyond the four graphs I checked.
