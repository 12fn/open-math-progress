# Hostile referee audit: counterexample to Eriksson's quadratic-generation and quadratic-GB conjectures

Audit date: 2026-12-21. Auditor: Opus (independent rebuild, no reuse of the grinder's code or data).

## Verdict: **SOUND WITH GAPS**

The mathematics holds. I rebuilt the 19-vertex tree from the prose, enumerated all 2^19 labelings and recovered the same 488 columns. X_A^2 sits in a singleton fiber, and the fiber of X_A^3 has exactly three monomials, none of which other than X_A^3 contains X_A. So X_A^3 is isolated under quadratic moves. The evaluation argument and the lifting argument are both correct and independent of the field. The degree-d family checks out for d = 3, 4, 5 and 6 through an independent dynamic program on the face a01 = 0. The Lean build passes with only the standard axioms.

There are two gaps, both about provenance rather than the mathematics:

1. I could not open the PDF to confirm the no-root-parameter reading of eq. (1). I give strong indirect evidence for it below.
2. I could not confirm that the paper's "Conjecture 1" is the generation statement.

One finding bears on presentation: **19 is not minimal.** A 13-vertex tree already has an indispensable cubic.

## 1. Model

* **The claim's own model.** check.py, proof.md and lean/Tree.lean (`col`, `edge`) all use the same map, p_u ↦ ∏ over edges of t_{u(parent) u(child)}. Every vertex is observed, the four indeterminates are shared by all edges, the order is 00,01,10,11, and there is no root factor. This is the model of the refereed base work in base/proof.md line 14 and of eriksson-nine-vertex. It is also the model of my nine-vertex audit. The models are consistent.
* **Is this Eriksson's eq. (1)?** This is not verified by me, since I had no network. The cached arXiv abstract page (novelty/prepub-fields59/.audit/0401175) confirms only three points: every node is observed and binary, the same matrix is used on each edge, and Gröbner bases were computed up to 11 nodes.
* **Indirect evidence that there is no root parameter.** I reran my degree-3 sweep with a fifth row recording the root label, which is the π_{u(root)} reading.
  * Under that reading, the 9-vertex fork (((L,L),(L,L)),L) already has disconnected degree-3 fibers. So do two of the six 11-vertex trees.
  * Eriksson computed quadratic Gröbner bases for every tree up to 11 nodes and then conjectured the property in general. Under the root reading Eriksson's own data would refute the conjecture at 9 nodes. The root reading is therefore essentially ruled out.
  * Under the no-root reading, every tree up to 11 vertices passes the degree-3 test. That matches Eriksson's data and the base's positive results.
* **The counterexample depends critically on this reading.** Under the root reading, A and B have root label 1 and Z has root label 0, so X_A^3 − X_B X_Z^2 is not even in the ideal. If the paper did have a root factor, the claimed binomials would be moot. The 19-vertex tree would still fail for other reasons, but that is not what the paper argues.

## 2. Independent computation on 19 vertices (`indep19.py`)

* I built the tree from the prose description. The root has children v1 and a leaf. v1 has children a leaf and a perfect tree of height 3. The result has 19 vertices, 18 edges, and every vertex has 0 or 2 children.
* Enumerating all 524,288 labelings gives 488 distinct columns, which matches the claim. A = (14,0,1,3) and Z each come from 1 labeling. B = (6,0,3,9) comes from 34 labelings.
* The fiber sizes for powers of X_A are as follows. The cubic fiber is computed exhaustively over all columns that are ≤ the target coordinatewise. This is a valid pruning because the columns are nonnegative.

  | Power | Fiber size | Monomials |
  |---|---|---|
  | X_A^1 | 1 | X_A |
  | X_A^2 | 1 | X_A^2 |
  | X_A^3 | 3 | X_A^3, X_B X_Z^2, X_{(8,0,2,8)} X_{(16,0,1,1)} X_Z |
  | X_A^4 | 11 | (not listed) |

  Only X_A^3 contains X_A, so X_A^3 is isolated under degree-≤2 moves.
* My C++ sweep (`deg3.cpp`) is an independent code path. It tests every degree-3 fiber of every full binary tree on up to 19 vertices. It flags exactly this tree, (((P3,L),L) in canonical form), with 2 disconnected cubic fibers: A^3 and its 0↔1 complement.
* **Algebra.**
  * The evaluation argument works as follows. Send X_A ↦ 1 and every other variable ↦ 0. Every kernel element of degree ≤ 2 then maps to 0. A nonhomogeneous generator splits into homogeneous components, and each of those lies in I because I is homogeneous. The ideal those components generate therefore maps to 0. But X_A^3 − X_B X_Z^2 maps to 1. So I has no generating set of degree ≤ 2, and hence no Gröbner basis of degree ≤ 2, for any term order and over any field.
  * The step to the original 2^19-variable ring uses a section s (one labeling per column) with σ∘s = id, which gives σ(J) = I. This is correct.
  * No step uses the characteristic. My fiber computations are exact integer computations.
* Their check.py reruns and passes. The Lean build, run from a copy in audit-opus with a 6G memory cap and since deleted, passes. `substitution`, `nineteen`, `everyDegree` and `twoMonomials` depend only on propext, Classical.choice and Quot.sound. I read the statements of `Needs`, `Both`, `model` and `Fiber`, and they say what is claimed.

## 3. Unbounded degree (`family.py`)

* **The paper argument.** Each factor on the face satisfies ℓ ≤ min(k,2) + max(0, k−d−1). That bound gives k ≤ 2y, with equality only at Z, A and B. A factorization of jA with j ≤ d has total k = 2j and total y = j, so equality must hold in every factor. If B appears it uses up all 2d internal ones. I checked each case of the inequality by hand and found it correct.
* **Computational check.** I built the actual trees for d = 3, 4, 5 and 6; they have 391, 2057, 10251 and 49165 vertices. A dynamic program over ancestor-closed one-sets with k ≤ 2d tracks a10 and a11 directly from the edges, without using identity (1). That is the complete set of possible factors on the face, since the face has a01 = 0 and fibers of jA (j ≤ d) only contain columns with k ≤ 2d. The results:
  * For j < d, the fiber of X_A^j is a singleton.
  * For j = d, the fiber is exactly {X_A^d, X_B X_Z^{d−1}}.
  * The equality columns are exactly Z, A and B.
* **Indispensability.** A two-element fiber with coprime monomials gives an indispensable binomial in the ring after identifying equal columns. This is correct.
* **Scope of indispensability.** It holds only after identification: in the original ring B has many lifts. The grinder scopes this correctly. The phrase "an indispensable degree-d binomial for every d" in the brief needs the qualifier "after column identification". In both presentations the lower bound on degree holds through the evaluation argument.

## 4. Consistency and minimality

* **No conflict with base.** My sweep finds no degree-3 failure on any full tree with 3 to 11 vertices. That covers the 7- and 9-vertex trees the base certified and Eriksson's computed range. The obstruction needs depth: a leaf must sit behind more internal ancestors than the factor budget allows. The small trees do not have that.
* **19 is not minimal.** Only 4 of the 210 full trees with 3 to 19 vertices fail the degree-3 test:

  | Vertices | Failing trees |
  |---|---|
  | 13 | ((((L,L),(L,L)),(L,L)),L), with parents 0 1 2 3 3 2 6 6 1 9 9 0 |
  | 15 | ((((L,L),(L,L)),(L,L)),(L,L)) |
  | 17 | none |
  | 19 | the claimed tree and ((P3),(L,L)) |

  The 13-vertex tree has the two-element coprime fiber {X_{(0,0,7,5)} X_{(1,3,8,0)}^2 , X_{(0,2,8,2)}^2 X_{(2,2,7,1)}}, cross-checked in pure Python in `check13.py`. That is an indispensable cubic, through a mechanism outside the a01 = 0 face. The grinder makes no claim about minimality, so this is not an error. It is also just outside Eriksson's computed range of up to 11 nodes.
* I did not check whether a tree with 11 or fewer vertices fails in degree 4 or higher. Eriksson's own computations cover that range.

## Issue table

| # | Severity | Issue |
|---|---|---|
| 1 | Moderate (provenance) | The no-root-factor reading of eq. (1) is not checked against the PDF by me, and it is load-bearing: under a root factor the claimed binomials are not in the ideal. The indirect evidence strongly supports the no-root reading, since under a root factor Eriksson's own ≤11-node data would contradict the conjecture at 9 nodes. Someone with network access should confirm it before publication. |
| 2 | Minor (provenance) | "Conjecture 1 = generated in degree 2" is not verified. The abstract also mentions a polytope-vertex-bound conjecture. Quote the exact statements of Conjectures 1 and 2 in README.md. |
| 3 | Minor (presentation) | 19 is not minimal: a 13-vertex tree has an indispensable cubic. The writeup should not present 19 as the natural size. Consider leading with 13 or mentioning it, after a re-audit of the 13-vertex fiber in its own right (I cross-checked it in two codes). |
| 4 | Info | Indispensability holds only after identifying equal columns. This is stated correctly in proof.md, but the brief's wording drops the qualifier. |
| 5 | Info | runlean.sh uses MemoryMax=8G, above the 6G house cap, and writes .olean files and TMPDIR into the source tree. The build ran fine under 6G. |
| 6 | Info | The novelty and prior-work search was rate-limited. The grinder discloses this. Re-audit novelty before publishing, per house policy. |

## Verified vs unverified

**Verified (by me, independently):**
- The 19-vertex tree has 488 columns, the A, B and Z columns exist, and 3A = B + 2Z.
- The square fiber is a singleton. The cubic fiber is exactly 3 monomials, with X_A^3 isolated. This was shown in two codes.
- The evaluation and lifting arguments work over every field, in both presentations, and for every term order.
- For the family, for d = 3, 4, 5 and 6, the fibers below degree d are singletons and the degree-d fiber is exactly {A^d, B Z^{d−1}}, which are coprime. I also checked the general inequality argument by hand.
- check.py passes. The Lean build passes with standard axioms, and its statements match the claims.
- Consistency with the base: there is no degree-3 failure on any tree up to 11 vertices.
- Under the alternative root-factor model, failures already occur at 9 vertices.
- There is a 13-vertex counterexample, so 19 is not minimal.

**Unverified:**
- The exact text of Eriksson's eq. (1), including whether it has a root factor, and the numbering and wording of Conjectures 1 and 2. I had no network.
- Degree ≥ 4 behaviour on trees with 11 or fewer vertices.
- Novelty.

## Files

`indep19.py` contains the exhaustive 19-vertex fibers and the root-model check. `trees.py` and `deg3.cpp` run the degree-3 sweep over all full trees up to 19 vertices; the outputs are `deg3_noroot.txt` (complete) and `deg3_root.txt` (stopped partway through the 19-vertex trees). `family.py` runs the d-family dynamic program. `check13.py` contains the 13-vertex cross-check, and `lean_build.log` the Lean build output. The compiled binary and the Lean build copy have been deleted.
