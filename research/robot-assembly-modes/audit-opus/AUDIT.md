SOUND

> *This report was written on an earlier draft. Its required corrections have been applied since. Some files it names were working files and are not published here; `RESULT.md` is now `README.md`.*

No mathematical error found. No required fix. Three optional wording edits are given below. Audit date 22 December 2026.

## Does it answer the paper's question?

Yes. I read the paper itself (Marchi, Mottola, Porta, Thomas, Carricato, Machines 2021, 9, 7).

* **The platform is hinged.** The paper says "the EE is an n-R closed-loop and n RRR chains connect the EE to the base". The robot has n degrees of freedom and the platform pose includes n-2 shape angles. Only for n=3 is the platform automatically rigid. The lengths of the links and of the platform sides are free. With the actuators locked, the intermediate joints P_i are fixed by eq. (6).
* **The variable** is the squared distance s_{2,n+1} ("Without loss of generality, we choose s2,n+1"), with closure condition s_{n+1,2n}=l_n^2 in eq. (7). This is D(X_1-C_2) in RESULT.md.
* **The stated degree**: "We conjecture that, for an n-RRR robot, the characteristic univariate polynomial has degree 2^{n+1} − 4, namely 12, 28, 60 and 124 for, respectively, n = 3, 4, 5 and 6." They checked n=3 to 6 on several generic designs, and found 252 solutions numerically at n=7.
* **What they leave open** (§6): "to prove our conjectures regarding the degree of the characteristic polynomial of the direct kinematics, namely, verifying that it is the polynomial of lowest degree for all n", and to find examples with the maximum number of real distinct solutions "(at least for the case n = 6)". They also mention chains with prismatic joints.

Theorem 1 answers the first item for generic designs. Theorem 2 and the witnesses answer the second for every n. The paper counts mirror-image platform assemblies separately, as RESULT.md does.

The conjecture sentence does not contain the word "generic". Read literally for every design it is false: collinear pins halve the number of scalar values, and the regular equal-length square has 22 assemblies and 12 values. RESULT.md states its generic scope correctly but does not point out this difference.

## Proof steps checked by hand

| Claim | Result |
|---|---|
| Compactification, degree 2^(n+1), only two boundary points | correct |
| Local length two at each boundary point | correct; also derived in a different way (initial forms) in EXTENSION.md |
| Dominance, finiteness, simplicity | correct |
| Separation by s, including fixed radii and collinear pins | correct |
| Resultant construction, degrees and vanishing orders | correct |
| All-real theorem: factorisation, sign words, splitting of the flexible family into 2n-2 solutions, total | correct, n=4 included |
| Every even count along one varying spoke | correct: exceptional sets have codimension at least two, folds are nondegenerate, endpoint is empty |
| Symmetric count 2^(n+1)-2(n+1), corner order n+1, simplicity, 12 values at n=4 | correct |
| Rigid platform counts | correct |
| Product theorem, base multiplier, RPR reading | correct; the hypothesis is stronger than necessary |
| Interval constants in WITNESSES.md, argument in CHECKS.md | correct |

## Independent computation

My code is in `code/`. It shares nothing with the author scripts except the input data of the all-real examples, and their generator's approximate roots as untrusted guesses.

* **Homotopy continuation, generic n=3..8:** 12, 28, 60, 124, 252, 508 finite solutions, all with distinct s. Exactly four paths go to the boundary each time.
* **Homotopy continuation, regular equal-length n=3..9:** 8, 22, 52, 114, 240, 494, 1004 configurations. Distinct s values: 8, 12, 52, 114, 240, 494, 1004. The n=9 line goes one step beyond the folder's evidence for its open separation conjecture. It is floating point, not a proof.
* **Boundary multiplicities by Macaulay nullity modulo a prime, n=3..6:** 2 at both corners generically. At the zero corner of the regular case: 4, 5, 6, 7.
* **Other graphs by homotopy:** triangle with pendant 24, triangle with path of two 48, triangle with three pendants 96, square with pendant 56, square with a three-vertex tree 224, pentagon with pendant 120, two triangles 144, triangle and square 336. All match.
* **Rigid platforms by Groebner basis modulo a prime:** generic pins n=3 gives 6+6. Regular pins give 2+6 for n=3 and 2+0 for n=4..7. For regular platforms with generic pins and n=4..7, independent lengths give 0 and compatible lengths give 1.
* **Exact elimination over Q(i) and exact signs at rational separators:** all roots of the degree N_n eliminant are real and distinct for the author examples n=3, 4, 5, 6 (12, 28, 60, 124) and for the paper's Tables 1 to 3 (12, 28, 60). Distinct real s values in this number force every configuration to be real.
* **Real counts along the last spoke:** the paper's n=3 example gives 12, 10, ..., 0. The n=4 example gives every even number from 28 to 0 (24 appears only on a short interval, found after refining the grid).
* **Capco et al. catalogue (Zenodo 1245517, checksums match):** for every Laman graph with at most 10 vertices and every applicable splitting, the product formula agrees with the published count. That is 3,225 splittings with distinct pins. The more general formula in EXTENSION.md also agrees on 34,028 with shared pins.
* **Author scripts:** all three rerun on a scratch copy. Outputs are identical to `checks.txt`, `symmetric-checks.txt` and `real-checks.txt`.

## Optional edits

1. `RESULT.md`, opening paragraph. [Replacement text, applied. It says that the conjecture is proved for generic designs with a hinged platform, that §6 of the paper asks for minimality for all n and for all-real examples at least for n = 6, and that the conjecture sentence does not say "generic" and fails for some special designs.]

2. `extensions.md` §3, first paragraph. [Replacement text, applied. It adds that the pins need not all be distinct, with a link to EXTENSION.md.]

3. `RESULT.md`, last sentence of the opening paragraph. [Replacement text, applied. It says that an AI audit found no error and that no outside expert has refereed the proofs.]

## Not checked

* Novelty, beyond arXiv title queries and the titles of 11 citing papers on Semantic Scholar. No competing proof for all n appeared. Web search was not available to me. The two citing records missing in PRIOR.md are still missing. I did not read full texts of citing papers. The full text of Marchi's thesis is not public.
* The 12-vertex graph list (311 MB). The catalogue row for n=6 (1984/16) was not reread. The count 124 itself is confirmed by my homotopy run and exact elimination.
* The author's all-real examples for n=7 and n=8 by my own method. I reran their checker and verified its inequalities by hand.
* Homotopy runs use floating point and are not certified by intervals.
* The open symmetric separation conjecture for n>=9, apart from the numerical run at n=9.
* No formalization in Lean.
