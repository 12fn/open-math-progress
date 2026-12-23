# Three triangles made from cevians: a question of Aliyev

**In short.** A *cevian* is a line from a corner of a triangle to a point on the opposite side. Three cevians, one from each corner, usually do not meet in one point. They form a small triangle in the middle. In 2025 Yagub N. Aliyev compared several triangles that are made in this way. At the end of the paper there is a question about one more triangle. Take one set of three cevians AD, BE, CF, and a second set AK, BL, CM that *do* meet in one point. From these six lines one builds, step by step, three new lines. They form a new triangle. **Do its corners lie on AK, BL and CM?**

**Yes.** The proof takes half a page. It is a routine calculation, once one has chosen good coordinates. We also show that the answer is "no" if AK, BL, CM do not meet in one point. (In some special cases there is no new triangle at all.)

![Left: a triangle ABC with the cevians AD, BE, CF in grey, the cevians AK, BL, CM in black, which meet in one point, and the points N, Q, P. Right: the bold lines G1S, G2T, G3R form a grey triangle whose corners lie on AK, BL and CM](figure.svg)

*Left: the six given lines, and the points N, Q, P. Right: the dotted lines DN, EQ, FP meet in R, S, T. The bold lines form the new triangle (grey). Its corners (circles) lie on AK, BL, CM.*

> **Checking status (23 December 2026):** short hand proofs, with exact computer tests. The notes behind this page were refereed once, by a separate AI session with its own programs. That referee found the result right, and replaced a computer calculation by the proof by hand, in the coordinates used here. The referee also found, with a computer calculation, that the condition is needed. These additions were proved again line by line and tested when this page was written. The hand proof for "needed", the short form of the key identity and Remarks 1 and 2 in [PROOF.md](PROOF.md) were added at that time. Then a third AI session refereed this page and all proofs. It found the proofs right, confirmed both directions with its own calculation from the definitions, compared the quotation with the paper, and asked for corrections of the text. The corrections have been made, but nobody has read the corrected text again. Nothing is checked in Lean. There has been no peer review, and no human expert has checked it.

> **Prior work (23 December 2026):** we found no earlier answer. The search was limited, and a statement of this kind may well be known in another form. See [Not checked](#not-checked) and [audit/PRIOR_WORK.md](audit/PRIOR_WORK.md).

## The source

Y. A. Aliyev, *Inequalities about the area bounded by three cevian lines of a triangle*, Elemente der Mathematik 80 (2025), 137–148, [doi 10.4171/EM/540](https://doi.org/10.4171/EM/540), [arXiv 2401.00930](https://arxiv.org/abs/2401.00930). On page 146:

> As a problem for further exploration, it would be interesting to prove that, in case uvw = 1 (Corollary 2.3, Figure 5), the vertices of the triangle formed by lines G₁S, G₂T, and G₃R are on lines AK, BL, CM.

**The names.** D and K lie on the side BC, E and L on CA, F and M on AB. The paper uses the following ratios. (It writes λ₁, λ₂, λ₃ where we write δ₁, δ₂, δ₃.)

- δ₁ = |BD|/|DC|, δ₂ = |CE|/|EA|, δ₃ = |AF|/|FB|,
- u = |BK|/|KC|, v = |CL|/|LA|, w = |AM|/|MB|.

By Ceva's theorem uvw = 1 means that AK, BL, CM meet in one point H. Then:

| step | points |
|---|---|
| 1 | N = AK ∩ EF, Q = BL ∩ DF, P = CM ∩ DE |
| 2 | R = DN ∩ EQ, S = FP ∩ EQ, T = FP ∩ DN |
| 3 | G₁ = BE ∩ CF, G₂ = AD ∩ CF, G₃ = AD ∩ BE |
| 4 | the lines G₁S, G₂T, G₃R |

(The sign ∩ means the common point of two lines.)

## An example, by hand

Take A = (0, 1), B = (0, 0), C = (1, 0). Let K, L, M be the midpoints of the sides, so u = v = w = 1. The three lines are the medians, and H = (1/3, 1/3):

- AK is the line y = 1 − 2x,
- BL is the line y = x,
- CM is the line x + 2y = 1.

Let δ₁ = 2, δ₂ = 2, δ₃ = 3. So D = (2/3, 0), E = (1/3, 2/3), F = (0, 1/4). The steps give

| | | |
|---|---|---|
| N = (3/13, 7/13) | Q = (2/11, 2/11) | P = (5/9, 2/9) |
| R = (8/29, 14/29) | S = (1/5, 6/25) | T = (15/31, 7/31) |
| G₁ = (1/9, 2/9) | G₂ = (3/5, 1/10) | G₃ = (2/7, 4/7) |

For instance S lies on EQ, which is the line y = (16x − 2)/5, and on FP, which is the line y = 1/4 − x/20. For x = 1/5 both give 6/25.

Now the three lines:

| line | slope | meets |
|---|---|---|
| G₁S | 1/5 | BL in (1/4, 1/4) and CM in (3/7, 2/7) |
| G₂T | −13/12 | CM in (3/7, 2/7) and AK in (3/11, 5/11) |
| G₃R | 9 | AK in (3/11, 5/11) and BL in (1/4, 1/4) |

For G₁S: from G₁ = (1/9, 2/9) to S = (1/5, 6/25) we go 4/45 to the right and 4/225 up, so the slope is 1/5. From G₁ to (1/4, 1/4) we go 5/36 to the right and 1/36 up. From G₁ to (3/7, 2/7) we go 20/63 to the right and 4/63 up. The slope is 1/5 each time.

So the corners of the new triangle are (3/11, 5/11), (1/4, 1/4), (3/7, 2/7). The first one lies on AK, because 5/11 = 1 − 6/11. The second one lies on BL. The third one lies on CM, because 3/7 + 4/7 = 1.

The picture shows the same ratios in another triangle ABC. This makes no difference: an affine map takes one triangle to the other, and it keeps lines and ratios on a line.

## The idea of the proof

Describe each point by three weights X, Y, Z at the corners A, B, C. If uvw = 1, one can choose the units of the three weights so that H has the weights (1, 1, 1). Then the lines AK, BL, CM have the simple equations Y = Z, Z = X, X = Y. Put p = δ₁/u, q = δ₂/v, r = δ₃/w and

W = r(1 − p)X + p(1 − q)Y + q(1 − r)Z.

It turns out that the three new lines have the equations

```math
G_1S:\;(1-pqr)\,X=W,\qquad G_2T:\;(1-pqr)\,Y=W,\qquad G_3R:\;(1-pqr)\,Z=W .
```

This is the key. Where the first two lines meet, X = Y, and this is the line CM. The other two corners are found in the same way.

## What is proved

- **The answer to the question is yes.** Let uvw = 1. If D ≠ K, E ≠ L, F ≠ M and δ₁δ₂δ₃ ≠ 1, then the lines G₁S, G₂T, G₃R form a triangle, and its corners lie on AK, BL and CM. (One corner may be "at infinity". Then the two lines are parallel to the cevian.)
- **In the other cases there is no triangle.** If δ₁δ₂δ₃ = 1, the three lines coincide. If exactly one of D = K, E = L, F = M holds, all three lines pass through H. If two of them hold, one of the lines is not defined.
- **The condition is needed.** If uvw ≠ 1 and D ≠ K, E ≠ L, F ≠ M, then none of the three meeting points lies on its cevian. So outside the special cases each of the three statements is true if and only if uvw = 1.

All proofs are in [PROOF.md](PROOF.md).

## What was known, and by whom

- **Aliyev (2025):** the question, the points and lines, and theorems on the areas of the triangles RST, DEF and G₁G₂G₃. If uvw = 1 and δ₁δ₂δ₃ = 1, the lines DN, EQ, FP meet in one point. This is a theorem of S. I. Zetel, and Aliyev gives a new proof. The paper thanks Francisco Javier García Capitán for pointing out that barycentric coordinates can be used. These are the weights used here.
- The method is standard. We found the statement in no other place, but we would not be surprised if it were known.

## What is not proved

- We give no proof with ruler-and-pencil arguments only. The calculation also shows that G₁S meets BC, G₂T meets CA and G₃R meets AB in three points on one line. By the theorem of Desargues this means that the lines from A, B, C to the corners of the new triangle meet in one point. But Desargues alone does not tell us that these lines are AK, BL, CM. We do not know a short geometric reason for it.
- We say nothing on the areas of the new triangle.

## Check it yourself

```sh
sh check.sh        # about one second, needs Python 3.9
```

Set `PYTHON` to choose an interpreter. [check.py](check.py) uses whole numbers and fractions only. It multiplies out all identities of the proofs with letters. It builds the lines step by step, with the names of the paper, for 2000 random configurations with uvw = 1 and 2000 with uvw ≠ 1. It tests the special cases, and it calculates the example ([check.out](check.out)). [figure.py](figure.py) draws the picture, and check.sh draws it again and compares.

## Not checked

- The text of arXiv 2401.00930 could not be opened on the day of the search. We read the journal version. A later arXiv version could contain the answer.
- We had no list of the papers that cite the source.
- Collections of problems in triangle geometry, and geometry forums, were not searched.

## Use of AI

The notes, the programs, the picture, the refereeing, the search for prior work and the text of this page were made by Claude models (Anthropic). The work was directed by Finnegan Norris. Please cite Aliyev for the question.
