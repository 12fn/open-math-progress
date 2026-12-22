# Can every square-twist pattern in Hull’s grid fold flat?

> Hull (p. 4, after Theorem 3.5) writes: "We conjecture that all of these MV-assignments of S(m, n) are globally flat-foldable as well, but Theorem 3.5 should be viewed as an upper bound for global flat-foldability."

> **Checking status (22 December 2026). AI-generated, read by two AI referees, no human review.** The [referee](audit-opus/AUDIT.md) read an earlier draft. The corrections include a restriction on the lengths for twists that all turn the same way. **Re-checked on our other machine by a separate AI session** (also Claude): it read this version of the proofs, wrote its own geometry and solver, and found no error. The [stronger bound for short pitches](short-pitches.md) has a separate review history. There is no Lean formalization.

**Yes, for the grid Thomas C. Hull drew, in every rectangular size.** In this pattern each small square of paper turns through 90°. Four pleats run out from it. Arrange many twists on one sheet so that neighbors turn in opposite directions. Mark every crease as a mountain or a valley. If the creases work around each corner separately, the whole sheet can fold flat.

[Proof](proof.md) · [Short pitches](short-pitches.md) · [Mixed directions](mixed.md) · [Prior work and credit](PRIOR_WORK.md) · [Open questions](CONJECTURES.md) · [Checks](verification.md) · [Referee report](audit-opus/AUDIT.md)

## In plain words

A mountain makes a ridge. A valley makes a trough. An MV-assignment tells you which to make at each crease. A *local* test looks at one corner at a time. A *global* fold also needs a consistent answer to a different question. Wherever several pieces of paper land on top of one another, which one goes above which?

Hull counted the assignments that pass the local tests in [§3.1, Figure 2 and Theorem 3.5](https://arxiv.org/pdf/1601.02727#page=4). The question above also appears in [*Origametry*, chapter 7](https://www.cambridge.org/core/books/abs/origametry/counting-flat-folds/6D14DA45F6CEC02E3A37CBB47ADB70DF). The answer makes Hull’s upper bound exact for the illustrated grid.

![Four twists with alternating turns. Neighboring centers are four diamond radii apart.](pitch.svg)

**Example.** Each pleat gives one choice. Once you set the longer crease of the pleat, the shorter crease and each sloping end crease take the opposite sign. The 2 × 2 sheet has four pleats joining twists and eight running to the edge. That gives $`2^{4+8}=4{,}096`$ assignments. All 4,096 fold. We count the markings on the sheet, counting rotations separately. A marking counts once even if several layer orders work.

## How close can the twists be?

Measure distances on the unfolded sheet in units of the distance from a diamond’s center to a tip. The *pitch* is the distance between neighboring centers in a row or column.

Hull's text gives no spacing and the figure has pitch 4, where the conjecture is true. The failures below pitch 3 concern arrays more tightly spaced than any Hull draws. They limit how far the statement extends and are not an error in Hull's paper.

**Theorem.** Take $`m`$ rows and $`n`$ columns of mirror-alternating diamonds, with the straight paired creases shown above. Each column gap and each row gap may be chosen separately. Each pitch must exceed 2 and each distance from the outer centers to the corresponding edge must exceed 1 to keep the same crease pattern. The drawing has margins 2.

**Every locally valid assignment folds exactly when every pitch is at least 3.** In that case the number of globally foldable assignments is

```math
2^{2mn+m+n}.
```

**Two twists show why 3 matters.** Put two centers $`5/2`$ apart, with margins 2. Use the top row’s orientation in the picture. Mark the longer side of every pleat valley and all other creases mountain. This passes every corner test. After folding, the rectangle B between the two upward pleats U and V is only $`5/2-2=1/2`$ unit wide. Each pleat is one unit wide. Both have to go above B.

![If U lies below V it cuts through the right turn. If V lies below U it cuts through the left turn.](obstruction.svg)

These are cross sections with the layers pulled apart. U joins B on the left, V on the right. Whichever lies lower would have to pass through the other fold. For this sheet just **32 of the 128** locally valid markings fold. At pitch 3 all 128 work.

## Why the positive result holds

First find where every face of the paper lands by reflecting across creases. Divide the image into small rectangles. In each one, start with the piece of paper that covers it. Add the layers that fold in from its sides, then the layers that come around the corners. Give the two incoming pleats on any one piece a fixed order whenever both are on the same side.

The proof checks what happens as you cross each edge of a rectangle. Sheets that continue across it keep their order. A returning fold never traps a continuing sheet. At pitch 3 two folds can lie on the same line. They can nest without crossing. This gives local stacks that agree wherever they meet.

## Further results

For an acute angle $`\theta`$ between a pleat crease and the adjoining square side, set $`k=\cot\theta`$. Measure lengths in pleat widths. The diamonds above have $`\theta=45^\circ`$ and $`k=1`$.

| Pattern | Result | Proof |
|---|---|---|
| Mirror grid, $`\theta\le45^\circ`$ | The exact pitch threshold is $`k+2`$. Above 45° even one twist with long arms can fail. | [§§2–5](proof.md) |
| Mirror grid, all pitches strictly between $`k+1`$ and $`k+2`$, $`k\ge1`$ | At most $`2^{mn+m+n+1}`$ assignments fold. | [Disjoint pairs](short-pitches.md) |
| Square twists all of one handedness, all pleats of one common length ℓ | For θ≤45° every ℓ>0 works for the periodic pattern and for every patch cut from it with signs inherited from whole pleats. The usual stepped m by n patch has the same count. Unequal gaps, or outer arms longer than the periodic pattern provides, are not covered and can fail | [§6](proof.md) |
| Any compatible mix of twist directions, $`k\ge1`$ | A displacement of at least $`k+2`$ along each connecting pleat suffices. | [Appendix](mixed.md) |
| Regular triangles and hexagons joined by parallelograms | All assignments work through 30° for any two positive side lengths, one common to all triangles and one common to all hexagons. This uniform angle limit is sharp. | [§6](proof.md) |
| Two mirror diamonds, margins 2, $`2<d<3`$ | Two sign tests characterize the 32 assignments that fold. | [§7](proof.md) |

For patches cut from periodic patterns the signs are inherited from whole pleats. Cutting a pleat into pieces and marking them independently is outside the result.

## Credit and limits

* **Hull** gave the local count and posed the global question. **Greenberg, Gong, Magleby and Howell** (2011) gave all 16 assignments for one twist. **Kawasaki and Yoshida** (1988) illustrated a folded 4 × 4 array.
* **Ma, Zang, Chen and You** (2022) described refolding square arrays with restricted signs. Their count for 2 × 2 is 256 before identifying rotations. **Witham** (2022) explained why joined tiles can cross and gave cyclic obstructions above 45° for squares and 30° for triangles.
* The [prior-work search](PRIOR_WORK.md) found no earlier proof for all assignments in Hull’s rectangular grids, sharp pitch rule, or general layer construction for the other families above. The search was limited.

The result concerns a finished flat fold of paper of zero thickness. It gives no rigid folding motion. [Which individual assignments work in larger grids below the threshold?](CONJECTURES.md) That remains open here.

## Running the checks

Run `bash verify.sh` from this folder. It uses Python 3.10 or later, the standard library and `diff`, offline. Set `PYTHON` to select the interpreter. The optional referee tests use `python-sat`. The script reports skipped steps.

The general theorems are proved on paper. For the count of 32, a [standalone checker](checks/stripcheck.py) verifies the 32 positive cases using exact arithmetic. The proof rules out the other 96. [Verification details](verification.md) explain the other tests. No result has been checked in Lean.
