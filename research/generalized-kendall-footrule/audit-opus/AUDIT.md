SOUND WITH FIXES

> *This report was written on an earlier draft. Its required corrections have been applied since. Some files it names were working files and are not published here; `RESULT.md` is now `README.md`.*

The arithmetic and proofs are right for the formulas as printed. The write-up must say clearly that the authors' talk and their proof use a different footrule, and that the counterexample does not touch that one.

## What the paper says

I read pp. 573-576 of the proceedings PDF as page images (SHA-256 b39c5834...0bec), the author manuscript and the slides. The quotation after Theorem 17 is exact and is on p. 576. Equations (8)-(12), Definitions 2-3, p_1 = 1 and the rule for fixed points match the write-up.

The paper is not consistent about F*. Two choices matter.

**Which footrule.**
* Printed: (9) and (12) take the absolute value of a difference of two full prefix sums.
* Slot: item i pays its distance to each item whose new rank is a slot it crosses. This is what slide 32 draws, term by term, just above the printed formula. It is also what section 4.3 uses (the type I and II terms with s(j) in [i, s(i))). The paper assumes the two agree. They agree when all distances are equal, but not in general.

**What the inverse means in (10).**
* Fixed labels: use the same D for s^-1. This is the literal reading. It makes the symmetrisation do something. It also gives the paper's own tight example exactly: D_ab + D_ac + D_bc + D_ca, so K* = 1 and F* = 3.
* Data travel: relabel D by s. Section 4.2 needs this for its claims that K*(s) = K*(s^-1) and that relabelling changes nothing. But then the printed F' is already symmetric, so (10) does nothing, and the paper's tight example gives F* = 2, not 3.

So the fixed-label reading is genuine. The authors' own example agrees with it. It is not the only one.

| Footrule | Inverse | K* <= F* | F* <= 3K* |
|---|---|---|---|
| printed | fixed labels | false, 711 > 614 | false, 22 > 21 on four items; unbounded |
| printed | data travel | false, 711 > 614 | true, F* = F'* <= 2K* |
| slot | no symmetrising | true (EXTENSION, Theorem 1) | false, 22 > 21 |
| slot | data travel | true (same) | false, 140 > 135 on five items |
| slot | fixed labels | false, 80 > 74.5 on five items | false, 22 > 21 |

The slot rows are for unit weights. The slot results are new and unreviewed; see [the revised slot proof](../slots.md).

The main counterexample therefore survives both readings of the inverse and the three position conventions I tried, but not the slot reading, where the same data give F = 1014 > 711.

**Position factors.** With the literal p_1 = 1 and every delta = 1, p = (1,1,2,3,4,5), which is not the identity. The example still works: K* = 14826/25 = 593.04 > 539.68 = 13492/25 = F*. The choice delta_1 = 2 is not needed. The talk's convention p_i = sum from j=2 to i of delta_j gives 711 and 614 again.

## What I checked

* Six items: by hand and with my own program (`readings.py`). K = 711, F' = 614 in both directions, and F = 614 under either inverse. q = 5 already works (39 > 38).
* The family: by hand, and by program for m <= 8 and four values of q. The permutation is an involution that swaps the classes. The limit 3/2 is right.
* Identity (A), R <= 2K, and bound (B) with its sharpness for h = 4: every step holds.
* Section 5 (constant 3 with fixed labels), section 6 (the rotation) and section 7 (both directions of the reduction): every step holds.
* The 485 certificates: my own checker (`cert_check.py`) finds the right set of 485 words (1, 26 and 458 for n = 5, 6, 7), and every coefficient is nonnegative. A separate linear program gives largest K/R = 1, 1.1 and 1.125 on those words, so 9/8 is attained at n = 7.
* The gap in the paper's right half of Theorem 17: correct as described. Lemma 13 charges D_ij to a slot term, but in (9) that term can be cancelled. The gap shows the proof does not cover (9). It does not show that K* <= 3F* is false.
* I searched for K/R > 3/2 by linear programming over metrics, with a random search over permutations up to n = 14, weights, and limiting families. Nothing exceeded 3/2.
* Author checkers and mutation tests pass in a scratch copy (17 corruptions rejected). Lean compiles with axioms propext and Quot.sound only.
* Lean proves the six-item values and strict inequality, the metric laws, the six position coordinates and the five-item rotation, all with fixed labels and unit weights. It does not prove the family, (B), the constant 3, the reduction, unboundedness or the 485 certificates. The prose says so.

## Required fixes

**1. RESULT.md, replace the line "For the printed Definitions 2-3, with symmetrization (10), K*=711>614=F* on six items." with:**

> For the footrule as printed in Definition 3, with symmetrization (10), **$`K^*=711>614=F^*`$** on six items. This holds whether or not the item data travel with the inverse permutation.
>
> **Scope.** The paper uses two different footrules. The printed formulas (9) and (12) take the absolute value of a difference of prefix sums. Slide 32 of the authors' talk and the charging proof in §4.3 instead add up the distances from each item to the items in the slots it crosses. The two agree when all distances are equal, but not in general. Our counterexample is to the conjecture for the printed formula. It is not a counterexample for the slot version, where the same data give $`1014>711`$.

**2. RESULT.md, replace the sentence "In the opposite direction F*/K* is unbounded under this convention, contradicting the left side of Theorem 17." and the rest of that bullet, up to "The main six-item disproof works either way.", with:**

> In the opposite direction $`F^*/K^*`$ is unbounded under this convention, so the left side of Theorem 17 fails for the printed formula read this way. Four items suffice. Take the rotation $`(2,3,4,1)`$, unit weights, distance 1 among items 2, 3, 4 and distance 5 from item 1. Then $`K^*=7`$ and $`F^*=22>21`$. This reading is the literal one. It also reproduces the paper's own example of $`F^*=3K^*`$, which is the three-item case of a family with $`F^*=nK^*`$ if zero distances are allowed, as they are there. The paper is not consistent on this point, however. Section 4.2 states $`K^*(\sigma)=K^*(\sigma^{-1})`$, which requires the item data to travel with the inverse. Under that reading the left side is true for the printed formula, with the better constant 2, and the paper's tight example gives 2 instead of 3. The main six-item disproof works under both readings.

**3. proof.md section 3, replace "The present audit does not attempt to repair the mappings or decide a conjecture about $`T`$." with:**

> The quantity $`T`$ is the one drawn on slide 32 of the authors' talk and used in their §4.3, so it may be what they intended. The six-item example does not refute $`K\le T`$, and nothing in this note does.

If Theorem 1 of EXTENSION.md passes review, say instead that K <= T is true for unit weights, and give the proof.

**4. proof.md section 6, add after "the left inequality of Theorem 17, F*/3 <= K*, fails.":**

> This is the literal reading of (10), and it reproduces the paper's own example $`F^*=3K^*`$. It conflicts with the statement $`K^*(\sigma)=K^*(\sigma^{-1})`$ in the paper's §4.2. If the item data travel with the inverse, then $`F^*=F'^*\le2K^*`$ by (A), and the left inequality is true.

**5. proof.md, end of "Statement and conventions", replace the last sentence ("In particular we do not need ...") with:**

> The choice $`\delta_1=2`$ is only for clean numbers. With every $`\delta_i=1`$ and the printed $`p_1=1`$, the six-item example gives $`K^*=593.04>539.68=F^*`$.

**6.** Rebuild ranking-result.zip after the edits. It holds the old text. [Working files omitted.]

## Advice on wording

Do not say "Theorem 17 is false" without naming the formula and the reading. Do not say the authors' conjecture is settled without the scope paragraph in fix 1. Send the authors the slot question with the note, since they can say which footrule they meant.

## Not checked

* The novelty search. I did not repeat it.
* The paper's Lemma 8 (triangle inequality for F_D) and Lemmas 12 and 15.
* The general bound K <= 3R/2, which stays open.
