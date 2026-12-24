# When is an inscribed triangle smaller than all three corners?

**In short.** Put a point on each side of a triangle and join the three points. This cuts the triangle into an inner triangle and three corners. By area, by perimeter and by the radius of the inscribed circle, the inner triangle is never the smallest of the four. This is a classic fact. C. Schütz (2005) gave one method of proof for all three, and offered a conjecture about all other ways to measure a triangle. **The conjecture is false in both directions.**

- **The three known measures are exceptions.** Multiply powers of area and perimeter in any way. Unless the result is a power of the area, of the perimeter or of the inradius, every triangle with three different sides has an inner triangle that is smaller than all three corners.
- **A suggestion of the author is among them.** The three circles that touch a triangle from outside are its escribed circles. The product of their radii is area times half the perimeter. So here the inner triangle can be the smallest, although this measure is always smaller for a triangle inside another one.
- **The other direction fails for the shortest side.** It has the local minimum that the conjecture asks for, but the inner triangle is never the smallest.

![Top: an equilateral triangle with side 13, each side divided 8 to 5. The inner triangle has the sides 7, 7, 7, and each corner has 5, 7, 8. Longest side plus half the perimeter is 17.5 inside and 18 in the corners. Bottom: a flat triangle, where area times perimeter is smallest for the inner triangle.](picture.svg)

> **Status (24 December 2026):** settled, the conjecture is false in both directions. The proofs are by hand ([PROOF.md](PROOF.md)), except for one formula about isosceles triangles, which comes from a computer algebra system. The main theorem and the failure of the conjecture in both directions are also **proved in Lean 4** ([lean/](lean/)), so a computer has checked every step of a proof; the directing session compared the definitions in Lean with this page. One AI session found counterexamples for both directions and the general statement. A second one found the general statement independently, wrote the proofs and this page, and checked the counterexamples again. A further AI session (also a Claude model) refereed the proofs and this page on 24 December 2026. It proved the main theorem again, derived the formula from computer algebra again with its own program, and found no error in the main results. Its corrections are included, among them a wrong labelling in one example and the case of negative powers. No human expert has checked the page. We found no earlier answer in the places searched, see [prior work](#prior-work).

## An example by hand

Take an equilateral triangle with side 13. Go around it and divide each side in the ratio 8 : 5, as in the picture. Each corner has a 60° angle between sides of the lengths 5 and 8. By the law of cosines its third side is √(25 + 64 − 40) = 7. So each corner has the sides 5, 7, 8, and the inner triangle has the sides 7, 7, 7.

Now measure a triangle by its longest side plus half its perimeter:

- inner triangle: 7 + 21/2 = 17.5,
- each corner: 8 + 20/2 = 18.

The inner triangle is the smallest. But this measure is *monotone*: a triangle inside another one always has a smaller value. For a monotone measure the conjecture says that this cannot happen.

By perimeter alone the corners are smaller, with 20 against 21. The longest side tips the balance.

## What was asked

**Christian Schütz**, *Ein Extremalproblem für einbeschriebene Dreiecke*, Elemente der Mathematik 60 (2005), 155–172, [doi:10.4171/EM/46](https://doi.org/10.4171/EM/46). (The DOI and zbMATH file the paper under volume 61, 2006.) A *measure* μ ("metrische Dreiecksgröße") is there a symmetric function of the three sides of a triangle. The paper asks for nothing more, such as continuity or a fixed degree. A *μ-minimal configuration* is an inscribed triangle with a smaller value than each of the three corners. In Fig. 3 the points B and C are fixed, a point A' moves on the side AC, and the triangle A'BC is measured. Page 171:

> "Vermutung. Genau dann, wenn die metrische Dreiecksgröße µ als Funktion der Strecke A′C in Fig. 3 ein lokales Minimum hat, existiert eine µ-minimale Konfiguration."

In English: "Conjecture. A μ-minimal configuration exists if and only if the measure μ has a local minimum as a function of the segment A′C in Fig. 3." (Our translation.)

The author offers this carefully. The sentence before it says that one could think of "a conjecture of this kind" ("eine Vermutung der Art"), and the paper ends with an invitation to study more measures.

**What the author proves.** If μ is monotone and has a minimal configuration, then it also has a configuration with four equal values that is not the one with the midpoints. (The proof turns the sides until values become equal, so it needs a μ that changes continuously.) From this the paper gets that area, perimeter and inradius have no minimal configuration. The radius of the circumscribed circle has one, and it is not monotone. The conjecture says that this is the general rule. The author names three more measures: the product of the sides, and the product and the sum of the radii ρ_a, ρ_b, ρ_c of the escribed circles.

**How we read it.** "Exists" means: for some triangle ABC. For one fixed triangle the rule already fails for the circumradius. The paper notes that a right-angled triangle has no minimal configuration for it. But there the circumradius has a local minimum when A' moves on the longest side. Our counterexamples do not depend on this. The first kind has no local minimum in any triangle, and the second kind has no minimal configuration in any triangle.

## The answer

Write F for the area, U for the perimeter and ρ = 2F/U for the inradius.

**Theorem.** Let μ = FⁱUʲ with real numbers i, j. If i, j and i + j are all different from 0, then every triangle with three different sides has a μ-minimal configuration, and there are such configurations as close to the midpoints of the sides as we like.

If i ≥ 0 and i + j ≥ 0, not both 0, then μ is monotone. So there is no local minimum, and the direction "minimal configuration ⇒ local minimum" fails for all of these products with i, j and i + j different from 0. The case i = j = 1 is twice ρ_a ρ_b ρ_c. The exceptions are the powers of F, of U and of ρ. For positive powers the author proved that there is no minimal configuration. Negative powers turn the order round, and for them the triangle with side 13 above is an example: there the inner triangle has the largest area, perimeter and inradius. So within this family the answer is complete: a minimal configuration exists in some triangle, unless μ is constant or a positive power of F, of U or of ρ.

**Why are area, perimeter and inradius special?** Start with the three midpoints. All four triangles are then congruent, so every measure has four equal values. Now move the three points a little. For each corner, look at how much it gains against the inner triangle. To first order the three gains are linear in the three movements. We want all three gains to be positive.

- For the area the three gains have the sum 0. To first order, what one corner wins the other corners lose, and the inner area does not change. So the gains cannot all be positive.
- For the perimeter and for the inradius there is also a fixed relation: a sum of the three gains with positive weights is 0.
- For all other products there is no relation. Every three gains can be reached, so also three positive ones. This is a determinant with three rows. It is a constant times

i · j · (i + j) · (a − b)(b − c)(c − a) / (abc),

where a, b, c are the sides. The first three factors vanish exactly for perimeter, area and inradius.

**A concrete example for F · U.** The triangle A = (0, 0), B = (3000, 0), C = (−600, 75) with X = (1272, 36) on BC, Y = (−328, 41) on CA and Z = (1400, 0) on AB, as in the lower picture. Areas are in units of 1/5625 of ABC.

| | area | perimeter | area × perimeter |
|---|---|---|---|
| inner triangle XYZ | 1424 | 3461.46 | 4 929 119 |
| corner A | 1435 | 3459.04 | 4 963 721 |
| corner B | 1440 | 3461.34 | 4 984 331 |
| corner C | 1326 | 3746.53 | 4 967 900 |

The gains are small, here about 0.7 percent. PROOF.md checks this example with round numbers.

**The other direction.** Measure a triangle by its shortest side. In the triangle (t, 0), (4, 3), (0, 0) this is 3 for t = 4 (sides 3, 4, 5), and it is larger for all other t between 3 and 8. So there is a local minimum. But each side of the inner triangle is also a side of a corner. So the shortest side of the inner triangle is also in a corner, and this corner is not larger.

This second example is weaker than the first ones. The shortest side is not a smooth function: it has a kink where the two shortest sides are equal. For smooth measures the midpoint argument usually gives a minimal configuration, with or without a local minimum. We do not know whether this direction holds for all smooth measures with a strict local minimum. (Without the word "strict" a constant measure is a trivial counterexample.)

## Isosceles triangles

If two sides are equal, the determinant is 0. For i > 0 and i + j > 0 the first order then does not decide. The second order does ([PROOF.md](PROOF.md), Section 6):

- **For i, j > 0,** so also for F · U, an isosceles triangle has no minimal configuration near the midpoints. Far from the midpoints we do not know. A numerical search over ten shapes, from very flat to very slim, found none.
- **For j < 0 < i + j** very slim isosceles triangles do have one. An example is F³/U² with base 1 and height 20.

## Which measures have a minimal configuration?

| measure | monotone | minimal configuration | source |
|---|---|---|---|
| area F | yes | no | classic, see below |
| perimeter U | yes | no | classic |
| inradius ρ | yes | no | L. Dresel, C. Schütz |
| circumradius R | no | yes | C. Schütz |
| product of the sides abc | no | yes | C. Schütz (stated), example in PROOF.md |
| ρ_a ρ_b ρ_c = F U/2 | yes | yes | this page |
| ρ_a + ρ_b + ρ_c = 4R + ρ | no | yes | this page |
| FⁱUʲ with i, j, i + j ≠ 0 | if i > 0 and i + j > 0 | yes | this page |
| longest side + ε · U, 0 < ε < 1 | yes | yes | this page |
| shortest side | no | no | this page |

The circumradius is not monotone, because a very flat triangle has a huge one. The same reason applies to 4R + ρ.

**A quick test.** Fix one side and the angle of 60° opposite to it. If among these triangles the equilateral one does not have the largest value of μ, then a minimal configuration exists. The example with 5, 7, 8 and 7, 7, 7 is of this kind.

## What is known and what is added

**The classic case.** H. Debrunner published the question for area and perimeter in 1956 (Aufgabe 260, Elem. Math. 11, p. 20), and it is attributed to E. Trost and P. Erdős. We take the following from the review of Schütz's paper by V. Pambuccian in zbMATH (Zbl 1128.51007), and did not read these papers:

- A. Bager proved the area case in 1957. It came back in 1960 as a problem of J. Rainwater (a pseudonym), solved by P. H. Diananda.
- L. A. G. Dresel proved the perimeter case in 1961, and also the case of the inradius. Further proofs are by R. Breusch (1962), H. T. Croft (1965) and E. Szekeres (1967).
- The review notes that Schütz believed the perimeter case to be open, as N. D. Kazarinoff had stated it as a conjecture in 1961.

**A different generalisation.** For the area, W. Janous (2006) asked how far the minimum of the three corners can be replaced by a power mean. Janous conjectured the best exponent. V. Mascioni (2007) proved it, C. L. Frenzen, E. J. Ionascu and P. Stănică (2007) and C. Blatter (2008) gave other proofs. We know these papers from their reviews in zbMATH. This is about means of areas and not about other measures.

**Added here:** the counterexamples for both directions, the theorem on products of powers with the reason for the three exceptions, and the remarks on isosceles triangles. The theorems of the source are not affected.

**Not answered:** isosceles triangles far from the midpoints, smooth measures with a strict local minimum, and a full description of the measures with a minimal configuration.

This is a small result on a remark at the end of a paper.

## Prior work

**The search (24 December 2026).** We found no earlier answer in these places:

- zbMATH: title searches for inscribed triangles with inequalities, perimeters and exradii, for the Erdős–Debrunner inequality and for the German words of the title, and one search in plain words. The reviews of Schütz (2006), Janous (2006), Mascioni (2007), Frenzen, Ionascu and Stănică (2007) and Blatter (2008) mention no answer. One more title search, with the word "corner", got no reply from the server
- OpenCitations: no paper is listed as citing the source;
- DataCite: the author's name with triangles, records on inscribed triangles, corner triangles and the Erdős–Debrunner inequality, and records linked to the DOI of the source;
- one extended web search for papers that cite the source;
- our own list of results, and public lists of recent proofs made with AI, by the names of the authors above and by subject words.

**Two hits that we could not read in full.** A preprint of M. Aassila (4 October 2026, [hal-05777110](https://hal.science/hal-05777110)) studies the Erdős–Debrunner inequality for one family of inscribed triangles. Its summary is about power means of areas. A paper in the Bulletin of the Malaysian Mathematical Sciences Society is about the perimeter inequality. We know it only from a search result.

**Not searched:** GitHub, Google Scholar and MathSciNet.

## Checking

```sh
sh check.sh     # about one second, needs Python 3.9
```

[lean/](lean/) has a proof in Lean 4 with Mathlib, without gaps (`sorry`) and with the three standard axioms only: the main theorem for all triangles with three different sides, the conjecture in both directions, the example with side 13, and the classic fact for the area. The classic facts for perimeter and inradius and the part on isosceles triangles are not in Lean. [lean/README.md](lean/README.md) explains the statements.

[check.py](check.py) works with exact fractions, and square roots are enclosed between two fractions ([check.out](check.out)). It checks all examples on this page. It tests the determinant for 16121 choices of sides and exponents, and it compares the first and second order with exact configurations. It also builds minimal configurations for eleven products in the triangle 13, 14, 15. At the end, six false statements must be recognised as false ("planted errors" in the output). The numerical search for isosceles triangles is not included. [picture.py](picture.py) draws the picture.

## Use of AI

The examples, the proofs, the programs, the picture, the search and the text of this page were made by Claude models (Anthropic). The work was directed by Finnegan Norris. Please cite Schütz for the conjecture.
