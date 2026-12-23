# Disks in triangles and hexagons: one conjecture is false, one is true

**In short.** Take some equal coins and put them flat on a table, without overlap. Now draw a triangle, or a hexagon, around all of them. How small can its area be? In 2022 Orgil-Erdene Erdenebaatar and Uuganbaatar Ninjbat studied this question and stated three conjectures. This page is about two of them.

- **Hexagons.** Seven coins fit well into a regular hexagon: one in the middle, six around it. The same is true for 19, 37, 61, … coins. The conjecture says: if you take one coin away, you cannot find a smaller hexagon. **This is false, for all these numbers.** The picture shows a smaller hexagon for six coins. The authors' own theorems already lead to such examples, so this is only a small correction.
- **Triangles.** 1, 3, 6, 10, 15, … coins fit well into a triangle with equal sides, like the balls at the start of a game of pool. The conjecture says that no other triangle is smaller, whatever its shape. (Among triangles with equal sides this has been known since 1961, by a result of N. Oler.) The authors proved it for 1, 3 and 6 coins. **It is true for all these numbers.** The proof is a few lines long. It uses a known theorem of N. Oler from 1961.

![Left: seven disks in a regular hexagon, the two disks at the bottom are grey. Right: the bottom and the top side have moved up, the two grey disks are gone, and one new grey disk is at the top](hexagons.svg)

*Left: the smallest hexagon for seven disks. Right: a smaller hexagon for six disks. The bottom and the top side of the old hexagon (dashed) move up. Two disks go, one comes.*

> **Checking status (23 December 2026):** short hand proofs, with exact computer tests. The proof for triangles rests on Oler's inequality. We quote it in the form given by Folkman and Graham (1969). The notes on the hexagon conjecture were refereed once, by a separate AI session with its own programs. That referee found them right and gave the simpler picture shown here. The referee also added the proof for triangles, the statements on the perimeter and the remarks on other readings of the hexagon conjecture. These additions were proved again line by line, and most of them tested by a program, when this page was written. Then a third AI session refereed this page and all proofs. It found the proofs right, compared the quotations and Oler's inequality with the sources, and asked for corrections of the text, above all on what was known before. The corrections have been made, but nobody has read the corrected text again. Nothing is checked in Lean. There has been no peer review, and no human expert has checked it.

> **Prior work (23 December 2026):** we found no earlier answer. The search was limited. The result on triangles may be a direct corollary of Oler's inequality that is known to experts. See [Not checked](#not-checked) and [audit/PRIOR_WORK.md](audit/PRIOR_WORK.md).

## The source

O.-E. Erdenebaatar, U. Ninjbat, *The smallest convex k-gon containing n congruent disks*, Elemente der Mathematik 77 (2022), 122–137, [doi 10.4171/EM/451](https://doi.org/10.4171/EM/451), [arXiv 2102.02568](https://arxiv.org/abs/2102.02568). The question, on page 123:

> **Problem 1.** For k ≥ 3, find the smallest-area convex k-gon containing n ∈ N unit radius ("unit" in brief) disks without an overlap.

The two conjectures, on page 135:

> **Conjecture 1.** If n = m(m+1)/2, i.e. the m-th triangular number, then the smallest triangle containing n unit disks is the equilateral triangle of side 2(m − 1) + 2√3.

> **Conjecture 3.** If n ∈ N is a centred hexagonal number, then the smallest hexagon containing n disks is the same as that containing n − 1 disks.

**What the words mean.** *Smallest* means smallest area. A *hexagon* is any convex polygon with six sides, not only a regular one. This is Problem 1 with k = 6. The *centred hexagonal numbers* are 3m(m − 1) + 1, that is 1, 7, 19, 37, 61, … (For the number 1 the conjecture says nothing useful, because no disk remains.)

**What this does not touch.** The theorems of the paper are not affected. On the contrary, we use one of them: for these n the smallest hexagon is the regular one with side 2(m − 1) + 2/√3 (Theorem 5). The authors offer Conjecture 3 as an analogy at the end of the paper.

## Seven disks and six disks, by hand

All disks have radius 1.

**Seven disks.** The regular hexagon around them has the side s = 2 + 2/√3 ≈ 3.155. The area of a regular hexagon is (3√3/2)s². Here s² = 16/3 + 8/√3, so the area is

8√3 + 12 ≈ 25.86.

By the theorem of the authors no hexagon with seven disks is smaller.

**Six disks.** Move the bottom side up by √3, the distance of two rows. The two disks in the bottom row are now outside. Move the top side up by √3 too. Now there is place for one more disk on top.

- *Lost:* a strip of height √3 at the bottom. It is a trapezoid with the parallel sides s and s + 2, so its area is √3(s + 1).
- *Gained:* a strip of height √3 at the top. It is a trapezoid with the parallel sides s and s − 2, so its area is √3(s − 1).

The difference is 2√3 ≈ 3.46. So there is a hexagon with six disks and the area

6√3 + 12 ≈ 22.39.

It is clearly smaller. So for n = 7 the smallest hexagon for n disks is not the same as for n − 1 disks.

**All larger numbers.** The same picture works every time. The bottom row has m disks, and the new row on top has m − 1 disks. The area is smaller by exactly 2√3.

| n | 7 | 19 | 37 | 61 |
|---|---:|---:|---:|---:|
| area of the smallest hexagon for n disks | 25.86 | 69.03 | 132.99 | 217.74 |
| area of our hexagon for n − 1 disks | 22.39 | 65.57 | 129.53 | 214.28 |

## Triangles

![Ten disks in rows of 4, 3, 2 and 1 in an equilateral triangle. A dashed smaller triangle goes through the centres of the outer disks](triangle.svg)

*Ten disks. The dashed triangle contains all centres.*

**The idea of the proof.** Take any triangle that contains n disks. All centres lie in a smaller triangle with the same angles, at distance 1 from the sides (dashed). Two facts are needed:

1. **Oler's inequality.** If a convex shape has area A and perimeter P, and it contains n points with mutual distances at least 2, then n ≤ A/(2√3) + P/4 + 1.
2. **Among all triangles with the same perimeter the equilateral one has the largest area.**

The first fact says that the dashed triangle must have some size. The second one says that the equilateral triangle needs the least perimeter for this. If n is a triangular number, there is equality in both places for the equilateral triangle. A short calculation gives the area of the outer triangle. For ten disks it is 18 + 12√3 ≈ 38.78.

## What is proved

- **Conjecture 3 is false for every centred hexagonal number n = 7, 19, 37, …** There is a hexagon with n − 1 disks whose area is smaller by 2√3. By Theorem 4 of the authors it is a smallest hexagon for n − 1 disks. So the two smallest areas differ by exactly 2√3.
- **Conjecture 1 is true for all m, if we use Oler's inequality.** The equilateral triangle with side 2(m − 1) + 2√3 is the only triangle of smallest area for m(m + 1)/2 disks.
- **The same triangle has the smallest perimeter.** The authors leave the question for the perimeter open (page 136).
- **For n = 3m(m − 1) + 1 disks** the regular hexagon with side 2(m − 1) + 2/√3 has the smallest area and the smallest perimeter among all convex polygons with at most six sides. For the area this is the theorem of the authors. Our proof uses Oler's inequality in place of the inequality of Wegner.
- **For the perimeter, Conjecture 3 is false at least for n = 7.** One disk with five disks around it fits into a hexagon of perimeter 18.87. Seven disks need 18.93.

All proofs are in [PROOF.md](PROOF.md).

## What was known, and by whom

- **Erdenebaatar and Ninjbat (2022):** the question, a lower bound for the area for all k and n (Theorem 4), the smallest polygons in many cases (Theorem 5), and the conjectures. They proved Conjecture 1 for m = 1, 2, 3. Part (c) of their Theorem 5 gives the smallest hexagons for all numbers of disks except 2 and some "exceptional" numbers, the smallest of which is 121. So the counterexamples for n = 7, 19, 37, 61 and 91 can be read off from their paper.
- **N. Oler (1961):** the inequality on points in a convex set, and with it the case of *equilateral* triangles ([doi 10.4153/CMB-1961-018-7](https://doi.org/10.4153/CMB-1961-018-7)): an equilateral triangle that contains m(m + 1)/2 unit disks has at least the side 2(m − 1) + 2√3. This page adds only the step from equilateral triangles to triangles of any shape.
- **J. H. Folkman and R. L. Graham (1969):** a short proof of the inequality for all compact convex sets ([doi 10.4153/CMB-1969-096-7](https://doi.org/10.4153/CMB-1969-096-7)). Erdenebaatar and Ninjbat cite both papers.
- All tools are classical. A specialist may well say that Conjecture 1 is a direct corollary of Oler's inequality. We do not know whether somebody has written it down.

## What is not proved

- **Conjecture 3 for regular hexagons only.** This is another question: is the smallest *regular* hexagon for n − 1 disks the same as for n disks? Our example says nothing on it, because the new hexagon is not regular. For n = 7 it is true (a short proof is in [PROOF.md](PROOF.md)). We do not know a proof for n = 19 or any larger n. In the [table of the best known packings in a regular hexagon](https://www.packomania.com/chx/chx.html) (seen on 23 December 2026) the printed values for n − 1 and for n disks are equal for all n = 7, 19, 37, …, 469. So the conjecture may well be true in this reading, but a table is not a proof.
- **Conjecture 2 of the authors.** It says that the smallest triangle stays the same if one disk is taken away from a triangular number n > 3 of disks. The authors call it a new version of a conjecture of Erdős and Oler, which is about equilateral triangles. Proofs of the conjecture of Erdős and Oler were announced in December 2026. We have seen only search results on them. We did not work on Conjecture 2.
- The perimeter version of Conjecture 3 for n = 19 and larger n.

## Check it yourself

```sh
sh check.sh        # about one second, needs Python 3.9
```

Set `PYTHON` to choose an interpreter. [check.py](check.py) calculates with whole numbers, fractions and numbers a + b√3 only. It places all disks for n = 7 to 271 in the two hexagons and compares the areas. It checks the formulas in the proofs for m up to 300. It also tests the steps of the proofs on random triangles and polygons, and Oler's inequality on random polygons with corners in the triangular lattice ([check.out](check.out)). These tests cannot replace a proof of Oler's inequality. The short proof for regular hexagons and n = 7 is not tested by the program. [figure.py](figure.py) draws the two pictures, and check.sh draws them again and compares.

## Not checked

- The referee of this page read Oler's note of 1961 (*A finite packing problem*) and the paper of Folkman and Graham. They contain the inequality and the case of equilateral triangles, and nothing on triangles of other shapes. **Not read:** Oler's long paper (Acta Mathematica 105 (1961), 19–48) and the book of K. J. Böröczky, *Finite Packing and Covering* (2004). The statement for all triangles may be there.
- We read the journal version of the source. arXiv 2102.02568 has one version only, of February 2021; its text was not compared.
- We had no list of the papers that cite the source.

## Use of AI

The notes, the programs, the pictures, the refereeing, the search for prior work and the text of this page were made by Claude models (Anthropic). The work was directed by Finnegan Norris. Please cite Erdenebaatar and Ninjbat for the questions and Oler for the inequality.
