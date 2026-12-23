# Colouring the segments of ten points: a rule that first fails at n = 10

**In plain English.** Mark some points in the plane, no three on a line, and draw all segments between them. Colour the segments. Two segments that do not meet, that is, that have no common point, need **different** colours. How few colours are enough?

If the points are the corners of a convex polygon, the answer is known. For other sets there is a natural rule: take a largest convex subset, colour the segments inside it as well as possible, and give each remaining point one new colour for all its other segments. The doctoral thesis of Mario Lomelí Haro (San Luis Potosí, 2021) conjectures that nothing does better than this rule.

**The answer.** The rule is right for every set of at most nine points. For **every size n ≥ 10** there is a set for which it is not right. The smallest example has ten points.

**An example you can check by hand.** Take the nine corners of a regular nonagon and its centre. Nine corners need 6 colours, and the centre gets a new one, so the rule gives **7**. But **6 are enough**:

![The regular nonagon with its centre, in six panels, one for each colour](figure.svg)

| colour | segments (0 to 8 are the corners in order, 9 is the centre) |
|---|---|
| A | 14 24 34 35 36 39 49 |
| B | 12 13 23 26 27 29 |
| C | 07 08 18 28 38 48 78 89 |
| D | 05 15 25 45 46 56 57 58 59 |
| E | 01 02 03 04 09 16 17 19 |
| F | 06 37 47 67 68 69 79 |

To check it, see that each of the 45 segments is there once, and that in each panel any two segments meet. Two segments between corners cross exactly if their ends alternate around the nonagon. The centre brings only 16 more crossings to look at. They are listed in [PROOF.md, Section 2](PROOF.md#2-ten-points-hand). The rule spends a whole colour on the centre. Here its nine segments are spread over all six colours.

**This is a modest result.** What it does and does not say:

1. **The gap is one colour.** We do not know whether it can be larger.
2. **The published conjecture is not touched and stays open.** It says that no set of n points needs *fewer* colours than n points in convex position (Fabila-Monroy, Hidalgo-Toscano, Leaños and Lomelí-Haro, 2020). Our colourings use exactly that number of colours, never fewer. For example, ten points in convex position also need 6.
3. **The rule is conjectured only in the thesis,** as a remark in the abstract and in the preface, without a number. It is not in a journal paper.
4. **The rule is a correct way to colour.** It is just not always the best one. For the *double chain* the thesis proves that it is the best.
5. That sets without convex position can do as well as convex position **was essentially known for most n.** Our examples add this only for n = 10, 15, 21, 28, … ([PROOF.md, Section 6](PROOF.md#6-the-other-conjecture)).

> **Checking status (23 December 2026):** hand proofs for ten points and for every n ≥ 10, computation for n ≤ 9. The notes behind this page were checked by one separate AI referee with its own programs. The verdict was "sound with fixes", and the fixes are made here. The sharp statement, right up to 9 and wrong from 10 on, comes from that referee. It was proved again for this page, with a shorter argument. **A second separate AI referee read the text of this page,** with the parts that the first one had not seen: the regular nonagon, the small coordinates, that shorter argument and one of the two programs for n ≤ 9. This referee used new programs for the example, for the construction with n = 10 to 32 and for all order types with 4 to 9 points. The verdict was "ready with fixes". The fixes are made here, and nobody has refereed them again. **Nothing is checked in Lean. There has been no peer review, and no human expert has checked it.**

> **Prior work (23 December 2026):** an AI audit read the thesis, the papers of its group and the papers on convex position, and searched arXiv, zbMATH, Crossref, OpenCitations, DataCite and the web. On the same day files on GitHub were searched for the topic and for the names, with no hit. **We found no earlier counterexample.** Not every index was open, and one accepted paper of the group is not public yet.

## The source

Mario Lomelí Haro, *Two problems about convex polygons in discrete geometry*, doctoral thesis, Universidad Autónoma de San Luis Potosí, 2021 ([record](https://repositorioinstitucional.uaslp.mx/xmlui/handle/i/8019)). In the Spanish abstract, PDF p. 7:

> De nuestro resultado, conjeturamos que, para obtener una coloración óptima en cualquier colección de puntos, se procede de manera semejante: colorear, de manera óptima, las aristas con extremos en el polígono convexo más grande, y posteriormente, seleccionando cada vértice para colorear de un solo color todas las aristas incidentes a él.

In the English preface, PDF p. 9:

> We conjecture that the optimal way of coloring the edges of the complete graph with vertices in any given point set is similar: first obtain the biggest subset of points in convex position (without caring if it is empty or has another elements in its interior) to color all its incident edges in an optimal way, and second, color the remaining edges by coloring with one different color all the edges incident with each of the remaining vertices.

"Our result" is Theorem 27 of the thesis (printed p. 31) on the double chain. We read "all its incident edges" as the edges with both ends in the subset. The Spanish text says this, and so does the sentence before it in the preface. The chapter "Future work" (printed p. 50) does not repeat this conjecture. It states the other one, that convex position gives the minimum. For one set of 16 points it uses the rule only as an upper bound: the number is between 12 and 14, and the exact value is left open.

**What stands.** Everything that the thesis proves, and the conjecture in the papers of its group.

## The result

Let s(m) be the largest s with s(s + 1)/2 ≤ m. By a theorem of Ruy Fabila-Monroy, Jakob Jonsson, Pavel Valtr and David R. Wood, m points in convex position need exactly m − s(m) colours. So for n points with a largest convex subset of size m, the rule gives

```math
(n-m)+(m-s(m))=n-s(m).
```

1. **n ≤ 9.** The least number of colours is n − s(m) for every set [computation]. Two programs went through all order types with 4 to 9 points, 158,830 of them with nine points. (A few of these are abstract: no set of points has them. The rule holds for them too.) An *order type* says for each three points whether they turn left or right. This decides which segments meet.
2. **n ≥ 10.** For every n there is a set that can be coloured with n − s(n) colours, while the rule gives at least one more [hand proof].
3. **n = 10.** The number for our example is exactly 6 [hand, with the theorem on convex position; also by both programs].

| points n | 10 | 11 | 12 | 13 | 14 | 15 | 16 | 20 | 21 | 28 |
|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| largest convex subset of our set | 9 | 9 | 9 | 9 | 9 | 12 | 12 | 12 | 18 | 25 |
| the rule gives | 7 | 8 | 9 | 10 | 11 | 11 | 12 | 16 | 16 | 22 |
| our colouring | 6 | 7 | 8 | 9 | 10 | 10 | 11 | 15 | 15 | 21 |

**How the proof works.** Start with ten points in a suitable position, not the regular one. Put five more points on a flat arc very far away in a certain direction. The six old colours can take over all new segments at six of the ten points, and four new colours are enough for the rest. This gives 15 points with 10 colours. The next step adds six points and five colours, and so on. For the sizes in between, put a few points very near the inner point and give each a colour of its own. If they lie on a tiny flat arc in the right direction, the largest convex subset stays too small to help the rule.

## What is ours and what is not

**Not ours:**

- **The question** and the idea of colouring a convex subset first and then point by point, as an upper bound: Gabriela Araujo, Adrian Dumitrescu, Ferran Hurtado, Marc Noy and Jorge Urrutia, *On the chromatic number of some geometric type Kneser graphs*, Computational Geometry 32 (2005), 59–69 (proof of Theorem 1).
- **The conjecture on the rule:** the thesis, as quoted above. An earlier version of the double chain paper ([arXiv:1711.05425v2](https://arxiv.org/pdf/1711.05425v2), Section 4) describes the same colouring as a method, and does not claim that it is the best.
- **The exact number for convex position:** Fabila-Monroy, Jonsson, Valtr and Wood, *The exact chromatic number of the convex segment disjointness graph*, [arXiv:1804.01057v2](https://arxiv.org/pdf/1804.01057v2) (7 December 2026). Please use this version. Its first page says about the version of 2012: "That version claimed to prove the lower bound in Theorem 1, but the proof was incorrect."
- **The colouring of the new points in our construction.** It is the colouring for convex position in Section 3 of that paper, due to Jonsson, attached to another starting set.
- **The double chain and the conjecture on the minimum:** Ruy Fabila-Monroy, Carlos Hidalgo-Toscano, Jesús Leaños and Mario Lomelí-Haro, [*The Chromatic Number of the Disjointness Graph of the Double Chain*](https://arxiv.org/abs/1711.05425), Discrete Mathematics and Theoretical Computer Science 22:1 (2020), #11.
- **The minimum over all sets of n points as an open problem** is also in Vida Dujmović and David R. Wood, [*Thickness and antithickness of graphs*](https://arxiv.org/abs/1708.04773), Journal of Computational Geometry 9 (2018), under the name *geometric antithickness*.
- **The largest number of colours that n points can need** is a different question. J. J. García-Davila, J. Leaños, M. Lomelí-Haro and L. M. Ríos-Castro show that it is n − 2 exactly for 3 ≤ n ≤ 16 ([arXiv:2303.17792](https://arxiv.org/abs/2303.17792)).

**Ours, as far as the audit found:** the ten-point example, a set for every n ≥ 10, and the computation for n ≤ 9.

## What stays open

- Can the rule be wrong by two colours or more?
- Does convex position always need the fewest colours? This is the main conjecture in the area.
- Is there a simple rule that is right for all sets?

## Check it yourself

```sh
sh check.sh        # a few seconds, needs Python 3.9 and g++
sh check.sh all    # also all order types with nine points, by two programs, about two minutes
```

Set `PYTHON` and `CXX` to choose an interpreter and a compiler.

| Program | What it does |
|---|---|
| [example.py](example.py) | The ten-point example: first without coordinates, as in the proof, then for the regular nonagon with its centre ([points-nonagon.txt](points-nonagon.txt), rounded), for a set with small coordinates ([points-grid.txt](points-grid.txt)) and for the set of the original notes ([example.out](example.out)) |
| [construction.py](construction.py) | The sets for every n from 10 to 44, with exact integers: no three points on a line, valid colours, size of the largest convex subset ([construction.out](construction.out)) |
| [ordertypes.cpp](ordertypes.cpp) | All order types with 4 to 9 points, 15 seconds ([ordertypes.out](ordertypes.out)), and the exact number 6 for the two ten-point sets ([tenpoints.out](tenpoints.out)) |
| [audit/chi.cpp](audit/chi.cpp) (written by the first referee, like all programs in `audit/`) | The same by another method, about 70 seconds for nine points ([audit/chi.out](audit/chi.out), [audit/tenpoints.out](audit/tenpoints.out)) |
| [audit/seg_check.py](audit/seg_check.py), [audit/alln.py](audit/alln.py) | The first referee's own versions of the construction, with the points of the notes and other coordinates ([audit/seg_check.out](audit/seg_check.out), [audit/alln.out](audit/alln.out)) |
| [figure.py](figure.py) | Draws the picture from the colour table |

**Fixes applied after the first report.** The condition that the chosen direction is not parallel to a line through two points, the general position of the new points, and one explicit formula for "far" and "flat" are now in PROOF.md, Section 3. The condition on the rays is listed with numbers and tested by a program. The remark about sets that do as well as convex position is limited to n = 10, 15, 21, … The random search for small n is replaced by the complete computation.

**Fixes applied after the second report.** Theorem 1 in PROOF.md now says on which side of the three diagonals the inner point lies. Without this condition the colour table fails for some nonagons that are not regular. The other fixes are small: the 16 points in the thesis, the abstract order types, three points of the grid set in Lemma 1, and the word "inside" in Section 6.

## Not checked

- **The proof of the theorem on convex position.** Our examples use it for the count of the rule. The programs confirm it for n ≤ 9.
- The proofs in the thesis. We compared the quotations with the PDF of the thesis.
- That the list of order types is complete rests on a known description of order types, which both programs use. The numbers 2, 3, 16, 135, 3,315 and 158,830 agree with the known ones.
- Whether our colourings for n ≥ 11 have the least possible number of colours.
- How many sets of ten points break the rule. We did not count them.

## Use of AI

The notes, the programs, the refereeing, the prior-work audit and the text of this page were made by Claude models (Anthropic). The work was directed by Finnegan Norris. Please cite the thesis for the rule, and Fabila-Monroy, Jonsson, Valtr and Wood for the number of colours in convex position and for the colouring behind our construction.
