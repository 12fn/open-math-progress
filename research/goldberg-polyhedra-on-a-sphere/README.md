# Goldberg polyhedra with all corners on a sphere

**In short.** A football is made of pentagons and hexagons. The *Goldberg polyhedra* continue this pattern: 12 pentagons and any allowed number of hexagons, with the rotations of the icosahedron. Domes and models of viruses use them. Can such a body be convex (without dents) and have **flat** faces, **all corners on one sphere**, and its **full symmetry**, all at the same time? In 2022 Y. Liu, T.-U. Lee, A. Rezaee Javan and Y. M. Xie found examples of four types numerically and quoted the general question as open.

**The answer is yes, for all of them. But this is not a new theorem: it is a corollary of known theorems** by I. Rivin (1990s), M. B. Dillencourt and W. D. Smith (1995) and T. Došlić (2003). We have not read these three works in the original. We quote them from other texts. What we found nowhere is the remark that they answer this question.

The same is true with squares in place of the pentagons (symmetry of the octahedron). With triangles (symmetry of the tetrahedron) there is **exactly one exception**: the chamfered tetrahedron, type (2,0). No convex body of this type has all its corners on a sphere.

![A round body with flat faces: grey pentagons far apart from each other, and white hexagons between them. A thin circle round the body shows the outline of the sphere](figure.svg)

*The type (2,1) with 12 pentagons and 60 hexagons, seen from far away. All 140 corners lie on a sphere, all faces are flat. It has only two different edge lengths. The coordinates are in [gp21.csv](gp21.csv).*

> **Checking status (23 December 2026):** short proofs on top of quoted theorems, with computer tests. The notes behind this page were refereed once, by a separate AI session with its own programs. That referee found the main proof right, asked for the credit given above, and added the exception (2,0). When this page was written, the proofs were done again from the start, and new parts were added: the proof for all tetrahedral types, the statement on how many solutions there are, and the calculation of type (2,1) by hand. A second separate AI session then read this page and all proofs line by line, and tested the list of corners with its own program. It found the theorems right. It asked for the word "convex" in Theorem 3, for more credit, and for small corrections, which were made. It also added the part of Theorem 2 about mirrors. This last part was read once more by another session, which found it right. Nothing is checked in Lean. There has been no peer review, and no human expert has checked it.

> **Prior work (23 December 2026):** we did not find this answer written down for Goldberg polyhedra, but our search was limited. See [audit/PRIOR_WORK.md](audit/PRIOR_WORK.md).

## The question

Y. Liu, T.-U. Lee, A. Rezaee Javan, Y. M. Xie, *Extending Goldberg's method to parametrize and control the geometry of Goldberg polyhedra*, Royal Society Open Science 9 (2022) 220675, [doi 10.1098/rsos.220675](https://doi.org/10.1098/rsos.220675). Section 5 quotes G. Hart, *Goldberg polyhedra*, in: Shaping Space (ed. M. Senechal), Springer 2013, 125–138:

> The dodecahedron and truncated icosahedron are inscribable, but whether or how the more complex GPs are inscribable while preserving symmetry is an open problem.

The authors give "strong numerical evidence" for the types (3,0), (2,2) and (2,1), and in Section 5.3 numerical solutions for (8,0). They also write in Section 5.2:

> For other pairs of (*m*,*n*), based on the numerical results, we conjecture that the solution of spherical Goldberg polyhedra may be non-unique; certain degrees of freedom may remain, which allow the geometry to be further adjusted.

Section 5 of the paper is about icosahedral symmetry. The introduction also names the tetrahedral and octahedral types.

**The type (m, n).** Go from a small face (pentagon, square or triangle) m steps straight on from hexagon to hexagon, turn left by 60°, and go n steps. Then you are at the next small face. Put T = m² + mn + n². The icosahedral type has 20T corners, 30T edges, 12 pentagons and 10(T − 1) hexagons. (The paper prints 9T hexagons. By Euler's formula it is 10(T − 1).)

## An example by hand

Type (2,0) with squares. Take the 8 points (±3, ±3, ±3) and the 24 points that we get from (±1, ±1, ±5) by changing the order. All of them have the distance √27 from the centre, because 9 + 9 + 9 = 1 + 1 + 25 = 27.

- The plane z = 5 contains the four points (±1, ±1, 5), a square. There are 6 such squares.
- The plane x + z = 6 contains (3, 3, 3), (3, −3, 3), (5, 1, 1), (5, −1, 1), (1, 1, 5), (1, −1, 5), a hexagon. There are 12 such hexagons.
- For every one of the 32 points x + z ≤ 6 and z ≤ 5. So the planes really bound the body.

The edges have the lengths 2 and 2√3. So this chamfered cube has flat faces, corners on a sphere, and all 48 symmetries of the cube.

## What is proved

The proofs are in [PROOF.md](PROOF.md). In all theorems the polyhedra are convex.

**Theorem 1.** *Every Goldberg polyhedron of icosahedral or octahedral type (m, n) can be realised with flat faces, all corners on a sphere, and all symmetries of its graph.*

The idea: by Rivin's theorem one only has to write a number w between 0 and 1/2 at each edge, such that the sum at each corner is 1, and the sum over every other set of edges that cuts the graph into two parts is more than 1. Write 1/3 at each edge. Three edges meet at each corner, so the first sum is 1. Every other cut has at least 4 edges, so its sum is at least 4/3. These numbers do not prefer any direction, and Rivin's body is unique, so it has all symmetries.

**Theorem 2.** *With the rotations of the icosahedron (or octahedron) there are infinitely many solutions of different shape for every type, except for T = 1 and T = 4. In these two cases there is only one.* The same is true if all symmetries of the graph are asked for, with the mirrors that exist for n = 0 and for m = n. The paper keeps these mirrors. So the conjecture of the authors quoted above is right for all icosahedral types with T ≠ 1, 4.

**Theorem 3.** *No convex polyhedron of the tetrahedral type (2,0) has all its corners on a sphere, not even without symmetry.* This does not use the quoted theorems. The word "convex" is needed: if faces may cross themselves, flat faces and corners on a sphere are possible.

*The proof in short.* The body has 16 corners: 12 on the four triangles, and 4 others. There are 12 edges between the triangles and the 4 others. Let w(e) be the angle at which the circles of the two faces at the edge e cross, divided by 360°. At each corner the sum of w is 1. So the 12 edges, counted at the 4 other corners, have the sum 4. But the three edges that leave a triangle always have a sum of more than 1. So, counted at the four triangles, the 12 edges have a sum of more than 4. This is a contradiction.

**Theorem 4.** *All other tetrahedral types can be realised, with all symmetries of the graph.* Here 1/3 at each edge is not allowed, but a small explicit change of it is.

**Theorem 5.** *The icosahedral and the octahedral type (2,1) have a solution with only two edge lengths: one for the edges of the small faces and one for all others.* It is given by one equation for one angle, and the proof does not need the quoted theorems.

## For designers

[gp21.csv](gp21.csv) has the 140 corners of the picture on a sphere of radius 1: number, x, y, z, the numbers of the three neighbours, and whether the corner is on a pentagon. The middle of one pentagon points up (z-axis).

| type (2,1), icosahedral, radius 1 | number | length |
|---|---|---|
| edges of the pentagons | 60 | 0.229250781 |
| all other edges | 150 | 0.275314949 |

All 60 hexagons are congruent, with five long sides and one short side. All angles between two long sides are equal.

[goldberg.py](goldberg.py) makes such a list for other types:

```sh
python3 goldberg.py I 3 0 > gp30.csv     # I, O or T for icosahedral, octahedral or tetrahedral, then m and n
```

It needs only Python and is meant for T up to about 25. These are floating point numbers with an error far below 10⁻⁹. By Theorem 2 there are other solutions for the icosahedral and octahedral types with T ≠ 1, 4. We did not look for the best ones in any sense. The paper of Liu, Lee, Rezaee Javan and Xie does this, for example for few edge lengths.

## What was known, and by whom

- **I. Rivin** characterised the convex polyhedra with all corners on a sphere by angles (announced by C. D. Hodgson, I. Rivin and W. D. Smith, Bull. Amer. Math. Soc. 27 (1992), 246–251; I. Rivin, Ann. of Math. 143 (1996), 51–70).
- **M. B. Dillencourt and W. D. Smith** gave a test for polyhedra with three edges at each corner (Int. J. Comput. Geom. Appl. 5 (1995), 21–36, [doi 10.1142/S0218195995000039](https://doi.org/10.1142/S0218195995000039)). The existence in Theorem 1 follows from it in a few lines ([PROOF.md, Section 8](PROOF.md#8-a-second-way-to-the-existence-the-theorem-of-dillencourt-and-smith)).
- **C. K. Atkinson** studied the case that we use for Theorem 1 (Algebr. Geom. Topol. 9 (2009), 1225–1254): in hyperbolic space the polyhedra with w = 1/3 are those with all corners at infinity and all angles between neighbouring faces equal to 60°. Their existence is a consequence of a theorem of E. M. Andreev (1970). We know both only from reviews and extracts.
- **T. Došlić** showed that graphs with pentagons and hexagons have no small cuts apart from the obvious ones, and treated other polygons in place of the pentagons too (J. Math. Chem. 33 (2003), 103–112). We prove the little that we need.
- The circle patterns used in the program are a standard method.

## What is not proved

- Theorems 1, 2 and 4 depend on Rivin's theorem, which we quote and did not read in the original.
- Theorem 2 says that there are infinitely many solutions, but not exactly how many free parameters they have. For the tetrahedral types we did not study the number of solutions.
- The coordinates are numerical. Only the chamfered cube above is exact.
- Goldberg-like cages made from a grid of squares on a cube, which the paper mentions too, are not treated.

## Check it yourself

```sh
sh check.sh        # a few seconds, needs Python 3.9
```

Set `PYTHON` to choose an interpreter. [check.py](check.py) tests the example by hand exactly, the closed paths of length 3 and the numbers of Theorem 4 for all types with T ≤ 49, the numbers of classes in Theorem 2 for T ≤ 21, and the equation of Theorem 5. From the coordinates alone it tests flat faces, sphere, convexity and symmetries of six polyhedra ([check.out](check.out)). [figure.py](figure.py) draws the picture from the list of corners.

## Use of AI

The notes, the programs, the picture, the refereeing, the search for prior work and the text of this page were made by Claude models (Anthropic). The work was directed by Finnegan Norris. Please cite Hart, and Liu, Lee, Rezaee Javan and Xie, for the question, and Rivin, and Dillencourt and Smith, for the theorems behind the answer.
