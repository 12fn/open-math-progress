# Which Archimedean solids are central configurations?

## In short

Put 60 equal stars at the corners of a football (a soccer ball: the truncated icosahedron) and let them go from rest. Gravity pulls the swarm together. **Does it stay a football while it shrinks?**

**No.** It would keep its shape only if every star were pulled straight to the centre, in proportion to its distance. Such an arrangement is called a **central configuration**. In the football, each star is pulled 2.4° past the centre. The pattern of the football can be repaired: if the edges between two hexagons are 6 percent shorter than the other edges, the pull is exactly right.

![Left: a truncated tetrahedron with the pull on one corner, 8.1 degrees off the centre. Middle: a football, 2.4 degrees off. Right: a bar chart of this angle for all 13 Archimedean solids, from 11.5 degrees for the truncated icosidodecahedron down to zero for the cuboctahedron and the icosidodecahedron](figure/solids.svg)

*Black dot: one star. Arrow: the direction in which it is pulled. Dashed line: the direction to the centre. The angles are true, not exaggerated.*

There are 13 Archimedean solids (regular faces of more than one kind, all corners alike, all edges equal). In 2015 James Montaldi showed that two of them, the **cuboctahedron** and the **icosidodecahedron**, are central configurations, and wrote that the others "in all likelihood" are not. We prove this, and we find the answer for every force that comes from a power of the distance.

**What we prove.** The masses are equal and the edges are equal. The pair potential is r^σ, so gravity is σ = −1.

| Solids | Central exactly for |
|---|---|
| cuboctahedron, icosidodecahedron | every force |
| truncated tetrahedron | σ = 2, 4 |
| truncated cube, truncated octahedron, rhombicuboctahedron, truncated cuboctahedron, snub cube | σ = 2, 4, 6 |
| truncated dodecahedron, truncated icosahedron, rhombicosidodecahedron, truncated icosidodecahedron, snub dodecahedron | σ = 2, 4, 6, 8, 10 |
| prisms and antiprisms with equal edges, for σ ≤ 4 | σ = 2; for the other σ ≤ 4 only the cube and the octahedron |

The logarithm (the case σ = 0) behaves like gravity here. That the listed even numbers work was known. It was also known, from a classification by J. Leech of 1957, that the two solids above are the only ones among the 13 that balance under *every* force; for the other 11 this says that some force fails, but not which one. That gravity fails, and that nothing works except the listed numbers, is the new part, as far as we found.

**Status.** The notes behind the paper, and later the text of the paper, were each refereed once by a separate AI session with its own programs. The corrections after the second report have not been refereed again. Nothing is checked in Lean. Nothing is peer reviewed, and no human expert has read it.

## Check it on a pocket calculator

Take the truncated tetrahedron with the corners (3, 1, 1), (1, 3, 1), (1, 1, 3) and all others that arise by changing two signs. That makes 12 corners. Look at the corner p = (3, 1, 1) and the direction e = (2, −3, −3). It is perpendicular to p, because 6 − 3 − 3 = 0. So a pull that goes straight to the centre has no part along e.

For each other corner q compute the number (p − q)·e and add up the numbers for equal distances:

| Squared distance D | Corners q | (p − q)·e | Sum |
|---:|---|---|---:|
| 8 | (1, 3, 1), (1, 1, 3), (3, −1, −1) | 10, 10, −12 | 8 |
| 24 | (1, −3, −1), (1, −1, −3), (−1, 3, −1), (−1, −1, 3) | −14, −14, 8, 8 | −12 |
| 32 | (−1, −3, 1), (−1, 1, −3) | −4, −4 | −8 |
| 40 | (−3, 1, −1), (−3, −1, 1) | 6, 6 | 12 |

Under gravity each corner counts with the factor 1/D^(3/2). The sideways pull is

```math
\frac{8}{8^{3/2}}-\frac{12}{24^{3/2}}-\frac{8}{32^{3/2}}+\frac{12}{40^{3/2}}
=0.35355-0.10206-0.04419+0.04743=0.25473 .
```

This is not zero, so the solid is not a central configuration. For the potentials r² and r⁴ the factors are 1 and D, and the sums are 8 − 12 − 8 + 12 = 0 and 64 − 288 − 256 + 480 = 0. For r⁶ the factor is D², and the sum is 4608.

## Why it is true

**One corner is enough,** because all corners are alike. As above, the sideways pull is a sum $`T=\sum_D c_D\,g(D)`$ over the squared distances, where $`g`$ describes the force.

**The symmetry gives zeros.** The sums $`\sum_D c_D D^j`$ vanish for j = 0, …, m − 1, with m = 2, 3 or 5 for the symmetry of the tetrahedron, cube or icosahedron. These are the even powers in the table.

**One integral decides the rest.** Because of these zeros, Peano's kernel theorem gives

```math
T=\frac{(-1)^m}{(m-1)!}\int S(y)\,g^{(m)}(y)\,dy,\qquad S(y)=\sum_{D<y}c_D\,(y-D)^{m-1},
```

and the function S does not depend on the force. If S is positive, then T is not zero whenever the m-th derivative of g keeps its sign and is not zero everywhere. For powers this holds for all exponents other than the listed ones. It also holds for many other forces, for example the Yukawa force and softened gravity.

**S is positive** for all 11 solids. For four of them the paper shows it by hand. For the others a short program computes with exact numbers, and a second program confirms it.

For prisms and antiprisms the proof is by hand, for every number of sides.

## The corrected shapes

Montaldi's theorem also says that for each of the 11 solids there is at least one shape of the same type, with slightly different edges, that is a central configuration. Section 5 of the paper shows with two interval-arithmetic programs that for gravity there is **exactly one** for each type, up to size and mirror image, and gives a table with 8 digits.

**We do not claim that this list is new.** Cedó and Llibre studied this question in 1989. Their paper was not available to us, and a later paper says that it lists all symmetric solutions. What we offer is a rigorous count.

## Guide

| Path | Contents |
|---|---|
| [paper/paper.pdf](paper/paper.pdf) | The draft paper, 10 pages. **Start here** |
| [check/exact.py](check/exact.py) | S > 0 for the 11 solids, with exact numbers. Standard library only |
| [check/second.py](check/second.py) | The same with separately written code, other number fields and other directions. It also finds the faces exactly |
| [check/hand.py](check/hand.py) | The hand computations of Section 3 and the example above |
| [check/prisms.py](check/prisms.py) | Tests for prisms and antiprisms in floating point. Not a part of the proof |
| [check/shapes/](check/shapes/) | The two interval programs for the corrected shapes, and the digits |
| [check/logs/](check/logs/) | Stored outputs |
| [figure/figure.py](figure/figure.py) | Draws the picture and computes its angles |

## Check it yourself

```sh
sh check/run.sh        # a few seconds, should end with ALL CHECKS PASS
sh check/shapes.sh     # about 15 seconds, should end with ALL SHAPES CHECKED
cd paper && tectonic -X compile paper.tex
```

The first script needs Python 3.10 or later with NumPy, the second one g++ and Python with mpmath. The variable `PYTHON` selects the Python program. The program `check/shapes/plane.cpp` can also be run for other forces. Its first lines say how to build it. Then `./plane 0 22`, `./plane 2 19` and `./plane 3 19` treat the logarithm and the potentials 1/r² and 1/r³.

**What the programs prove.** `exact.py` is a part of the proof for seven of the solids. `polar.cpp` or `plane.cpp` is the main part of the proof for the corrected shapes. All other programs are tests or repeat computations.

## Credit and prior work

- **The question, the existence of the corrected shapes, and the two solids that work:** J. Montaldi, "Existence of symmetric central configurations", Celestial Mechanics and Dynamical Astronomy 122 (2015), 405–418, [arXiv:1408.5854](https://arxiv.org/abs/1408.5854), Example 8.
- **The even powers:** P. Nurowski, [arXiv:2610.04136](https://arxiv.org/abs/2610.04136), Theorem 1.3, shows that spherical designs are central for even powers. Together with the classical design strengths 2, 3 and 5 this gives one half of the table.
- **One orbit of a finite group:** F. Cedó and J. Llibre, "Symmetric central configurations of the spatial n-body problem", Journal of Geometry and Physics 6 (1989), 367–394, [doi:10.1016/0393-0440(89)90010-7](https://doi.org/10.1016/0393-0440(89)90010-7). **Not available to us.** R. A. Battye, G. W. Gibbons and P. M. Sutcliffe ([arXiv:hep-th/0201101](https://arxiv.org/abs/hep-th/0201101), page 36) write that it lists "all symmetric (but not necessarily stable) solutions". It may contain the list of corrected shapes. Then our answer for gravity (not for the other forces) could be read off from that list by comparing edge lengths.

**What the searches found.** On 23 December 2026 we searched Crossref, DataCite, zbMATH and the web and found nobody who settles Montaldi's question. GitHub was searched by name and topic, in code and in issues, on the same day: nothing on this question. Work that is not indexed, or that uses other terms, can be missed. If you know of earlier work, please open an issue.

## What is still open

- Prisms and antiprisms for σ > 4. In floating point the pentagonal prism is central near σ = 15.08 and the square antiprism near σ = 14.96.
- The number of corrected shapes for other forces. For the logarithm, 1/r² and 1/r³ one of the two programs gives the same count.
- A comparison with the paper of Cedó and Llibre.

## Use of AI

The proofs, the programs, the refereeing, the search for earlier work and the writing were done by Claude models (Anthropic).

## Cite

See [CITATION.cff](CITATION.cff). Please also cite Montaldi for the question and for the existence of the corrected shapes.

## Licence

Code, figure and logs: Apache 2.0 ([LICENSE](LICENSE)). Paper: CC BY 4.0 ([LICENSE-paper](LICENSE-paper)).
