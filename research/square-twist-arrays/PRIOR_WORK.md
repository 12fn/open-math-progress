# Square twists in earlier work

## The question

Thomas C. Hull, [*Coloring connections with counting mountain-valley assignments*](https://arxiv.org/abs/1601.02727), *Origami⁶* (2015), 3–10, posted in 2016. In [§3.1, p. 4](https://arxiv.org/pdf/1601.02727#page=4), Figure 2 shows mirror neighbors. Theorem 3.5 counts locally valid assignments. The **unnumbered conjecture after it** asks about global folding. See also [*Origametry* (2020), chapter 7](https://www.cambridge.org/core/books/abs/origametry/counting-flat-folds/6D14DA45F6CEC02E3A37CBB47ADB70DF), pp. 137–139, Example 7.2, Figure 7.2(a), Theorem 7.3 and the paragraph after Diversion 7.1.

Hull gives angles and alignment but no spacing. Pitch 4 and margin 2 are read from the picture in diamond radii. The proof confirms the conjecture there. Varying the spacing asks a further question.

## Individual folds and families of signs

* T. Kawasaki and M. Yoshida, [*Crystallographic flat origamis*](https://doi.org/10.2206/kyushumfs.42.153), *Memoirs of the Faculty of Science, Kyushu University, Series A, Mathematics* 42 (1988), 153–157, p. 156, show a 4 × 4 mirror grid with a finished fold and a staggered example. [Hull’s handout](https://www.routledge.com/downloads/K16368/ProjectOrigami-Handouts.pdf#page=75) specifies signs for four counterrotating diamonds.
* H. C. Greenberg, M. L. Gong, S. P. Magleby and L. L. Howell, [*Mechanical Sciences* 2 (2011), 217–225](https://ms.copernicus.org/articles/2/217/2011/ms-2-217-2011.pdf#page=7), pp. 222–223, Figures 6–8, give all **16** flat-foldable single-twist assignments, six up to their equivalences.
* **The closest array result** is J. Ma, S. Zang, Y. Chen and Z. You, [*Engineering* 17 (2022), 82–92](https://doi.org/10.1016/j.eng.2022.02.015), §§2–3, Figures 1–6. They alternate hands, match long and short creases in position and sign, and use types 1, reversed 1, 2 and 3, excluding type 4. They describe refolding the same sheet for compatible designs of arbitrary square size. They count $`2^{m(m+2)}`$ designs, giving 256 for 2 × 2 before rotation reduction. Hull’s local count gives 4,096. They treat uniform and graded geometry and test nine 4 × 4 designs. Their claim covers selected signs. It leaves the layer orders for unrestricted signs and the pitch threshold open. Their mix of unit types still requires opposite hands at every join. See also [Zang’s dissertation, chapter 4, Figure 4-2](https://motionstructures.tju.edu.cn/files/paper/Design-and-Analysis-of-Programmable-Non-rigid-Square-twist-Origami-Metamaterials-1.pdf#page=126).

## Angles, joins and layers

[Sophia Witham (2022)](https://static1.squarespace.com/static/5754f47fcf80a16bffa02c45/t/66836b37ea2b5810b829ca6c/1719888727421/The%2BMathematics%2Bof%2BFlat-Foldable%2BOrigami%2BTwist%2BTessellations.pdf#page=16), pp. 7–10 and 16–23, gives a cyclic obstruction for long pleats with all central edges marked alike. The limiting angle for a regular $`n`$-gon is $`90^\circ-180^\circ/n`$. This gives **45° for squares, 30° for triangles and 60° for hexagons**. The 30° bound here concerns a joined triangle–hexagon pattern. Witham credits Robert J. Lang’s *Twists, Tilings, and Tessellations*, chapter 3, explains reflection and offset matching, and warns that joining foldable tiles can force crossings. The search found no specific two-twist obstruction there.

Lang and Bateman construct same-direction twists from spiderwebs. [Lang and Alperin](https://jointmathematicsmeetings.org/amsmtgs/2181_abstracts/1116-51-439.pdf) describe counterrotating families for cyclic Brocard polygons. [Tama-Neko](https://sites.google.com/view/tama-neko-origami/tessellations/tessellations-2025/overunder-exploration) gives examples with staggered centers and prescribed signs. These constructions leave open the all-sign guarantee for arbitrary compatible mixtures.

[Akitaya and coauthors](https://arxiv.org/pdf/1910.05667#page=7) study flips preserving local validity. [Hull, Michelen and Yap](https://arxiv.org/pdf/2502.04279#page=12) give local flip graphs for both twist layouts. Their rarity theorem concerns the ordinary square grid. [Chiu and coauthors](https://arxiv.org/pdf/1910.01278#page=16) count local assignments for joined triangle twists. [Raptis and Hull](https://arxiv.org/abs/2606.12228) study rigid motion for a fixed Mars assignment. For the general layer-order criterion used here see [Akitaya, Demaine and Ku, §3, Theorem 1](https://erikdemaine.org/papers/FlatFolder_OSME2024/paper.pdf#page=6).

## What the search found

As of 22 December 2026 the search found partial coverage in all four directions. It found no earlier proof of the unrestricted global count for every rectangular size, the sharp mirror threshold including equality and unequal gaps, uniform sufficiency in the stated periodic families, or the sufficient spacing for both kinds of joins together.

Coverage was incomplete. Eight of 14 OpenAlex citing records could be matched. The full Lang chapter was unavailable. The dissertation and meeting abstract were checked through indexed excerpts. Repository and problem-index searches can miss recent work.
