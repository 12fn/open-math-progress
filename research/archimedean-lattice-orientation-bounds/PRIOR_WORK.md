# Prior work

Checked 22 December 2026. "A" is arXiv:1810.11322 and "B" is arXiv:1810.07357. Everything here overlaps earlier work in part; the [README](README.md) lists what is new. Priority is not certain.

## The strict bounds

* Chang and Shrock ([A](https://arxiv.org/abs/1810.11322), [J. Stat. Phys.](https://doi.org/10.1007/s10955-019-02235-1); [B](https://arxiv.org/abs/1810.07357), [Physica A](https://doi.org/10.1016/j.physa.2019.123059)) state the thresholds as conjectures. We read the arXiv versions, not the journal versions. The underlying colouring bounds, at positive integer numbers of colours, are in [Shrock and Tsai](https://arxiv.org/abs/cond-mat/9707306) and [Chang and Shrock](https://arxiv.org/abs/1502.07254).
* Our [tilings page](../acyclic-orientations-square-lattice/tilings.md) (20 December 2026) proves the strict product bound for periodic tilings. It covers all unrefined thresholds. Its local rule gives the leading factors of the three refined dual bounds; the two small correction factors need the further packing step in our proof.
* We found no earlier proof of A (5.29), nor the four refined formulas stated for these graphs.
* The invariant behind the counting, forward edges around cycles, is classical; [Macauley and Mortveit, §4](https://arxiv.org/abs/0910.4376) credit Pretzel. See also [Gioan 2007](https://doi.org/10.1016/j.ejc.2005.11.006).

## The intervals

* [Merino and Welsh](https://doi.org/10.1007/BF01608795) give rigorous square-lattice bounds, quoted in B (3.8) as $`7/3\le\alpha_0\le3.21`$. Our [square-lattice page](../acyclic-orientations-square-lattice/README.md) gives the upper bound $`930550^{1/13}\approx2.878285`$, almost the endpoint here.
* Chang and Shrock's intervals are narrower than ours for the honeycomb, square, triangular, $`(4,8^2)`$ and $`(3^2,4,3,4)`$ lattices. They are inferred from strips, not proved. Ours are tighter at both ends for kagome and at the lower end for $`(3^3,4^2)`$.
* B (5.3) reports the triangular value 3.77091969752… from [Baxter 1986](https://doi.org/10.1088/0305-4470/19/14/019), who assumes on p. 2823 that one eigenvalue stays dominant. See also [Baxter 1987](https://doi.org/10.1088/0305-4470/20/15/037) and [Jacobsen, Salas and Sokal](https://arxiv.org/abs/cond-mat/0204587).
* [Hernandez](https://zenodo.org/records/25270945) (December 2026) certifies bounds for the three regular lattices, but for **all** acyclic orientations, a different quantity.
* We found no earlier certified two-sided table for all 22 graphs.

## The strip ratios

Chang and Shrock tabulate the same ratios through width 8 (B Table V). We add widths 9 and 10 and certify the comparisons. Our later [strip growth page](../strip-growth-log-concavity/README.md) proves the trend for every width.

## Search limits

We searched arXiv, DataCite, Zenodo, Semantic Scholar, OpenCitations, OEIS, MathOverflow, GitHub and the public boards that collect AI-generated mathematics. OpenAlex and some Zenodo queries were refused, and journal texts were not compared line by line.
