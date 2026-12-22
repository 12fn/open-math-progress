# Prior work and credit

## The question

* [Davide L. Ferrario, *Central configurations, symmetries and fixed points*](https://arxiv.org/pdf/math/0204198#page=9) (2002 preprint, Remark 3, p. 9) asks whether the absence of pure rotational symmetry in the numerical tables holds in general.
* [James Montaldi, *Existence of symmetric central configurations*](https://arxiv.org/pdf/1408.5854#page=8) (2015, §3.1, p. 8) asks whether equal masses can have cyclic symmetry without dihedral symmetry. Theorem 1 there gives invariance under a chosen subgroup. Extra symmetries can remain. The observation credited there to Alain Albouy changes the masses.
* This project's [fourteen equal masses](../equal-mass-central-configuration-half-turn/README.md) already settle existence. Seven antipodal pairs with no body at the center have exactly $`C_2`$. That page includes a Lean proof and motivated the interval checks here.

Examples lacking **all** symmetries do not answer the question. Neither do examples in three dimensions. The planar requirement concerns the full group of the unlabeled points and includes a nonidentity rotation.

## The two-ring exclusion

[Yu and Zhang, *Twisted Angles for Central Configurations Formed By Two Twisted Regular Polygons*](https://arxiv.org/pdf/1110.3375#page=4) (arXiv:1110.3375, Theorem 1.8, p. 4) prove that two Newtonian regular $`k`$-gons must be aligned or offset by $`\pi/k`$ modulo a polygon step. This includes $`k=2`$. At equal radii only the offset case avoids collision. Both arrangements have a mirror. A central mass of any size adds only radial force, so [Lemma 2.11, p. 9](https://arxiv.org/pdf/1110.3375#page=9) gives the same exclusion immediately. See also [Barrabés and Cors](https://arxiv.org/abs/1612.07135).

[Section 8](proof.md#8-multiplicity-and-a-lower-bound-on-rings) gives a short interpolation argument for the two-ring restriction covering all positive inverse powers and the logarithm. Two-polygon results also exist for vortices, including [Celli, Lacomba and Pérez-Chavela](https://arxiv.org/pdf/0811.1785#page=9). The large-order argument for three and four rings must allow angular forces from several rings to cancel.

## What the search found

The review of 22 December 2026 found no independent example with the required full group, no general result for every order and all sufficiently large ring counts, and no comparable certificates for orders 3–40. It found no growth estimate for the number of shapes with this exact symmetry, no general large-order exclusion of three and four rings, and no corresponding eventual existence result for each positive inverse power or for equal planar vortices. Counting all configurations or counting labeled bodies gives no such lower bound for this subset. For vortices the result here gives eventual existence only for $`k\ge3`$.

The review included [Moczurad and Zgliczyński](https://arxiv.org/abs/1812.07279), the [central configuration data of Doicu, Zhao and Doicu](https://arxiv.org/abs/2010.15358) and [Foundation-0's certificates](https://github.com/Foundation-0/relative-equilibria/pull/16). A numerical symmetry test of 468 table entries and 129 certificate centers found a mirror in every entry with a nontrivial rotation. The collections overlap. This test concerns only those data and proves no exclusion.

The search covered arXiv, citation indexes, author pages, Zenodo, GitHub, public problem boards and claim trackers. OpenAlex limited citation queries, some searches required sign-in and some records had only titles or abstracts. Recent or unindexed results could be missing.
