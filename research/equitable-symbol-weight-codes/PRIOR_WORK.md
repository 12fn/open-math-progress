# Prior work and credit

Search date: 22 December 2026. Not finding a result is not proof that it is new, and we claim only additions to the printed statements.

## Credits

**The source.** Chee, Kiah, Ling and Wang (CKLW), [J. Combin. Des. 23 (2015), 151–182](https://doi.org/10.1002/jcd.21398), [arXiv:1304.0278](https://arxiv.org/abs/1304.0278), after a [2012 conference version](https://doi.org/10.1109/ISIT.2012.6284286). To them we owe:

* the framework of tournament packings for these codes, and the statement that a packing gives an optimal code;
* both upper bounds. The proof of their Theorem 3.6 already gives 25 at alphabet size 12 and 27 at 13, and their Theorem 3.4 gives $`5q`$ in the second family. Only reaching the bounds was missing;
* the values at every size outside the 2 + 33 treated here, some of which they credit to earlier authors;
* the starter and frame methods that we adapt, including a finite-field starter for triples (Propositions 6.2 and 6.3).

**Work the source builds on.**

* The correspondence between arrays and codes goes back to Semakov and Zinoviev. Yin, Yan and Wang observed it for this kind of code ([2008](https://doi.org/10.1007/s10623-007-9154-6)).
* Generalized balanced tournament designs are due to Lamken and Vanstone. Lamken settled [block size three](https://doi.org/10.1007/BF01389354), gave general constructions, some of which repeat a whole column of blocks ([1990](https://www.mathpuzzle.com/MAA/54-Golf%20Tournaments/54-Extra/Lamken.pdf)), and wrote further on existence ([1994](https://doi.org/10.1016/0012-365X%2894%2990379-4)).
* Block size four was completed by [Chee, Kiah and Wang](https://doi.org/10.37236/2717), after Yin, Yan and Wang.
* The published list for block size five rests on [Dai, Wang and Yin](https://doi.org/10.1007/s10623-013-9846-z) (2013) and on CKLW.
* The finite-field method uses cyclotomy in the style of [Wilson](https://doi.org/10.1016/0022-314X%2872%2990009-1).
* [Kaski and Östergård](https://research.aalto.fi/en/publications/there-exists-no-1554-rbibd/) proved that no resolvable (15, 5, 4) design exists. This rules out one filling step in our approach.

**Related results that do not cover these cases.**

* [Jiang, Wang and Yin](https://doi.org/10.1007/s11425-014-4907-y) prove that frames exist for all large sizes, and [Lamken](https://doi.org/10.1007/s10623-015-0090-6) (2015) does the same for doubly resolvable designs. Neither gives a size from which the present arrays exist.
* [Shan](https://doi.org/10.1007/s11425-009-0023-9) and [Wang and Yan](https://doi.org/10.37236/2288) treat *near* designs with block size five. These have $`5m+1`$ points and are a different object, even where the sizes 32, 40 and 45 agree.
* [Kim and Rim](https://arxiv.org/abs/1208.1920) need the number of rows and the block size to be the same prime, so they give only size 5 here.
* [Bassalygo and Zinoviev](https://www.moi.math.bas.bg/oc2013/a5.pdf) (2013) give families that meet ours only at size 5.

## What seems to be new

| Part | Assessment |
|---|---|
| Alphabet sizes 12 and 13 | No earlier solution found. The authors name both as possible exceptions in every version of the paper. |
| 33 block-five sizes | No earlier solution found, but this evidence is weaker. The paper gives a list of known sizes and does not say that the others are open. |
| General construction for large prime powers | Uncertain, and we make no priority claim. |

On the last row: Theorem 3.5(ii), (iii) and (iv) of CKLW already state existence for block sizes 3, 4 and 5 from 3, 4 and 62 rows on. For example, block size five with 131, 181, 191 or 211 rows, or with a higher power of 31, was already covered. Sizes 31 and 61 were not. For general block size we found no earlier statement with distinct blocks and an explicit bound, but cyclotomic methods of this kind are standard.

Kiah's dissertation (2013) repeats the lists of the paper. Theorem 3.3.1(iv) and (vii) have the same ranges, and Lemma 4.6.6 keeps 12 and 13 as possible exceptions. The university library refused us its copy, so our first search could not use it. The referee then read the [copy on the author's page](https://personal.ntu.edu.sg/hmkiah/docs/papers/PhDThesis_HMKiah.pdf), and we confirmed these passages there. The [data page](https://personal.ntu.edu.sg/hmkiah/optimalESWC.html) for the paper has tables of small packings only up to 23 points; sizes 12 and 13 need 25 and 27.

## Limits of the search

* **We could not read the full text of Dai, Wang and Yin (2013).** It is a source for the block-five list and could contain further sizes. CKLW cite it, and their later list still leaves the 33 gaps. That is indirect evidence.
* We also did not read the full texts of Yin, Yan and Wang (2008), Jiang, Wang and Yin (2015), or Lamken (1994, 2015). For these we used abstracts, reviews and the way later papers describe them.
* The OpenAlex list of citing papers and GitHub's search refused our requests. The citing papers were taken from Semantic Scholar and OpenCitations, which are incomplete. Google Scholar and MathSciNet were not searched, and zbMATH only in part.
* arXiv, DataCite, Zenodo, OEIS, MathOverflow and public collections of AI-produced mathematics gave no matching claim.
* We did not check whether the published block-five designs have all blocks distinct.
