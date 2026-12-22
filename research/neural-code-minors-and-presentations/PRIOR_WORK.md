# Prior work and credit

Checked on 22 December 2026. **We found no earlier paper that states an answer to the three questions. We do not claim to be first.** Two warnings come first.

* **Part A.** Trong-Thuc Trang's dissertation, [*Algebraic and Topological Methods in Computational Neuroscience*](https://digitalcommons.fau.edu/etd_general/433/) (Florida Atlantic University, August 2026), describes an algorithm that lists all codes one step above a given code in the same poset, with computed results. We could read only the abstract. It does not mention intervals. We cannot rule out that the full text contains a similar example.
* **Part C.** The negative answer follows in a few lines from a 2020 paper on graphs by Etienne Fieux and Bertrand Jouve. That paper does not mention neural codes. See [below](#part-c-deleting-a-neuron).

## The source of all three questions

* R. Amzi Jeffs, *Morphisms of Neural Codes*, *SIAM Journal on Applied Algebra and Geometry* 4 (2020), 99–122, [doi:10.1137/18M1205509](https://doi.org/10.1137/18M1205509), read as [arXiv:1806.02014v3](https://arxiv.org/abs/1806.02014v3). Morphisms, trunks, reduced codes and the poset PCode come from this paper. An [erratum](https://doi.org/10.1137/21M1450690) (6 (2022), 77–78) corrects Remark 1.7, which we do not use.
* R. Amzi Jeffs, *Morphisms, Minors, and Minimal Obstructions to Convexity of Neural Codes*, dissertation, University of Washington, 2021, [record](https://hdl.handle.net/1773/48062) and [text](https://www.math.cmu.edu/~amzij/pdf/Amzi_Jeffs_Thesis.pdf). The rank function and the word "minor" are from here.
* Neural codes were brought into algebra by Carina Curto, Vladimir Itskov, Alan Veliz-Cuba and Nora Youngs, [*The Neural Ring*](https://doi.org/10.1007/s11538-013-9860-3) (2013).

We read the arXiv version of the 2020 paper and not the journal version, so the numbers of its statements are those of arXiv. In versions 1 and 2 on arXiv the existence of a presentation was a conjecture. In version 3 it is Corollary 3.13, and Question 7.3 asks for unique factorization.

## Part A, intervals

* **The first block is Jeffs's.** Figure 4.4 of the dissertation (printed p. 77) shows the interval from {1, ∅} to {12, 1, 3, ∅}, with counts 1, 2, 1. The text on p. 75 discusses the two codes in the middle. Jeffs also reports that the intervals in that figure, up to rank 4, are unimodal.
* Example 4.5.14 of the dissertation lists codes by way of finite meet-semilattices, which are also the starting point of our general construction.
* Trong-Thuc Trang and R. Amzi Jeffs, [*Covering Relations in the Poset of Combinatorial Neural Codes*](https://proceedings.mlr.press/v282/trang26a.html), PMLR 282 (2026), 225–242, [arXiv:2512.04241](https://arxiv.org/abs/2512.04241), describe all single steps in the poset. This concerns Question 7.2.8 of the dissertation.
* Juliann Geraci, Alexander B. Kunin and Alexandra Seceleanu, [*Adjoints of Morphisms of Neural Codes*](https://arxiv.org/abs/2603.10837) (2026), also study single steps (Theorem 5.24). They do not count codes rank by rank.
* As a check on published diagrams, the search rebuilt all codes that are minors of codes on at most three neurons. There are 45 of them, with 394 intervals. All are unimodal, and 44 have counts 1, 2, 1.

We found no example with two peaks and no statement on repeated blocks.

## Part B, presentations

* **The code {∅, 1, 12} is an old example.** Jeffs uses it in Example 4.9 of the paper for products and on p. 75 of the dissertation. Suhith K N and Neha Gupta, [*Properties of graphs of neural codes*](https://arxiv.org/abs/2403.17548), treat it in Example 3.12 and classify codes whose words form a chain (Theorem 3.16).
* **Existence of some presentation** is Corollary 3.13 of the paper. Jeffs thanks the referees for the short proof and says that Caitlin Lienkaemper and Alex Kunin had resolved the question in a similar way.
* **The bijective case.** That a surjective morphism between codes with equally many trunks is an isomorphism is Proposition 3.16 of Jeffs's [*Sunflowers of Convex Open Sets*](https://arxiv.org/abs/1810.03741). See also Proposition 33 and the proof of Theorem 40 in Trang and Jeffs, and Theorem 4.11 in Katie Christensen and Hamid Kulosman, [*Some remarks about trunks and morphisms of neural codes*](https://arxiv.org/abs/1904.04470).
* **A smaller source in one example.** Corollary 3.4.3 and Example 3.4.4 of the dissertation give two presentations of one code, with 8 and 15 faces. Neither is claimed to be the smallest.
* **Factoring maps out of one code,** in place of maps onto one code, is treated in Lemma 3.13 of *Sunflowers* and in Lemmas 13 and 25 of Trang and Jeffs. Geraci, Kunin and Seceleanu (§5.2) extend morphisms to all subsets and study their adjoints.
* Alexander Kunin, Caitlin Lienkaemper and Zvi Rosen, [*Oriented matroids and combinatorial neural codes*](https://doi.org/10.5070/C63160427), *Combinatorial Theory* 3(1) (2023), use oriented matroids as sources in place of simplicial complexes (Theorem 2 and Question 6.4).

We found no answer to Question 7.3 and no presentation through which all others lift.

## Part C, deleting a neuron

* **An earlier example that settles the question.** Etienne Fieux and Bertrand Jouve, [*A hierarchy of dismantlings in graphs*](https://doi.org/10.1016/j.disc.2020.111914), *Discrete Mathematics* 343 (2020), 111914, Proposition 15, Figure 6 and Remark 16 in [arXiv:1902.04508v2](https://arxiv.org/pdf/1902.04508v2#page=9). They turn a dunce hat into a collapsible complex by adding vertices whose links are cones. Removing these vertices again gives a counterexample to Jeffs's conjecture as it is naturally read. We noticed this only after our own example was finished. [deletion.md](deletion.md#an-earlier-example-hidden-in-a-graph-paper) gives the argument, and `checks/graph_example.py` checks it.
* **The two smaller codes are Jeffs's constructions**: a complex without its empty face (2020 paper, Proposition 5.8), and the version with an extra neuron (dissertation, Theorem 4.4.3).
* **Locally great codes** were introduced by Aaron Chen, Florian Frick and Anne Shiu, [*Neural Codes, Decidability, and a New Local Obstruction to Convexity*](https://doi.org/10.1137/18M1186563), *SIAM Journal on Applied Algebra and Geometry* 3(1) (2019), 44–66. They show that such codes are locally good and give a locally good code that is not locally great (Example 5.14), using Bing's house.
* **Locally good codes form a down-set.** Jeffs credits Lienkaemper. It is Corollary 3.2 in Kunin, Lienkaemper and Rosen, and Theorem 4.3.4 in the dissertation.
* **Duplicating a neuron.** Neha Gupta and Suhith K N, [*Neural ring homomorphism preserves mandatory sets required for open convexity*](https://arxiv.org/abs/2310.06323), compute how links change (Lemma 3.13) and show that their homotopy type stays the same (Proposition 3.15).
* **Duplicating vertices of a complex.** Frank Lutz, [*Examples of Z-Acyclic and Contractible Vertex-Homogeneous Simplicial Complexes*](https://doi.org/10.1007/s00454-001-0057-4), *Discrete & Computational Geometry* 27 (2002), 137–154, uses the operation with equally many copies. Jonathan Ariel Barmak and Elias Gabriel Minian, [*Strong Homotopy Types, Nerves and Collapses*](https://doi.org/10.1007/s00454-011-9357-5), *Discrete & Computational Geometry* 47 (2012), 301–328, allow any numbers of copies (Definition 6.11 in [arXiv:0907.2954](https://arxiv.org/abs/0907.2954)) and show that the result collapses back to the original complex. So one direction of our theorem is known.
* **Related theorems for products.** Karim Adiprasito and Bruno Benedetti, [*Subdivisions, shellability, and collapsibility of products*](https://arxiv.org/abs/1202.6606), Corollary II.1.6, show that a contractible complex becomes collapsible after taking the product with a cube of high enough dimension. Their product is a different complex from ours. Someone who knows simple homotopy theory should be asked whether our theorem is known.
* **Collapsing onto something that does not collapse further** is classical. See Bruno Benedetti and Frank H. Lutz, [*The dunce hat in a minimal non-extendably collapsible 3-ball*](https://arxiv.org/abs/0912.3723), and a [MathOverflow discussion](https://mathoverflow.net/questions/119690/example-of-collapsible-complex-which-collapses-to-a-non-collapsible-complex).
* **The dunce hat with 8 vertices** is the triangulation given by Masahiro Hachimori. We took the list of triangles from [Sage](https://raw.githubusercontent.com/sagemath/sage/develop/src/sage/topology/simplicial_complex_examples.py).
* **Simple homotopy theory** is used as presented in Jonathan A. Barmak, [*Algebraic Topology of Finite Topological Spaces and Applications*](https://doi.org/10.1007/978-3-642-22003-6) (2011), §4.1.
* **Locally perfect codes,** the second half of Question 7.2.5, rest on work of R. Amzi Jeffs and Isabella Novik, [*Convex Union Representability and Convex Codes*](https://doi.org/10.1093/imrn/rnz055). We do not answer that half.
* Weida Liu, [arXiv:2612.03391](https://arxiv.org/abs/2612.03391), and other recent papers on neural codes concern whether codes have convex realizations. They do not treat this question.

We found no paper that connects these facts to Jeffs's conjecture. We also found no proof that enough duplication makes every contractible complex collapsible.

## How we searched

AI agents searched arXiv, Semantic Scholar, OpenCitations, DataCite, Zenodo, MathOverflow, OEIS, the web pages of the authors and public collections of AI-produced mathematics. They followed the papers that cite Jeffs's paper. Later sessions looked up the main sources again.

The search has gaps.

* The lists of citing papers in OpenAlex were not available because of a rate limit. Semantic Scholar gave 21 records, 16 with abstracts.
* We could not open the journal version of Jeffs's paper or the full text of two 2026 dissertations, by Trang and by [Geraci](https://digitalcommons.unl.edu/dissunl/474/).
* A search of all of GitHub was not possible, and some code and claim collections could be searched only in part.
* The additions in [extensions.md](extensions.md) were found after these searches, and nobody has searched for them in particular.

If you know an earlier source, please open an issue.
