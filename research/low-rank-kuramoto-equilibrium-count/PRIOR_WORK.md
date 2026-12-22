# Prior work and credit

Checked 22 December 2026. We found no earlier formula for the generic count at general rank. Not finding one is not proof that none exists, and we make no priority claim. Several parts of the result were known, and this page says which.

Below, $`B(n)=\binom{2n-2}{n-1}`$ is the count without a condition on the rank. A *split* is a division of the oscillators into a first and a second group, of sizes $`p`$ and $`q`$.

## The question and the case of rank one

Owen Coss, Jonathan D. Hauenstein, Hoon Hong and Daniel K. Molzahn, [*Locating and counting equilibria of the Kuramoto model with rank-one coupling*](https://doi.org/10.1137/17M1128198), *SIAM Journal on Applied Algebra and Geometry* 2(1), 45–71 (2018), [arXiv:1705.06568](https://arxiv.org/abs/1705.06568).

* They prove the count $`2^n-2`$ at rank one ([Corollary 4.4](https://arxiv.org/pdf/1705.06568v2#page=19)).
* [Table 2](https://arxiv.org/pdf/1705.06568v2#page=20) has numerical counts for ranks 1 to 5 and up to ten oscillators, computed with Bertini.
* From this table they observe that the counts for ranks $`r`$ and $`r+1`$ are equal for $`n\le2r+1`$ and differ for $`n\ge2r+2`$, and that the first difference is $`\binom{2r+2}{r+1}`$. At the end of the paper they ask how rank, number of oscillators and number of equilibria are related.

We read the arXiv version. The journal's typeset table was not accessible to us. We found no published correction to the two entries discussed in the [README](README.md#the-two-table-entries).

Coss's doctoral dissertation (*Analyzing the Equilibria of Coupled Oscillators*, North Carolina State University, 2020) also considers couplings of arbitrary rank. The literature check for this page reports that it treats methods for finding stable equilibria there, and that its section on counting covers rank one.

## The count without a rank condition

* J. Baillieul and C. Byrnes, [*Geometric critical point analysis of lossless power system models*](https://doi.org/10.1109/TCS.1982.1085093), *IEEE Transactions on Circuits and Systems* 29(11), 724–737 (1982), is the source of the bound $`B(n)`$. We know it through later papers and did not read it.
* Tianran Chen, [*Directed acyclic decomposition of Kuramoto equations*](https://doi.org/10.1063/1.5097826), *Chaos* 29(9) (2019), [arXiv:1903.04492](https://arxiv.org/abs/1903.04492), sends the frequencies to infinity and matches the solutions with directed subnetworks, for generic coefficients. This is the main device of our first proof. For the complete network the subnetworks correspond to splits.
* Tianran Chen, Evgeniia Korchevskaia and Julia Lindberg, [*On the typical and atypical solutions to the Kuramoto equations*](https://doi.org/10.1137/24M1696718), *SIAM Journal on Applied Algebra and Geometry* 10(2), 412–449 (2026), [arXiv:2210.00784](https://arxiv.org/abs/2210.00784), prove the generic count for symmetric coupling on every network (Theorem 3.5). They characterize the couplings with fewer solutions (Theorem 4.17).
* Paul Alexander Helminck and Yue Ren, [*Generic root counts and flatness in tropical geometry*](https://doi.org/10.1112/jlms.70171), *Journal of the London Mathematical Society* 111(5) (2025), [arXiv:2206.07838](https://arxiv.org/abs/2206.07838), treat the model with tropical geometry in Example 6.12.

**What follows for low rank.** The criterion of Chen, Korchevskaia and Lindberg asks for vectors without zero entries in the left and right kernels of a block of the coupling matrix. For a generic matrix of rank $`r`$ both exist exactly when both sides of the block are larger than $`r`$. So their theorem already locates the first drop at $`n=2r+2`$. This short deduction is ours, and we did not find it stated. It does not give the number of missing solutions.

## The count for one split

The first proof assigns $`\sum_{j=0}^{r-1}\binom{p-1}{j}\binom{q-1}{j}`$ solutions to a split. This number follows from published work in statistics.

* Oliver Clarke, Serkan Hoşten, Nataliia Kushnerchuk and Janike Oldekop, [*Matroid stratification of ML degrees of independence models*](https://doi.org/10.2140/astat.2024.15.199), *Algebraic Statistics* 15(2), 199–223 (2024), [arXiv:2312.10010](https://arxiv.org/abs/2312.10010), study tables of size $`p\times q`$ with a matrix $`W`$ of scaling factors. The *maximum likelihood degree* is the number of complex solutions of the likelihood equations. They show that it is an invariant, called the *beta invariant*, of the columns of the matrix with blocks $`I_p`$ and $`W`$ (Theorem 1.3). For real $`W`$ it counts bounded regions (Corollary 2.6). For a generic $`W`$ of rank $`r`$ a short calculation turns the beta invariant into the sum above. That calculation is ours.
* The scaled model is also in Carlos Améndola, Nathan Bliss, Isaac Burke, Courtney R. Gibbons, Martin Helmer, Serkan Hoşten, Evan D. Nash, Jose Israel Rodriguez and Daniel Smolkin, [*The maximum likelihood degree of toric varieties*](https://doi.org/10.1016/j.jsc.2018.04.016), *Journal of Symbolic Computation* 92, 222–242 (2019), [arXiv:1703.02251](https://arxiv.org/abs/1703.02251), §6.
* A 2026 manuscript by Scott Schubr, [*Strict monotonicity of likelihood degrees and six complete spectra for two-way independence models*](https://zenodo.org/records/24669165), states that a smallest square minor in which two scalings differ changes the degree by at least one. For one split this is the unit loss at the first drop.
* The tools are older. Bounded regions: Thomas Zaslavsky, [*Facing up to arrangements*](https://doi.org/10.1090/memo/0154), *Memoirs of the American Mathematical Society* 1, no. 154 (1975). Critical points of products of powers of linear forms: A. Varchenko, [*Critical points of the product of powers of linear functions and families of bases of singular vectors*](https://www.numdam.org/item/CM_1995__97_3_385_0/), *Compositio Mathematica* 97(3), 385–401 (1995), and Peter Orlik and Hiroaki Terao, [*The number of critical points of a product of powers of linear functions*](https://doi.org/10.1007/BF01241120), *Inventiones Mathematicae* 120(1), 1–14 (1995). The link with likelihood: June Huh, [*The maximum likelihood degree of a very affine variety*](https://doi.org/10.1112/S0010437X13007057), *Compositio Mathematica* 149(8), 1245–1266 (2013), [arXiv:1207.0553](https://arxiv.org/abs/1207.0553). We cite Zaslavsky, Varchenko, and Orlik and Terao without having read them for this work.

## The loss for one split

The second proof assigns the loss $`\sum_{j\ge r}\binom{p-1}{j}\binom{q-1}{j}`$ to a split. The same number is a loss of degree when a *Segre variety*, the set of matrices of rank one, is projected by leaving out a block of entries.

* Paolo Aluffi, [*Degrees of projections of rank loci*](https://doi.org/10.1080/10586458.2015.1028689), *Experimental Mathematics* 24(4), 469–488 (2015), [arXiv:1408.1702](https://arxiv.org/abs/1408.1702), Example 5.11, finds degree 887 for matrices of size $`7\times7`$ without a $`2\times2`$ block. The full degree is 924. The loss is $`37=\binom65^2+\binom66^2`$, which is our expression for $`p=q=7`$ and $`r=5`$.
* Alberto Corso and Uwe Nagel, [*Monomial and toric ideals associated to Ferrers graphs*](https://doi.org/10.1090/S0002-9947-08-04636-9), *Transactions of the American Mathematical Society* 361(3), 1371–1395 (2009), [arXiv:math/0609371](https://arxiv.org/abs/math/0609371), Corollary 5.6, give a degree formula from which the general case follows by counting lattice paths. That deduction is ours.

## What we did not find

* a formula that adds up the splits to the full count for the Kuramoto equations at rank two or higher,
* the loss at each boundary component of these equations when several components meet,
* a correction or an independent recomputation of the two entries of Table 2.

These are the parts we add.

## Related work on real solutions

These papers ask how many equilibria are real, which is a different question.

* Julia Lindberg, Alisha Zachariah, Nigel Boston and Bernard Lesieutre, [*The distribution of the number of real solutions to the power flow equations*](https://doi.org/10.1109/TPWRS.2022.3170232), *IEEE Transactions on Power Systems* 38(2), 1058–1068 (2023), [arXiv:2010.03069](https://arxiv.org/abs/2010.03069).
* Zixuan He, [*The sharp equilibrium count for positive rank-one Kuramoto coupling*](https://doi.org/10.5281/zenodo.24795936) (3 December 2026), claims that the maximum number of real equilibria for positive rank-one coupling is 2^n − 2. We have read only its description.
* Sungwoo Kang, [*The maximum number of equilibria of the Kuramoto model with rank-one coupling*](https://zenodo.org/records/24810650) (2026), a manuscript on real equilibria at rank one.

## Limits of the search

* We searched arXiv, the web, Zenodo, DataCite, OEIS, MathOverflow and several public collections of AI-produced mathematics, by title, identifiers, subject words and the numbers 2060 and 11862 with their neighbours.
* Lists of citing papers were incomplete. OpenAlex reports 34 papers that cite Coss et al. but refused to list them. Semantic Scholar gave 29 records, which were checked by abstract or title.
* Some sites limited or blocked our requests.
* Work that is not indexed, or that uses other names, would be missed. The matches in statistics and in projective geometry show that the same numbers appear under quite different names.
