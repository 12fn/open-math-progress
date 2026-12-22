# Prior work and credit

Checked 22 December 2026. We found no earlier proof of the count for four and three sites. Not finding one is not proof that none exists, and we make no priority claim.

## The source

Yue Ren, Johannes W. R. Martini and Jacinta Torres, *Decoupled molecules with binding polynomials of bidegree (n, 2)*, [*Journal of Mathematical Biology* 78 (2019), 879–898](https://doi.org/10.1007/s00285-018-1295-x), also [arXiv:1711.06865](https://arxiv.org/abs/1711.06865).

These parts are theirs:

* **The model and the case of two sites.** For $`n`$ and 2 sites they prove that there are $`2(n!)^2`$ decoupled molecules up to relabeling (Theorem 1.1).
* **The number 162,432.** They computed it as a mixed volume (section 5.2, Figure 8). A mixed volume is an upper bound for the count.
* **The numerical count.** They found 156,966 solutions numerically, 5,466 short of that bound (section 5.4).
* **The conjecture.** Question 6.1 conjectures that the number for four and three sites equals 162,432.
* **The route.** Section 5.2 notes that criteria on Newton nondegeneracy guarantee equality, but that these "were infeasible to verify for the cases of interest such as (4, 3)".
* **Three and three sites.** Section 5.3 confirms the mixed volume 1,944 with a Gröbner basis computed in Singular.

The mixed volume, the numerical count and the conjecture are also in the authors' German report in [Computeralgebra-Rundbrief 62 (March 2018), p. 11](https://fachgruppe-computeralgebra.de/data/CA-Rundbrief/car62.pdf#page=11).

## Fixing the edges

Our proof first fixes the products of the interactions along each row and column, which leaves $`4!\,3!=144`$ cases. This idea has precedents.

* Johannes W. R. Martini, Martin Schlather and G. Matthias Ullmann, [*On the interaction of different types of ligands binding to the same molecule Part II*](https://doi.org/10.1007/s10910-012-0108-5), *Journal of Mathematical Chemistry* 51 (2013), 696–714. Proposition 3 recovers the microstate constants along the fully occupied edges up to permutation. Remark 2 (p. 709) proposes a maximum of $`n_1!\,n_2!`$ molecules and names the assumption that is not proved: that the solution is unique once the permutations are fixed. For four and three sites this is the number 144. The later count $`2(n!)^2`$ for $`n`$ and 2 sites is already larger than that maximum.
* Martini's [dissertation](https://madoc.bib.uni-mannheim.de/36161/1/diss.pdf) has the same invariant in Proposition 60 (printed p. 63), and in section 4.7 (printed p. 65) an iteration for three and three sites that starts from such a choice of permutations.

These works do not count the solutions that remain for each choice. For four and three sites that number is 1,128.

## The theorem behind the count

D. N. Bernshtein, [*The number of roots of a system of equations*](https://doi.org/10.1007/BF01075595), *Functional Analysis and Its Applications* 9 (1975), 183–185. It bounds the number of isolated solutions by the mixed volume and gives the condition for equality that we check.

## What we add

The exact check of that condition for four and three sites. It becomes feasible because fixing the row and column products reduces twelve unknowns to six. The special relations between the coefficients are kept throughout. The referee added a second proof of the lower bound and the remarks on [larger sizes](larger-sizes.md).

## Later work

We looked at the works that cite the paper. None settles this case.

* Nidhi Kaihnsa's 2019 dissertation, and Kaihnsa, Ren, Safey El Din and Martini, [*Cooperativity, absolute interaction, and algebraic optimization*](https://doi.org/10.1007/s00285-020-01540-8) (2020), study how little interaction a given binding polynomial needs.
* Breiding and Timme's paper on [HomotopyContinuation.jl](https://arxiv.org/abs/1711.10911) uses three and two sites as an example in its first version and finds the 72 solutions.
* Wei and Wei, [*Homotopy continuation for the spectra of persistent Laplacians*](https://doi.org/10.3934/fods.2021017) (2021), cite it as an application of homotopy continuation.

## Limits of the search

On the same day we also searched arXiv, zbMATH, Zenodo, DataCite, OEIS, MathOverflow, public lists of solved problems and AI-generated claims, and public code repositories. We used the title, the authors, the paper's identifiers and the numbers 162432, 156966 and 1128. We found no other claim. Some services limited how much we could search, code search was incomplete, and large repositories were only read in part. Very recent work may be missing.
