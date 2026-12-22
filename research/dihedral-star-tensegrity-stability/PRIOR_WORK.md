# Prior work and credit

Checked 22 December 2026 by AI literature searches. We found no earlier proof or counterexample for the general conjecture, and no earlier statement of the formula for the critical height. Not finding one is not proof that none exists, and we make no priority claim.

## The source

J. Y. Zhang, S. D. Guest, R. Connelly and M. Ohsaki, [*Dihedral ‘star’ tensegrity structures*](https://doi.org/10.1016/j.ijsolstr.2009.05.018), *International Journal of Solids and Structures* 47(1) (2010), 1–9. Section, equation and page numbers here follow the [author preprint](https://www3.eng.cam.ac.uk/~sdg/preprint/Star.pdf) of 10 September 2008. The publisher's site refused us access to the journal version, so its numbering was not checked. Crossref lists no correction.

The paper contains:

* the shape, the tensions and the condition for a star to be indivisible (§§2 and 3),
* **a proof for part of the conjecture.** If $`n`$ is odd and $`v=(n-1)/2`$, the star is super stable (§4.2, equation (35)). It is then prestress stable at every height, so the critical height is 0,
* the test for prestress stability (§4.3, equation (36)),
* **numerical thresholds** for all indivisible stars with $`3\le n\le10`$ (Table 1, p. 13),
* the conjecture (§5, p. 14), with a report of numerical checks for many more sizes. The preprint gives the ranges as "all 3 ≤ n ≤ 100, although only simpler cases 3 ≤ n ≤ 1000 have been presented". The two ranges do not fit together, so we do not rely on them.

The geometry comes from prismatic tensegrities with the ring edges replaced by spokes. The paper credits R. Connelly and M. Terrell, *Globally rigid symmetric tensegrities*, *Structural Topology* 21 (1995), 59–78, for the older structures. It says that they have the same equilibrium positions and the same forces in the struts and the crossing cables.

## Closely related work

* **An earlier thesis.** Jingyao Zhang, [*Structural Morphology and Stability of Tensegrity Structures*](https://hdl.handle.net/2433/49132) (Kyoto University, 2007), chapter 8, already has the forces, the condition for being indivisible, the super-stable family, numerical results for $`n\le10`$ and the conjecture.
* **The super-stable family** is also in J. Y. Zhang, M. Ohsaki, S. D. Guest and R. Connelly, [*Stability of Tensegrity Structures with Dihedral Symmetry*](https://www3.eng.cam.ac.uk/~sdg13/preprint/ACPS2009.pdf) (Nagoya, 2009), §3.3, and is described in R. Connelly, [*Tensegrities and Global Rigidity*](https://pi.math.cornell.edu/~connelly/Tensegrity-Global.pdf), pp. 20–21.
* **Four struts.** J. Y. Zhang, S. D. Guest, M. Ohsaki and R. Connelly studied the star with $`n=4`$ and rigid members in a [2011 conference paper](https://www3.eng.cam.ac.uk/~sdg/preprint/multi-stable-star.pdf#page=3). From a plot they read that it is stable only when the height is more than 0.5 times the radius. This is a coarse value. The exact one is $`\sqrt{(\sqrt2-1)/2}\approx0.455`$, and Table 1 of the 2010 paper has 0.46.
* **The conjecture in a later book.** J. Y. Zhang and M. Ohsaki, *Tensegrity Structures* (2015), chapter 7, [*Star-Shaped Structures of Dihedral Symmetry*](https://doi.org/10.1007/978-4-431-54813-3_7), pp. 205–231. According to our AI literature search, §7.4.3 still states the remaining case as a conjecture. The AI referee could not open the chapter to confirm this.
* **The general test.** The theory of prestress stability is due to R. Connelly and W. Whiteley, [*Second-Order Rigidity and Prestress Stability for Tensegrity Frameworks*](https://doi.org/10.1137/S0895480192229236), *SIAM Journal on Discrete Mathematics* 9(3) (1996), 453–491. See also R. Connelly and S. D. Guest, [*Frameworks, Tensegrities, and Symmetry*](https://doi.org/10.1017/9780511843297) (2022). These works give the test. Its evaluation for the stars at each height is what we add.
* **Prismatic tensegrities.** J. Y. Zhang, S. D. Guest and M. Ohsaki, *Symmetric prismatic tensegrity structures*, [Part I](https://doi.org/10.1016/j.ijsolstr.2008.08.032) and [Part II](https://doi.org/10.1016/j.ijsolstr.2008.07.035), *International Journal of Solids and Structures* 46(1) (2009), 1–14 and 15–30, treat the version with cables around the rings.
* **Counting motions.** K. Kawaguchi and T. Kawata, [*Group theory approach of a tensegrity model with mechanisms*](https://doi.org/10.3130/aijs.73.1561), *Journal of Structural and Construction Engineering* 73(631) (2008), 1561–1568. It reports no finite mechanisms for stars with $`v=1`$ and gives no critical height. This seems to conflict with the motions of low stars, see the [discussion](../tensegrity-star-height-ranges/PRIOR_WORK.md).

## Later work on other questions

* A. Luo and H. Liu, [*Analysis for the Star-tensegrity Deployable Structure*](https://doi.org/10.11728/cjss2019.02.222), *Chinese Journal of Space Science* 39(2) (2019), studies a star with a central member that can be folded.
* J. Y. Zhang, Okano and Ohsaki, [2019 conference abstract](https://congress.cimne.com/Formandforce2019/admin/files/fileabstract/a201.pdf), studies the several stable shapes of the four-strut star. It gives no formula for the height.
* A. Luo, G. Xing, H. Liu, Z. Cao, J. Lu, Y. Feng and T. Liu, [*Stiffness properties of “star” tensegrity structures under the compressive loading*](https://doi.org/10.1108/EC-03-2025-0202), *Engineering Computations* 42(9) (2025), 3636–3655, studies loaded stars.

## What is new here

* a proof of the conjecture for all indivisible stars outside the family that the authors had settled,
* the simple height $`c/\sqrt s`$ that is always enough,
* the exact critical height, with a proof that the test fails at and below it,
* how the critical height depends on $`n`$ and $`v`$, and its growth for large $`n`$.

The simple bound and the choice of reference frame were first proposed, without proof, in an AI-generated preliminary note for this project.

## Limits of the search

* OpenAlex counts 45 works that cite the paper. We could identify 44, because its list of citing works was not available to us. Not all of them could be read in full.
* Zenodo and MathDB refused some requests, and GitHub limited our code searches.
* We searched in English, Chinese and Japanese. Theses and reports that are not indexed, or that use other names for these structures, would be missed.
