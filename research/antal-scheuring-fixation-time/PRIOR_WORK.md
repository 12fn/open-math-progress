# What was known about fixation time?

## Comparing the time with neutrality

T. Antal and I. Scheuring, [*Bulletin of Mathematical Biology* 68 (2006), 1923–1944](https://doi.org/10.1007/s11538-006-9061-4), give the [exact time and symmetry between the two mutants](https://arxiv.org/pdf/q-bio/0509008#page=7). Their [three conjectures](https://arxiv.org/pdf/q-bio/0509008#page=17) remain in [the journal version, p. 1940](https://webhomes.maths.ed.ac.uk/~antal/Mypapers/fixtime06.pdf#page=18). They give equality at size two, order $`N\log N`$ for fixed games inside the bistable region at large sizes, and random tests through 100.

**Conjectures 1 and 3 were known under weak selection at fixed size.** C. Taylor, Y. Iwasa and M. A. Nowak, [*Journal of Theoretical Biology* 243 (2006), 245–251](https://doi.org/10.1016/j.jtbi.2006.06.016), give the bistable speedup in [Appendix B, Eq. B.2](https://pmc.ncbi.nlm.nih.gov/articles/PMC2879639/#APP2). Their symmetry result holds at arbitrary strength. Symmetry alone compares the two directions of fixation.

See also P. M. Altrock and A. Traulsen, [*New Journal of Physics* 11 (2009), 013012, Eq. 28](https://arxiv.org/pdf/0812.0851#page=10) and [§7.3](https://arxiv.org/pdf/0812.0851#page=13), and B. Wu, P. M. Altrock, L. Wang and A. Traulsen, [*Physical Review E* 82 (2010), 046106, Eq. 34](https://arxiv.org/pdf/1010.2105#page=7). With fitness $`1-w+w\pi`$ and average payoff difference $`\pi_A-\pi_B=ui+v`$, the Moran derivative is
```math
 T'(0)=-\frac{uN^2(N-1)(N-2)}{36}
 =-\frac{N^2(N-2)}{36}(a-b-c+d).
```
Both hypotheses force $`u>0`$. For each fixed $`N>2`$ this gives strict speedup for sufficiently small positive $`w`$.

P. M. Altrock, A. Traulsen and T. Galla, [*Journal of Theoretical Biology* 311 (2012), 94–106, §5.5](https://arxiv.org/pdf/1204.3863#page=20), inferred monotone speedup numerically for their coordination games with exponential fitness and studied the strong-selection limit. Our [comparison](proof.md) works at every strength with positive fitnesses and nonincreasing $`g_i/f_i`$. Monotonicity in selection strength is a separate question.

## Invasion and eventual success

**The failure of the converse of conjecture 3 was already visible.** Antal and Scheuring's [Table 1](https://arxiv.org/pdf/q-bio/0509008#page=5) and [Fig. 3](https://arxiv.org/pdf/q-bio/0509008#page=16) allow fast fixation when both types can invade. For instance, evaluating their $`(2.5,4,3,1)`$ curve at $`N=11`$ gives $`T=24370755082901227/227543930400504<110`$. Only one mutant fixes more often than neutral. The same distinction applies to [Altrock, Traulsen and Galla, Fig. 4](https://arxiv.org/pdf/1204.3863#page=19). Our five-player matrix is a small exact illustration of the known phenomenon.

F. Della Rossa, F. Dercole and C. Vicini, [*Bulletin of Mathematical Biology* 79 (2017), 1070–1099](https://doi.org/10.1007/s11538-017-0269-2), [Table 1](https://link.springer.com/article/10.1007/s11538-017-0269-2/tables/1), also list fast mutual invasion in classes 5A/B and slow fixation with both types favored in class 6. The literature review had access to tables, figures and the abstract. We could not confirm the scope of any exclusion argument or the precise correspondence of fitness maps.

The searches found no earlier speedup passing **both fixation probability tests** in this model. Our [counterexamples](first-and-second.md) include a family in which the game varies with size. Fixed-game limits leave that possibility open.

## Where dove fixation is least likely

D. L. Pires and M. Broom, [*Proceedings of the Royal Society A* 478 (2022), 20220577](https://doi.org/10.1098/rspa.2022.0577), identify the global minimum in [§3.2](https://arxiv.org/pdf/2207.07716#page=12). Their [Appendix A](https://arxiv.org/pdf/2207.07716#page=18) and [Fig. 6](https://arxiv.org/pdf/2207.07716#page=19) already report both scaling orders for this game. We read these as trends. [Pires's thesis](https://openaccess.city.ac.uk/id/eprint/34779/1/Pires%20thesis%202024%20PDF-A.pdf#page=194) repeats them. [Broom, Hadjichrysanthou and Rychtář (2010)](https://www.staff.city.ac.uk/mark.broom/BHRy10.pdf#page=17) had observed eventual increase for a complete-graph example.

F. A. C. C. Chalub and M. O. Souza, [*Journal of Mathematical Biology* 72 (2016), 283–330, Theorem 1 and §3.2](https://arxiv.org/pdf/1408.6501#page=6), give the continuous approximation with relative control down to one mutant. When $`Nw`$ stays on a fixed positive scale, it gives the same leading probability profile. [Part II](proof.md#ii-the-global-minimum-under-weak-selection) controls differences over all integer sizes, gives a bounded location error and evaluates the limiting time at the minimum.

## Search limits

The two reviews through 22 December 2026 covered papers and theses, citation lists, preprints, public problem boards and result catalogues. Some records had titles only. Some citation queries were rate-limited, and recent or unindexed work can be missed. Repository checks from the reviews were not repeated for this page. These are limited search findings.
