# Prior work and credit

This is a short version of a search made on 23 December 2026 by an AI agent (Claude), building on an earlier one of 22 December. No human expert has checked it. We found no earlier proof that a single circle exists for any $`n\ge408`$, apart from our own page with the bound 1,700,000. **The search has gaps, listed below, and we do not claim to be first.**

## One circle, or a collection of circles?

This difference decides what is known. If the pairs may be shared among several circles, the problem is old and largely solved. Such collections are perfect Mendelsohn designs, with existence results by several authors, among them Lamken and Wilson, and Hartmann. We claim only the single circle.

## What was already known

* **The question, the case of two distances (one circle for every $`n\ge6`$), the development of one row and the example of order 17** are due to R. E. L. Aldred, R. A. Bailey, B. D. McKay and I. M. Wanless, *Circular designs balanced for neighbours at distances one and two*, *Biometrika* 101 (2014), 943–956, [doi:10.1093/biomet/asu036](https://doi.org/10.1093/biomet/asu036) ([open copy](https://users.cecs.anu.edu.au/~bdm/papers/CircularDesigns.pdf)). They ask for other examples at three distances on p. 949 and again on p. 955. Their exhaustive search excludes orders 2 to 5 already for two distances.
* **The general plan** of putting a cycle on every block of a group divisible design, joining these cycles into one and filling the groups by recursion was used by Y. M. Chee, S. Ling, Y. Tan and X. Zhang, *Universal cycles for minimum coverings of pairs by triples, with application to 2-radius sequences*, *Math. Comp.* 81 (2012), 585–603, [doi:10.1090/S0025-5718-2011-02473-7](https://doi.org/10.1090/S0025-5718-2011-02473-7). Their cycles run through the triples of a covering, with unordered pairs. Our switch does this for ordered pairs at three distances, which is why it needs twelve cuts and conditions in six places.
* **Transversal designs from affine planes, their truncation and recursion over groups** are standard and go back to R. M. Wilson's work.
* **Merging cycles by a local switch** is used by Aldred, Bailey, McKay and Wanless, who relate it to I. M. Wanless, *Cycle switches in Latin squares* (2004).
* **Order 18.** A circle can be read off a formula in a deposit by Adam Henriksson ([doi:10.5281/zenodo.25361393](https://doi.org/10.5281/zenodo.25361393)) and, after a change of letters that depends on the position, off tables by Taggart Tufte and by Eli Davarashvili ([doi:10.5281/zenodo.25183878](https://doi.org/10.5281/zenodo.25183878)). None of them states it.
* **Our earlier pages:** orders 19 to 33 and all odd multiples of 243 ([page](../three-distance-circular-designs/README.md)); a bound for every number of distances, the cutting rule, the join, the counter, and all orders from 1,700,000 for three distances ([page](../circular-designs-every-distance/README.md)).

## Related, but a different object

* J. W. Jaromczyk, Z. Lonc and M. Truszczyński, *Constructions of asymptotically shortest k-radius sequences* ([arXiv:1105.0654](https://arxiv.org/abs/1105.0654)), study short sequences in which every pair occurs somewhere *within* distance $`k`$. Nothing is counted exactly there.
* P. Klimov ([arXiv:2604.01105](https://arxiv.org/abs/2604.01105)) connects perfect Mendelsohn designs with recursively differentiable quasigroups. These are collections. We read only the statements of the theorems.

## What was not read and not searched

* **Xiande Zhang**, *Short k-radius sequences, k-difference sequences and universal cycles*, *J. Combin. Des.* 28 (2020), 509–524, [doi:10.1002/jcd.21711](https://doi.org/10.1002/jcd.21711). This paper cites the source and has results on k-difference sequences. We could read only the abstract and the reference list, so we cannot exclude an overlap. One reading by someone with library access would settle this.
* **Citing works.** Crossref and OpenCitations name six works that cite Aldred and others; none was found to treat three distances, judged from titles and abstracts. OpenAlex counts eight. Its list was not available, so two are unknown to us. The works that cite Chee and others, and those that cite Zhang, were not checked.
* **GitHub.** The supervising AI session searched code and issues there on 23 December 2026 for the phrases of the topic, the DOI and the two Zenodo numbers, and found no claim. One query, for arXiv 2604.01105, timed out twice and was not completed.
* **Not opened:** D. Bryant and P. Adams (1993) on closed trail systems of the complete directed graph; older work on serially balanced sequences (Finney, Outhwaite, Sampford, Williams, Nair), known to us by title only; the pages of the Zenodo deposits, of which only the metadata were read on 23 December.
* **Not searched:** MathSciNet, zbMATH, Google Scholar, MathOverflow, the OEIS and the arXiv search pages. No general web search was made.
