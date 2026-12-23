# Prior work and credit

This is a short version of searches made on 23 December 2026 by AI agents. No human expert has checked it. The quotations, authors and DOIs were then checked again by another AI session against the papers and Crossref.

## The conjecture

**The source.** W. A. Malik, N. C. Martins and A. Swami, "Optimal Sensor Placement for Intruder Detection", [arXiv:1109.5466](https://arxiv.org/abs/1109.5466), 26 September 2011, one version. The conjecture is Conjecture 5.1 on p. 18.

**The conference paper.** "Optimal sensor placement for intruder detection: New design principles", 49th Allerton Conference, 2011, pp. 1537–1543, [doi:10.1109/allerton.2011.6120350](https://doi.org/10.1109/allerton.2011.6120350). We read the abstract, not the paper. The abstract states the same conjecture: "It is conjectured that the set of optimal placements for a given (M, N) can always be placed on a majorization-based partial order."

**The dissertation.** W. A. Malik, "Model Based Optimization and Design of Secure Systems", [University of Maryland, 2013](http://hdl.handle.net/1903/15133). We read chapter 5. It repeats the conjecture as open (Conjecture 5.3, p. 131), with no proof and no counterexample.

What these three texts already say:

* **At most five detectors.** The source states (Proposition 5.1) that at fixed $`P_D`$ the optimum moves up the order as $`P_F`$ grows. Its proof (p. 56) states the same with the roles exchanged. It writes out $`(M,N)=(4,4)`$ and says that the other cases can be proved similarly. The conjecture itself is immediate here, because all placements can be compared.
* **Six detectors.** The source (p. 18) and the dissertation (p. 131) list 6, 51, 42, 321, 2211, 21111 as a set of optimal placements for $`(6,6)`$, without a written proof. The Allerton abstract and the dissertation (Proposition 5.3, p. 127) extend the statement on moving up the order to $`M\le6`$. The dissertation again writes out only the case $`(4,4)`$. This does not by itself give the conjecture for six detectors, because it compares two pairs $`(P_F,P_D)`$ only when one is at least the other in both coordinates.
* **Seven detectors.** At $`(7,8)`$, (3,2,1,1) is strictly optimal at $`(P_F,P_D)=(0.46,0.60)`$ and $`(0.48,0.50)`$, and (2,2,2,1) at $`(0.48,0.60)`$ (source, pp. 56–57; dissertation, p. 130). So at fixed $`P_D=0.60`$ raising $`P_F`$ moves the optimum down the order, and at fixed $`P_F=0.48`$ raising $`P_D`$ does too. The two placements can be compared, so this does not refute the conjecture.
* **The number of places.** The source proves that $`N`$ does not matter for $`N>M`$ (Theorem 4.2), and that one detector everywhere is never strictly optimal for $`N=M`$ (Theorem 4.1).

**What we add**, as far as this search shows: the conjecture for $`M=6,7,8`$, its failure for every $`M\ge9`$, the ladders for $`M=7`$ and $`8`$, the fact that every step is needed, and optima that cannot be compared although one rate is fixed (single examples, and every $`M\ge50{,}000{,}000`$ at $`P_D=18/25`$). Also the share of detectors that stand alone when $`P_F=\mu/M`$.

**Papers that cite the source.** Semantic Scholar lists two. One is [A. H.-W. Liu's thesis](https://doi.org/10.7907/MZWJ-T222) (Caltech, 2013). We searched its full text. It cites the paper once in passing and says nothing on the conjecture. The other is a 2020 paper by Monakhov and others, [doi:10.1109/Dynamics50954.2020.9306149](https://doi.org/10.1109/Dynamics50954.2020.9306149), judged by its title. OpenAlex counts three citing works. We could not identify the third.

## Perfect detection

With $`P_D=1`$ the problem is the one posed by R. R. Weber in "A problem of ammunition rationing" (1985), with $`P_F`$ as the miss probability. A stock of shots is divided among enemies who come one after another, and one maximises the expected time until an enemy is first missed. This work is on the [author's page](https://www.statslab.cam.ac.uk/~rrw1/publications/).

**With a discount.** Let each further place count $`\beta_j`$ times as much as the one before. For $`\beta_j\le1`$ this is the offline "frail fighter" problem of A. M. Krieger and E. Samuel-Cahn (2013), [doi:10.1239/jap/1371648949](https://doi.org/10.1239/jap/1371648949): put $`P(X\ge k)=\beta_1\cdots\beta_k`$ for the number $`X`$ of enemies. Their expected number of enemies shot down is then our value minus 1. The [translation](discounts-and-large-numbers.md#the-same-problem-in-the-literature) holds exactly, with the exceptions listed there. So:

* *Theirs, for $`\beta_j\le1`$:* more is held back when the stock grows (Theorem 2). A longer sequence of enemies, in the hazard rate order, gives a more spread out allocation (Corollary 1, our Theorem 1 (iii)). They state both for one optimal allocation, chosen by a rule.
* *Ours:* the case $`\beta_j>1`$, and the statement for every optimal allocation. These are small extensions.
* *Not found:* that the optimal allocation moves in majorization order with the miss probability (our Theorem 1 (ii)). They keep the miss probability fixed. Part of the older literature was not available to us, and we do not claim that this is new.

We asked of each paper: does it prove that the optimal allocation moves in majorization order as the miss probability grows?

| Paper | What we read | Finding |
|---|---|---|
| Weber 1985 | its page on this problem (p. 148) | No. The first allocation need not grow with the stock: 3, 4, 3, 4 for a stock of 9 to 12 at miss probability 1/2 |
| Krieger and Samuel-Cahn, *J. Appl. Probab.* 50 (2013), 403–418, [doi:10.1239/jap/1371648949](https://doi.org/10.1239/jap/1371648949) | sections 1 to 4 and the appendix | The closest. It contains our problem, also with discounts up to 1, see above. Majorization order in the number of enemies, with the miss probability fixed. Theorem 2 is step 7.2 of our proof, for the allocation chosen by their rule |
| Weber, "ABCs of the bomber problem and its relatives", *Ann. Oper. Res.* 208 (2013), 187–208, [doi:10.1007/s10479-011-1015-z](https://doi.org/10.1007/s10479-011-1015-z) | a large part of the author's draft, the rest by keyword | Not found. Its Appendix B uses a similar majorization argument for the weight of the last stage |
| Bartroff, Goldstein, Rinott and Samuel-Cahn, [arXiv:1103.0308](https://arxiv.org/abs/1103.0308); Bartroff, [arXiv:1103.0309](https://arxiv.org/abs/1103.0309); Bartroff and Samuel-Cahn, [arXiv:1107.5066](https://arxiv.org/abs/1107.5066); Bartroff, Goldstein and Samuel-Cahn, [arXiv:1007.3025](https://arxiv.org/abs/1007.3025) | by keyword | Not found |
| Kamihigashi, *Ann. Oper. Res.* 248 (2017), 579–588, [doi:10.1007/s10479-016-2265-6](https://doi.org/10.1007/s10479-016-2265-6) | by keyword | Not found |

L. A. Shepp, G. Simons and Y.-C. Yao, "On a problem of ammunition rationing", *Adv. Appl. Probab.* 23 (1991), 624–641, [doi:10.2307/1427626](https://doi.org/10.2307/1427626), showed for continuous ammunition that the first allocation need not grow with the stock. We know this from the abstract.

So the problem is known and the ordering was not found in what we read. **We do not claim Theorem 7.1 is new.** The same holds for the case $`N=M`$ in [equal-sites.md](equal-sites.md), and for every $`N`$ and every discount in [discounts-and-large-numbers.md](discounts-and-large-numbers.md).

M. Sato, "On optimal ammunition usage when hunting fleeing targets", *Probab. Engrg. Inform. Sci.* 11 (1997), 49–64, [doi:10.1017/S0269964800004678](https://doi.org/10.1017/S0269964800004678), was read as an abstract only. It is about when to fire or retire with targets of random value. The abstract mentions no discount, no majorization and no change of the miss probability.

## Very many detectors

We found nothing earlier on the two results for imperfect detection, Theorem 4 and Proposition 7 of [discounts-and-large-numbers.md](discounts-and-large-numbers.md). The constant $`\log2`$ in Proposition 7 also appears in group testing (survey: M. Aldridge, O. Johnson and J. Scarlett, "Group testing: an information theory perspective", [arXiv:1902.06002](https://arxiv.org/abs/1902.06002), searched by keyword). There it makes about half of the tests positive. The resemblance is only an analogy.

## Not opened and not searched

* **Not opened, abstract or title only:** the Allerton paper; Shepp, Simons and Yao (1991); E. Samuel, [doi:10.2307/3212156](https://doi.org/10.2307/3212156) (1970); Simons and Yao, [doi:10.2307/1427543](https://doi.org/10.2307/1427543) (1990); Hsuan and Tu, [doi:10.2139/ssrn.7252938](https://doi.org/10.2139/ssrn.7252938) (2026); Atkinson and Kress, [doi:10.1287/opre.2024.1025](https://doi.org/10.1287/opre.2024.1025) (2025); Monakhov and others (2020); Marshall and Olkin's book on majorization.
* **GitHub:** code searches for the topic, the arXiv number and the authors' names on 23 December 2026 found no solution. Such searches do not see everything, and collections of AI mathematics there were not gone through one by one. For discounts, the fighter problem and very many detectors, code and issue searches on the same day also found no solution.
* **Mathematics Stack Exchange:** three short keyword searches on 23 December 2026 found nothing relevant.
* **Not searched:** MathOverflow, the general web, zbMATH, OEIS, IEEE Xplore, Google Scholar, and some lists of problems solved with AI. Many keyword searches at Semantic Scholar were refused.
* **Not opened, for the part on discounts.** *Abstract only:* Sato (1997) above, and two more papers by Sato, [doi:10.15807/jorsj.39.435](https://doi.org/10.15807/jorsj.39.435) (1996) and [doi:10.15807/jorsj.40.206](https://doi.org/10.15807/jorsj.40.206) (1997); T. Namekata, Y. Tabata and T. Nishida, [doi:10.15807/jorsj.23.353](https://doi.org/10.15807/jorsj.23.353) (1980) and [doi:10.15807/jorsj.24.339](https://doi.org/10.15807/jorsj.24.339) (1981). *Title only:* Derman, Lieberman and Ross (1975), Kisi (1976), Mastran and Thomas (1973), Prastacos (1983). The works that cite Sato (1997) were not checked.
* **Searched lightly:** the field of redundancy allocation in reliability theory, which uses majorization a lot.
* **Searched, nothing found on the conjecture:** records of arXiv, Crossref and DataCite, and two public lists of solved problems (Left to Solve and AI Proof Watch), by page address only.
