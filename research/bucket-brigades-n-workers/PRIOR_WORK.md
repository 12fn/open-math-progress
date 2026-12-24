# Prior work and credit

This is a short version of a search made by AI agents on 24 December 2026. No human expert has checked it. "Not found" always means: not found in what we could open. **Several papers on conditions for self-balancing lines could not be read** (list below). Two of them announce a sufficient condition in the abstract.

**Theorems 13 and 14 of [proof.md](proof.md) were not part of the search.** They come from referees of this work and are newer than it.

## Credit

* **The model.** The model, and balance when workers go from slowest to fastest, are due to J. J. Bartholdi III and D. D. Eisenstein, *A production line that balances itself* ([Oper. Res. 44 (1996), 21–34](https://doi.org/10.1287/opre.44.1.21)). They also report, from simulations with work stations, long-term behaviour that depends on the starting positions. (Pages 23–28 and 30–33 read.)
* **Three workers.** J. J. Bartholdi III, L. A. Bunimovich and D. D. Eisenstein, *Dynamics of two- and three-worker "bucket brigade" production lines* ([Oper. Res. 47(3) (1999), 488–491](https://doi.org/10.1287/opre.47.3.488)), stated the three-worker result, with computational support but without a published proof. They also showed that $`v_1\lt v_n`$ is necessary for every $`n`$, which is why the constant in our sum condition cannot be improved, and described the three-worker form of our cycle. (Read in full.)
* **The fastest worker last.** They remark, without giving an example, that a fastest last worker does not guarantee balance for more than three workers. Our examples also pass the root test. (Read in full.)
* **The open problem.** Y. Alghouass, A. Driouch, M. Lagmah and F. Meunier, *Bucket brigades: uniqueness of the fixed point and three-worker asymptotics* ([arXiv:2604.17127](https://arxiv.org/abs/2604.17127), 2026), proved that the balanced state is unique for every number of workers, pointed out the missing three-worker proof, and named four or more workers as an open problem. (Version 1 read in full.)
* **Equal speeds.** When neighbouring workers may be equally fast, the condition is the equality case of the Eneström–Kakeya theorem, studied by Hurwitz and settled by N. Anderson, E. B. Saff and R. S. Varga ([Linear Algebra Appl. 28 (1979), 5–16](https://doi.org/10.1016/0024-3795%2879%2990113-7)). (We read the first two pages, and the exact statement in the first two pages of their later paper, [SIAM J. Math. Anal. 12 (1981), 10–22](https://doi.org/10.1137/0512002). Hurwitz not read.)
* **Related models.** Related models with finite walk-back speeds, tree-shaped lines or random work were studied by J. J. Bartholdi III, D. D. Eisenstein and Y. F. Lim ([2006](https://doi.org/10.1016/j.ejor.2004.07.034), [2009](https://doi.org/10.1002/nav.20337)) and by J. J. Bartholdi III, D. D. Eisenstein and R. D. Foley ([2001](https://doi.org/10.1287/opre.49.5.710.10609)). (All three searched and partly read.)
* **What we did not find.** We found no earlier version of our conditions, but could not read several papers on self-balancing conditions, among them Bratcu, Henrioud and Minzu (2001) and Bratcu and Dolgui (2008), of which we saw the abstracts only, and Bunimovich (2001), of which we saw the title only.

## Result by result

| Result here | What was known |
|---|---|
| Three workers, exact condition (Theorem 1) | **Statement known since 1999.** The case of increasing speeds was proved in 1996. We know of no published proof of the rest. |
| Last worker faster than all others together (Theorem 7) | No earlier statement found; the unread papers may contain one. That the constant 1 is best follows, for a stable balance, from the 1999 paper. Recovery from *small* disturbances is immediate from a textbook fact on polynomials. |
| Stable balance together with a slower cycle, every n from 4 on (Theorems 4 to 6) | **Known in part.** The 1996 paper mentions simulations with several long-run behaviours, and the 1999 paper has the three-worker form of the cycle, where the balance is not stable. The family, the proof and the limit of the output were not found. |
| Small departures from increasing speeds (Theorem 9) | Only the explicit inequality is offered. That sufficiently small departures from strictly increasing speeds are harmless follows from the 1996 paper by continuity and compactness, and lines of three workers in other orders are in the 1999 paper. |
| Equal speeds, common factor (Section 5c) | **Known**, see above. |
| Four workers (Theorems 10, 11) | No partial or full answer found. The 2026 paper calls four workers open. |
| Fastest last worker, stable, still trapped (Theorem 12) | **Known in part:** the 1999 remark above. An example that also passes the root test was not found. |
| Second family of cycles (Theorem 13); only the first worker out of order (Theorem 14) | **Not searched.** |

## Nearby work, seen as an abstract only

T. Wallner, D. Krupke, A. Schmidt and S. P. Fekete, *Pass the Bucket: Efficient, Robust, Local Load Balancing for Teams of Heterogeneous Robots* (IROS 2026, [doi:10.1109/iros61738.2026.11777462](https://doi.org/10.1109/iros61738.2026.11777462), [arXiv:2608.27085](https://arxiv.org/abs/2608.27085)). Robots sense only their neighbours and pass loads along, and an added rule removes unwanted behaviour. By the abstract this is a different model.

## Not opened and not searched

**Not read:**

* A. Bratcu, J. M. Henrioud and V. Minzu, *A look at self-balancing manufacturing lines through theory of hybrid dynamical systems* (2001), [doi:10.1109/isatp.2001.929059](https://doi.org/10.1109/isatp.2001.929059). Abstract only: "A sufficient condition to reach the stationary periodical behavior is proved." **This is the most important one to open.**
* A. I. Bratcu and A. Dolgui, *Some new results on the analysis and simulation of bucket brigades (self-balancing production lines)* (online 2008), [doi:10.1080/00207540802426128](https://doi.org/10.1080/00207540802426128). Abstract only; it speaks of a sufficient condition for a finite walk-back speed.
* L. A. Bunimovich, *Dynamical systems and operations research: a basic model* (2001), [doi:10.3934/dcdsb.2001.1.209](https://doi.org/10.3934/dcdsb.2001.1.209). Title only.
* D. Hirotani, Myreshka, K. Morikawa and K. Takahashi, *Analysis and design of self-balancing production line* (2006), [doi:10.1016/j.cie.2005.06.008](https://doi.org/10.1016/j.cie.2005.06.008). Title only.
* A 1995 working paper by Bartholdi, Bunimovich and Eisenstein on two and three workers, cited in the 1996 paper. We did not find it. It may contain the algebra that the 1999 paper leaves out.

**GitHub:** code search on 24 December 2026 for "2604.17127" (the 2026 paper) only, judged by file names: ten files, of which we saw the first eight, two arXiv feed lists and six unrelated data files. We did not search by topic.

**Not searched:** all works that cite the 1996 and 1999 papers (most were judged by title only, the older ones partly not listed); works that cite the 2026 paper, except by its identifier in DataCite. If you know an earlier proof of any of this, please tell us and we will correct the page.
