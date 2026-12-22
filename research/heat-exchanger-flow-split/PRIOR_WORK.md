# Prior work and credit

Checked 22 December 2026. **The correct condition for up to three exchangers was already public.** We found no earlier proof for any number of exchangers, and no earlier counterexample to the conjecture. Not finding one is not proof that none exists, and we make no priority claim. We compared the quotations and formulas below with open copies of the documents.

## The source

**Johannes Jäschke and Sigurd Skogestad**, *Optimal operation of heat exchanger networks with stream split: Only temperature measurements are required*, *Computers & Chemical Engineering* 70 (2014), 35–49, [doi:10.1016/j.compchemeng.2014.03.020](https://doi.org/10.1016/j.compchemeng.2014.03.020), [open copy](https://skoge.folk.ntnu.no/publications/2014/jaschke-hen-paper-cce-morari-issue/impress.pdf).

* The rule, with proofs for one and two exchangers (Theorems 2 and 3, Appendix A). These cases are right.
* The conjecture for four or more (p. 39), and the general formula "From the recurring pattern" (A.4).
* The first line of (A.12), p. 47. It is the correct third term. It is the coefficient of the third price, so it already shows that prices do not enter the inner sum at that stage.
* Appendix B, four exchangers against one. The authors report the splits 0.7141 (optimum) and 0.7152 (rule) and say that "the end temperatures are not exactly the same". They give as reasons "the flatness of the optimum and numerical round-off errors". Their remark on flatness is right: the loss is a few parts per million.

## Three exchangers, already correct

* **Johannes Jäschke and Sigurd Skogestad**, *Parallel Heat Exchanger Control*, international patent application [WO 2013/164472 A1](https://patents.google.com/patent/WO2013164472A1/en), published 7 November 2013. Page 15 prints a closed formula for three exchangers "when no weighting is required". It equals our corrected sum identically. Lower on the page, for "any number of series heat exchangers", is the recursion with only the previous term. It gives a different value at three exchangers. We found no place where this is noted.
* **Stian Aaltvedt**, *Optimal Operation of Parallel Systems*, specialization project, NTNU, December 2012, [PDF](https://skoge.folk.ntnu.no/diplom/prosjekt12/aaltvedt/Specialization_project_fall2011_SAaltvedt.pdf#page=102). The program on printed p. 95 uses the same correct formula. Equation (4.15) in the text differs from it, it seems by misprints.

## Small differences reported before

* **Stian Aaltvedt**, *Optimal Operation of Parallel Heat Exchanger Networks*, master thesis, NTNU, June 2013, [Table 6.3](https://skoge.folk.ntnu.no/diplom/diplom13/aaltvedt/masteroppgave_merged_1.pdf#page=41). Four against one: split 64.15% (optimum) and 70.66% (rule), with end temperatures 207.87 and 207.84. The text says that this "can imply that the optimum is very flat". An appendix has six against one. The thesis uses the general recursion with prices inside it, and another driving force. **We could not reproduce the two splits from the tabulated data and do not use them as evidence.**
* **Daniela Pakšiová**, *Optimal Control of Processes in Chemical Technology*, diploma thesis, Slovak University of Technology in Bratislava, 2015, [Table 5.6](https://www.uiam.sk/assets/fileAccess.php?id=1597&type=1#page=44). Four membrane units against two: 0.7530 and 0.8232. The text names a flat optimum or the arithmetic mean as possible reasons.

## What is added here, as far as we found

| Part | Known before | Added here |
|---|---|---|
| Correct condition | One and two exchangers. Three with equal prices, and the third coefficient | The recursion for any number and any prices, with proof |
| The conjecture | Small numerical differences, put down to flatness and round-off | An exact counterexample, and equal branch lengths from three on |
| The printed general rule | The patent application prints both formulas on one page, without comment | Where it departs, and that its terms are too large from the third on |

## Limits of the search

We looked at citing papers, at the authors' publication lists, at theses from NTNU, and at public collections of preprints and claimed solutions. No correction or erratum turned up. **Not checked:**

* GitHub.
* The full texts of three papers by Karthika Mohanan and Sujit Jogwar, the closest later work we know of: [IFAC-PapersOnLine 55 (2022)](https://doi.org/10.1016/j.ifacol.2022.11.311), [AIChE Journal 68 (2022)](https://doi.org/10.1002/aic.17716) and [Industrial & Engineering Chemistry Research 62 (2023)](https://doi.org/10.1021/acs.iecr.3c00776). We had only abstracts and citation contexts. They may contain a correction.
* The full texts of [Çoşgun and others (2021)](https://doi.org/10.1016/B978-0-323-88506-5.50195-9), of [Trafczyński, Markowski and Urbaniec (2019)](https://doi.org/10.1016/j.rser.2019.05.046), and of a 2021 paper on [sliding-mode control of parallel exchangers](https://doi.org/10.33103/uot.ijccce.21.2.6).
* A 2014 NTNU report by Witzøe on refinery exchanger networks, which is not online.
* Some citing papers. One index counts 43, another shows only 38, and we could not open the longer list.
* Search reports, amendments and national versions of the patent application.
