# Prior work and credit

We found no earlier statement of the gain for three or more sites, of the two-site case, of the upper bounds, or of the results on which bonds can gain (Theorems 10 to 14 and Proposition 16 of [proof.md](proof.md)), as of 24 December 2026. Theorem 15, on one store and on one common rhythm, is partly known, and we do not call it new. This says what a limited search found. It is not a claim that nothing exists. For the result on varying only the entry or only the exit, several papers that could contain it were not readable for us.

"Abstract only" and "title only" mean exactly that.

## The question

* **R. Massas and M. Margaliot**, *On the Cost of Entrainment in Protein Translation* (2026), [arXiv 2607.25435](https://arxiv.org/abs/2607.25435). They prove that periodic rates never raise the mean output of the ribosome flow model, in every dimension. They ask "which nonlinear transport systems exhibit an analogous no-GOE property?" They name the exclusion process as background and do not single it out. With $`n=1`$ their theorem covers our case of one site; it is stated for continuous rates, and the step to piecewise constant rates is a routine limit. (Main theorem, introduction and conclusion read, not every proof.)
* **R. Ofir, T. Kriecherbauer, L. Grüne and M. Margaliot**, *On the gain of entrainment in the n-dimensional ribosome flow model*, *J. R. Soc. Interface* 20(199) (2023), 20220763, [doi:10.1098/rsif.2022.0763](https://doi.org/10.1098/rsif.2022.0763), [arXiv 2210.10404](https://arxiv.org/abs/2210.10404). They ruled out a gain in several cases of that model. (Abstract only.)

## Closest work

* **Hui Zhou**, *Gain of Entrainment in Ribosome Flow Models with Nonlinear Steric Hindrance: Global Rigidity and Dimension-Induced Gain* (2026), [arXiv 2610.10602](https://arxiv.org/abs/2610.10602). A deterministic flow model with a modified exclusion factor. For an explicit factor, chains with one and two sites have no positive second-order gain, and a chain with three sites has one. So the pattern "none, none, gain" is already there, for another model. (Abstract, introduction and discussion read.)
* **R. Katz, T. Kriecherbauer, L. Grüne and M. Margaliot**, *On the Gain of Entrainment in a Class of Weakly Contractive Bilinear Control Systems*, *SIAM J. Control Optim.* 62(5) (2024), 2723–2749, [doi:10.1137/23m1585714](https://doi.org/10.1137/23m1585714), [arXiv 2307.03568](https://arxiv.org/abs/2307.03568). Corollary 11: for periodic master equations with irreducible rates, the gain around constant rates vanishes to first order in the size of the modulation. This contains the first-order part of our result 8. Their example with a positive gain is not a master equation. (Main parts of version 1 read.)
* **M. Margaliot, L. Grüne and T. Kriecherbauer**, *Entrainment in the master equation*, *R. Soc. Open Sci.* 5(4) (2018), 172157, [doi:10.1098/rsos.172157](https://doi.org/10.1098/rsos.172157). Master equations with periodic rates settle into a periodic state. (Abstract only.)
* **H. Ito and K. Nishinari**, *Phys. Rev. E* 89(4) (2014), 042813, [doi:10.1103/PhysRevE.89.042813](https://doi.org/10.1103/PhysRevE.89.042813), [arXiv 1403.3496](https://arxiv.org/abs/1403.3496). An exclusion process whose last site has a time-dependent rate. At the same average rate the flow changes, and they report a reduction. This agrees with our result 4. (Relevant parts read.)

## Varying only the entry or only the exit

* **S. Dughmi, T. Roughgarden and Q. Yan**, *From Convex Optimization to Randomized Mechanisms: Toward Optimal Combinatorial Auctions*, STOC 2011, 149–158, [doi:10.1145/1993636.1993657](https://doi.org/10.1145/1993636.1993657), [arXiv 1103.0040](https://arxiv.org/abs/1103.0040); journal version *J. ACM* 63(4) (2016), 1–33, [doi:10.1145/2908735](https://doi.org/10.1145/2908735). Claims 4.5 and 4.6: a matroid rank function has a concave expectation when each element $`j`$ is present independently with probability $`1-e^{-x_j}`$. This step carries our proof of Theorem 4, and we do not count it as ours. (These sections of the arXiv version read; journal version not opened.)
* **J. H. Mason**, *On a Class of Matroids Arising From Paths in Graphs*, *Proc. London Math. Soc.* s3-25(1) (1972), 55–74, [doi:10.1112/plms/s3-25.1.55](https://doi.org/10.1112/plms/s3-25.1.55). Gammoids, a standard fact that we use. (Not opened.)
* **A. Svoronos and L. Green**, *A convexity result for single-server exponential loss systems with non-stationary arrivals*, *J. Appl. Probab.* 25(1) (1988), 224–227, [doi:10.1017/s0021900200040808](https://doi.org/10.1017/s0021900200040808), and **C.-S. Chang, X. L. Chao and M. Pinedo**, *Monotonicity results for queues with doubly stochastic Poisson arrivals: Ross's conjecture*, *Adv. Appl. Probab.* 23(1) (1991), 210–228, [doi:10.2307/1427518](https://doi.org/10.2307/1427518). Both contain the case of one site with a varying entry rate. The second also treats lines, but with unlimited room between the stations. (Abstracts only.)
* **D. P. Heyman**, *On Ross's conjectures about queues with non-stationary Poisson arrivals*, *J. Appl. Probab.* 19(1) (1982), 245–249, [doi:10.1017/s0021900200028485](https://doi.org/10.1017/s0021900200028485). It reports a counterexample to Ross's conjecture for a finite waiting room. Ross's conjecture says that steadier arrivals give shorter delays. Theorem 4 says that the steadiest entry stream is best in one model with finite room, so a comparison is needed. We could not see which model Heyman uses, and have not compared the two in detail. (Abstract only.)
* **The conjecture and early proofs:** S. M. Ross, *J. Appl. Probab.* 15(3) (1978), 602–609, [doi:10.1017/s0021900200045964](https://doi.org/10.1017/s0021900200045964); S. Fond and S. M. Ross, *Naval Res. Logist. Quart.* 25(3) (1978), 483–488, [doi:10.1002/nav.3800250310](https://doi.org/10.1002/nav.3800250310); T. Rolski, *Adv. Appl. Probab.* 13(3) (1981), 603–618, [doi:10.2307/1426787](https://doi.org/10.2307/1426787). (Abstracts only.)
* **Concavity in another variable, for lines with finite buffers:** V. Anantharam and P. Tsoucas, *Adv. Appl. Probab.* 22(3) (1990), 761–763, [doi:10.1017/s0001867800020012](https://doi.org/10.1017/s0001867800020012), and L. E. Meester and J. G. Shanthikumar, same volume, 764–767, [doi:10.2307/1427472](https://doi.org/10.2307/1427472). They vary the buffer sizes. (Abstracts only.)

## One store with both rates varying, and one common rhythm

This is about Theorem 15 of [proof.md](proof.md). In queueing language, part (a) is a queue with one server and room for $`C`$ customers, whose arrival and service rates both vary periodically.

* **One place, $`C=1`$, is known.** It is the one-site case of the theorem of Massas and Margaliot, quoted above. Fond and Ross (1978, quoted above) had proved an earlier form: the arrival and service rates alternate at random between two pairs of values, and the fraction of lost customers falls as the switching gets faster. (Abstract only.)
* **Related work on one place in a random environment:** S.-C. Niu, *Oper. Res.* 28(3) (1980), 584–593, [doi:10.1287/opre.28.3.584](https://doi.org/10.1287/opre.28.3.584); C. Du and M. Pinedo, *Probab. Engrg. Inform. Sci.* 9(2) (1995), 193–199, [doi:10.1017/s0269964800003788](https://doi.org/10.1017/s0269964800003788); X. Chao and L. Dai, *J. Appl. Probab.* 32(4) (1995), 1112–1117, [doi:10.1017/s0021900200103584](https://doi.org/10.1017/s0021900200103584). (Abstracts only.)
* **Any number of places, constant service:** Chang, Chao and Pinedo (1991, quoted above) compared the losses in a single-server queue with a finite buffer when one arrival stream is more regular than the other. Our statement for a queue with varying service is close to theirs. From the abstract we cannot tell whether a periodic rate against a constant one is covered. If it is, part (a) follows by a change of clock. (Abstract only.)
* **Heyman** (1982, quoted above) gave a counterexample to a conjecture of Ross on losses with a finite waiting room. We have not been able to compare the example with our setting. (Abstract only.)
* **Part (b)** is a corollary of Theorem 4 by a change of clock, which is a standard device. It has the same open points as Theorem 4.
* **Could not be read, and could contain more:** Heyman (1982) and Chang, Chao and Pinedo (1991) beyond the abstracts; L. Dai and X. Chao, *Comparing single-server loss systems in random environment*, *IEEE Trans. Automat. Control* 41(7) (1996), 1079–1083, [doi:10.1109/9.508920](https://doi.org/10.1109/9.508920); and the two papers of Yamazaki and Sakasegawa on servers that change their speed, named in the next section.

## Reversing the schedule in time

* **E. J. Muth**, *Management Sci.* 25(2) (1979), 152, [doi:10.1287/mnsc.25.2.152](https://doi.org/10.1287/mnsc.25.2.152). With given service times, the total time of a production line does not change if the order of the stations and the order of the items are both reversed. Section 9 of [proof.md](proof.md) uses the same idea. (Abstract only.)
* **Extensions:** G. Yamazaki, T. Kawashima and H. Sakasegawa, *Management Sci.* 31(1) (1985), 78, [doi:10.1287/mnsc.31.1.78](https://doi.org/10.1287/mnsc.31.1.78); B. Melamed, *Management Sci.* 32(12) (1986), 1648, [doi:10.1287/mnsc.32.12.1648](https://doi.org/10.1287/mnsc.32.12.1648); Y. Dallery, Z. Liu and D. Towsley (1994), [doi:10.1145/185675.185776](https://doi.org/10.1145/185675.185776). (Abstracts only.)
* **Not opened, and could contain the statement for varying rates:** Yamazaki and Sakasegawa, *Some Properties of Throughput in a Queueing Network with Changing-Speed Servers and Blocking* (1999), [doi:10.1007/978-1-4615-5191-1_18](https://doi.org/10.1007/978-1-4615-5191-1_18), and a note of 1996, [doi:10.1109/icsmc.1996.561473](https://doi.org/10.1109/icsmc.1996.561473). (Titles only.)

## Which bonds can gain, and equal averages

We found no work that asks which bonds of this process can gain from timing. The nearest works are those of Massas and Margaliot, of Zhou, and of Katz and co-authors, quoted above. The last contains the first-order statement; Theorems 10, 13 and 14 concern the second order.

* **Storage functions.** The bound for three sites (Theorem 11) uses a storage function, a tool from optimal control: D. Angeli, R. Amrit and J. B. Rawlings, *On Average Performance and Stability of Economic Model Predictive Control*, *IEEE Trans. Automat. Control* 57(7) (2012), 1615–1626, [doi:10.1109/tac.2011.2179349](https://doi.org/10.1109/tac.2011.2179349). (Title only.)
* **Polynomial bounds on time averages, with computer assistance:** I. Tobasco, D. Goluskin and C. R. Doering, *Optimal bounds and extremal trajectories for time averages in nonlinear dynamical systems*, *Phys. Lett. A* 382(6) (2018), 382–386, [doi:10.1016/j.physleta.2017.12.023](https://doi.org/10.1016/j.physleta.2017.12.023), [arXiv 1705.07096](https://arxiv.org/abs/1705.07096); extended to periodically driven systems by C. R. Doering and A. McMillan, *Optimal time averages in non-autonomous nonlinear dynamical systems*, [arXiv 2008.07856](https://arxiv.org/abs/2008.07856). This is the closest match to our method. (Abstracts only.)
* **Even and odd bonds taking turns** is the sublattice-parallel update: N. Rajewsky, L. Santen, A. Schadschneider and M. Schreckenberg, *The Asymmetric Exclusion Process: Comparison of Update Procedures*, *J. Stat. Phys.* 92(1–2) (1998), 151–194, [doi:10.1023/a:1023047703307](https://doi.org/10.1023/a:1023047703307), [arXiv cond-mat/9710316](https://arxiv.org/abs/cond-mat/9710316). They compare it with other update schemes. The abstract does not compare it with averaged rates. (Abstract only.)

## Tools and background

* **B. Derrida, M. R. Evans, V. Hakim and V. Pasquier**, *J. Phys. A* 26(7) (1993), 1493–1517, [doi:10.1088/0305-4470/26/7/011](https://doi.org/10.1088/0305-4470/26/7/011). The steady current at equal rates, used in Theorem 5.
* **Averaging and Magnus expansions** are textbook tools. A. Iserles and S. MacNamara, *Magnus expansions and pseudospectra of Master Equations*, [arXiv 1701.02522](https://arxiv.org/abs/1701.02522), apply them to master equations, with a small exclusion process as an example. (Abstract only.)
* **Exclusion processes driven at the boundary:** V. Popkov, M. Salerno and G. M. Schütz, *Phys. Rev. E* 78 (2008), 011122, [arXiv 0811.1928](https://arxiv.org/abs/0811.1928) (abstract only); U. Basu, D. Chaudhuri and P. K. Mohanty, *Phys. Rev. E* 83 (2011), 031115, [arXiv 1012.1520](https://arxiv.org/abs/1012.1520) (abstract and the passages on the current). They do not compare the current with the one at averaged rates, as far as we read.
* The attractive coupling of exclusion processes is well known.

## Known before, and added here

| Part | Known before | Added here, as far as we found |
|---|---|---|
| Gain with three sites | The same pattern in a modified averaged model (Zhou) | A certified example for the exclusion process |
| Gain for every length | Nothing found | One schedule with a lower bound for all lengths |
| No gain, one site | Known | The wording only |
| No gain, two sites | Nothing found | A proof |
| Entry only or exit only | One site; the step from matroid rank to concavity | That entries form a matroid rank, and the result for every length. We have not found this for lines with blocking |
| Entry and exit together | Nothing found | A certified example |
| Upper bounds | Nothing found | $`4/3`$, 4 and $`8/5`$, not claimed sharp |
| Fast rhythms | The method | The first correction to this current vanishes |
| Small rhythms | No first-order gain (Katz and others); positive second-order gains in a modified averaged model (Zhou) | An exact positive coefficient for the exclusion process |
| Entry and third hop, every length (section 8 of [proof.md](proof.md)) | Nothing found | The example |
| Reversing the schedule (section 9) | The idea of reversing paths, for service laws that do not change in time | The wording for periodic rates. We have not found it elsewhere, but do not claim it as new |
| Every pair of bonds (Theorem 10) | No first-order gain (Katz and others) | For every length from three on and every pair, a gain from small variations around suitable, in general unequal, rates |
| Three sites, bound in the averages (Theorem 11) | The method: storage functions and polynomial certificates | The bound, computer-assisted |
| One inner bond alone (Theorems 12 and 13) | The method; nothing found on the result | No gain at some fixed rates; a loss for small variations up to four sites; computer-assisted |
| Small variations around equal rates (Theorem 14) | Nothing found | A loss for two to five sites, unless all bonds vary by the same function; computer-assisted |
| One store of any capacity (Theorem 15 a) | One place (Massas and Margaliot; Fond and Ross for random switching); close work for constant service (Chang, Chao and Pinedo) | The wording for any capacity with both rates varying. We do not claim it as new |
| One common rhythm behind the entry (Theorem 15 b) | Change of clock; one site | A corollary of Theorem 4. We do not claim it as new |
| Gains for long lines (Proposition 16) | Nothing found | Certified lower bounds, not claimed to be the best |

## Limits of the search

* **GitHub:** not searched yet.
* **Searched:** DataCite by related identifier, author and phrase; citing works in OpenCitations, by title; Europe PMC and Crossref in part; a few public lists of problems treated with AI.
* **For Theorems 10 to 16:** Crossref, OpenCitations, DataCite, Europe PMC and public lists of problems treated with AI, by phrase and by citation. Not done: the citing works of several of the papers above.
* **Not opened, and could contain Theorem 4 for two or more sites:** the full text of Chang, Chao and Pinedo (1991); E. Altman, B. Gaujal and A. Hordijk, *Admission control in stochastic event graphs*, *IEEE Trans. Automat. Control* 45(5) (2000), 854–867, [doi:10.1109/9.855547](https://doi.org/10.1109/9.855547), and their book, *Lecture Notes in Mathematics* 1829 (2003), [doi:10.1007/b93837](https://doi.org/10.1007/b93837); F. Baccelli and Z. Liu, *Comparison properties of stochastic decision free Petri nets*, *IEEE Trans. Automat. Control* 37(12) (1992), 1905–1920, [doi:10.1109/9.182477](https://doi.org/10.1109/9.182477); L. Dai and X. Chao, *IEEE Trans. Automat. Control* 41(7) (1996), 1079–1083, [doi:10.1109/9.508920](https://doi.org/10.1109/9.508920); M. J. Neely and E. Modiano, *Convexity in Queues With General Inputs*, *IEEE Trans. Inform. Theory* 51(2) (2005), 706–714, [doi:10.1109/tit.2004.840859](https://doi.org/10.1109/tit.2004.840859); A. Svoronos and L. Green, *The N-seasons S-servers loss system*, *Naval Res. Logist.* 34(4) (1987), 579–591.
* **Not opened, other:** the full texts of all papers marked "abstract only"; K. Pioch, T. Kriecherbauer, M. Margaliot and L. Grüne, *Model order reduction for the TASEP Master equation*, *IFAC-PapersOnLine* 58(17) (2024), 109–114, [doi:10.1016/j.ifacol.2024.10.122](https://doi.org/10.1016/j.ifacol.2024.10.122); A. Shioura, *Matroid rank functions and discrete concavity*, *Japan J. Ind. Appl. Math.* 29(3) (2012), 535–546, [doi:10.1007/s13160-012-0082-0](https://doi.org/10.1007/s13160-012-0082-0); papers on exclusion processes with traffic lights at the boundary, seen as titles only.
* **Not searched:** Google Scholar, Semantic Scholar, OpenAlex, zbMATH, OEIS, home pages of the authors.
