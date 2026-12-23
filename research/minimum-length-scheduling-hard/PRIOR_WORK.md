# Prior work and credit

Checked 23 December 2026. We found no earlier proof of Conjecture 1. Not finding one is not proof that none exists, and we make no priority claim. **Whether the reduction is already known in scheduling theory is unclear.**

## The source

**Muhammad Shahid Iqbal, Yalcin Sadi and Sinem Coleri**, *Minimum Length Scheduling for Full Duplex Time-Critical Wireless Powered Communication Networks*, *IEEE Transactions on Wireless Communications* 19(9) (2020), 5993–6006, [doi:10.1109/twc.2020.2999130](https://doi.org/10.1109/twc.2020.2999130), [arXiv:2002.00586](https://arxiv.org/abs/2002.00586). We read the arXiv version, not the journal version. Conjecture 1 is on p. 8. The authors support it by a comparison with a scheduling problem in which jobs get shorter by learning. That argument assumes "a sufficiently large Pmax value", a case we do not cover.

## The same group

* *Minimum Length Scheduling for Discrete-Rate Full-Duplex Wireless Powered Communication Networks*, *IEEE Transactions on Wireless Communications* 21(1) (2022), 135–148, [doi:10.1109/twc.2021.3094138](https://doi.org/10.1109/twc.2021.3094138), [arXiv:2002.05525](https://arxiv.org/abs/2002.05525). Theorem 1: the version with discrete data rates is NP-hard. The proof uses two rates and starts from a scheduling problem in which each job gets shorter after a common date. It does not treat continuous rates and does not claim strong hardness.
* *Optimal On-Off Transmission Schemes for Full Duplex Wireless Powered Communication Networks*, [arXiv:1910.13239](https://arxiv.org/abs/1910.13239). If users can only send at constant power or stay silent, there is a polynomial-time optimal algorithm. This does not contradict our theorem, because our construction needs users that send with less power in longer slots.

## The hard problems we start from

* Eugene L. Lawler, *A "pseudopolynomial" algorithm for sequencing jobs to minimize total tardiness*, *Annals of Discrete Mathematics* 1 (1977), 331–342, [doi:10.1016/s0167-5060(08)70742-8](https://doi.org/10.1016/s0167-5060%2808%2970742-8), and Jan Karel Lenstra, Alexander H. G. Rinnooy Kan and Peter Brucker, *Complexity of machine scheduling problems*, the same volume, 343–362, [doi:10.1016/s0167-5060(08)70743-x](https://doi.org/10.1016/s0167-5060%2808%2970743-x): weighted tardiness is strongly NP-hard. We did not open these papers, so Lemma 0 of [proof.md](proof.md) gives a complete proof.
* Jianzhong Du and Joseph Y.-T. Leung, *Minimizing Total Tardiness on One Machine is NP-Hard*, *Mathematics of Operations Research* 15(3) (1990), 483–495, [doi:10.1287/moor.15.3.483](https://doi.org/10.1287/moor.15.3.483). We use the statement in the title for one sentence of the theorem (reading 1 with equal harvesting rates). We did not open the paper.
* 3-PARTITION is a standard strongly NP-complete problem.

## Scheduling papers that may contain a similar reduction

With power and data rate as here, a slot gets shorter the later it starts, up to a date that depends on the user. That is close to known models of jobs with decreasing processing times. **We have not read these papers:**

* T. C. E. Cheng and Q. Ding, *The time dependent machine makespan problem is strongly NP-complete*, *Computers & Operations Research* 26(8) (1999), 749–754, [doi:10.1016/s0305-0548(98)00093-8](https://doi.org/10.1016/s0305-0548%2898%2900093-8).
* T. C. E. Cheng, Q. Ding, M. Y. Kovalyov, A. Bachman and A. Janiak, *Naval Research Logistics* 50(6) (2003), 531–554, [doi:10.1002/nav.10073](https://doi.org/10.1002/nav.10073), on jobs with piecewise linear decreasing processing times (abstract only).
* A. Kononov, *Operations Research Proceedings* (1997), 208–212, [doi:10.1007/978-3-642-60744-8_38](https://doi.org/10.1007/978-3-642-60744-8_38).
* M. Ji and T. C. E. Cheng, *Information Processing Letters* 102(2–3) (2007), 41–47, [doi:10.1016/j.ipl.2006.11.014](https://doi.org/10.1016/j.ipl.2006.11.014).
* R. Rudek, *Optimization Letters* 6(5) (2012), 1021–1025, [doi:10.1007/s11590-011-0330-2](https://doi.org/10.1007/s11590-011-0330-2).
* M.-Z. Wang and J.-B. Wang, *Computers & Operations Research* 39(3) (2012), 659–663, [doi:10.1016/j.cor.2011.05.001](https://doi.org/10.1016/j.cor.2011.05.001).
* S. Gawiejnowicz, a review, *Journal of Scheduling* 23(1) (2020), 3–47, [doi:10.1007/s10951-019-00630-w](https://doi.org/10.1007/s10951-019-00630-w).
* A paper of 1998 by W. Kubiak and S. van de Velde on deteriorating jobs, for which we did not confirm the details.

## Not opened, not searched

* The audit used DataCite, Crossref, OpenCitations, Europe PMC and several public lists of open and solved problems. Of about 23 works that cite the source, most were seen by title only.
* On 23 December 2026 the supervising session searched code and issues on GitHub by arXiv number and by topic, and found no competing claim.
* Not searched: Google Scholar, Semantic Scholar, OpenAlex, zbMATH, MathSciNet, MathOverflow, Stack Exchange, arXiv full text, theses, and the authors' home pages.
