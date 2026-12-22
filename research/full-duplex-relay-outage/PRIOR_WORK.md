# Prior work and credit

Checked 22 December 2026. We found no earlier proof or counterexample for this conjecture. Not finding one is not proof that none exists, and we make no priority claim.

## The source, and which copy was read

Qiang Wang, Yue Dong, Xiaodong Xu and Xiaofeng Tao, [*Outage Probability of Full-Duplex AF Relaying With Processing Delay and Residual Self-Interference*](https://doi.org/10.1109/LCOMM.2015.2411596), *IEEE Communications Letters* 19, no. 5 (2015), 783–786.

* **The conjecture was read from the full text that the authors uploaded to ResearchGate**, on 22 December 2026. It is on p. 785, in §III-C, directly after equation (18). The AI that wrote the proof read this copy, and a separate AI literature check read pp. 784–786 of the same copy. The page numbers are those of the journal.
* We did not compare that copy with the publisher's version on IEEE Xplore. We found no arXiv version.
* The AI referee could not open the paper (the site refused access), and neither could the AI session that prepared this page. So the referee's check covers the mathematics for the objective as we report it, not our reading of the paper.
* The authors give numerical observations as the reason for the conjecture and use it to justify bisection. According to the literature check, their Fig. 3 varies the total power. Nobody checked whether our examples lie inside the range of settings that the paper plots.
* We found no correction, proof or counterexample published later.

## The two-antenna precedent

Let the squared gain $`C`$ of the first link tend to infinity and let both final links have the same mean gain. The relay problem then becomes the problem of sharing power between two transmit antennas with one receiving antenna. This is called multiple-input single-output (MISO).

* Eduard Jorswieck and Holger Boche, [*Outage probability in multiple antenna systems*](https://doi.org/10.1002/ett.1135), *European Transactions on Telecommunications* 18, no. 3 (2007), 217–233, study the local extrema of this outage probability in §3.1, especially (23).
* Emmanuel Abbe, Shao-Lun Huang and Emre Telatar, [*Proof of the outage probability conjecture for MISO channels*](https://arxiv.org/abs/1103.5478) (2011), compute on p. 5, after (16), the second derivative at equal shares. For two antennas its sign shows that equal sharing is a strict local maximum of the outage when the normalized threshold is above $`\frac32`$.

So outage that is worse in the middle than at both ends was known for two antennas. A strict inequality at three interior shares carries over to a finite gain $`C`$, which gives a short disproof of the relay conjecture. Our main example, with $`T=2`$, is of this kind. We found no text that makes this step. The precedent also gives high target outages in Theorem 1, above about 71.5%. It does not cover low outage or three shares close to one.

## The safe range

* **The case** $`C\le T`$ is an immediate corollary of the paper. Its formula (14) and the second branch of (17) give the condition for success, and every term changes in the right direction as the share grows.
* **The case** $`C>T`$. We found no matching condition elsewhere.

## Related work on other questions

* Fu-Qiao Tang, Meng-Lin Ku and Fan-Shuo Tseng, [*On Outage Probability for Exploiting Residual Self-Interference in Full-Duplex Amplify-and-Forward Relay Networks*](https://doi.org/10.1109/VTCFall.2019.8890979) (2019), optimize a different objective, in which the residual interference is used as signal. Only the abstract was available.
* Ba Cao Nguyen, Xuan Nam Tran, Dinh Tan Tran and Le The Dung, [*Full-duplex amplify-and-forward relay system with direct link: Performance analysis and optimization*](https://doi.org/10.1016/j.phycom.2019.100888), *Physical Communication* 37 (2019), 100888, hold the source power fixed and vary the relay power. The two powers do not share a fixed total.
* Zheng Shi, Shaodan Ma, Fen Hou and Kam-Weng Tam, [*Analysis on Full Duplex Amplify-and-Forward Relay Networks under Nakagami Fading Channels*](https://doi.org/10.1109/GLOCOM.2015.7417443) (2015), study the two powers separately under another fading model.
* Shuai Li and coauthors, [*Full-duplex Amplify-and-Forward Relaying: Power and Location Optimization*](https://arxiv.org/abs/1703.07088) (2017), leave out the direct link and optimize the error rate.
* Yi Liu, Xiaowei Xu, Ying Ma and Hailin Zhang, [*Power allocation under global and individual power constraints for full-duplex relay networks*](https://doi.org/10.1049/iet-com.2017.0476), *IET Communications* 12 (2018), 317–325, study capacity.
* Fatima Ezzahra Airod, Houda Chafnaji and Ahmed Tamtaoui, [*Performance analysis for amplify and forward full-duplex relaying with direct link over Nakagami-m fading channel*](https://doi.org/10.1109/WINCOM.2017.8238163) (2017), and Ibrahim Altunbas, Asil Koc and Abbas Yongacoglu, [*Outage probability of full-duplex fixed-gain AF relaying in Rayleigh fading channels*](https://doi.org/10.1109/WD.2016.7461444) (2016), analyze other relay models. We found no statement there about the shape of (18).

## How this work came about

An earlier AI literature search for this project picked out the conjecture and already contained the unequal-gains example with numerical bounds and the rewriting as one inequality. The AI that wrote the proof verified that example, found low-outage example A and proved the general theorems. The AI referee suggested the equal-gains example and low-outage example B, and wrote the results in [gap-bound.md](gap-bound.md).

## Limits of the search

* The literature check looked at 45 papers that cite the letter, mostly by title and abstract. OpenAlex counts 47, and two could not be identified.
* Several services refused or limited requests, among them OpenAlex's list of citing papers and GitHub's global search.
* We also searched Crossref, arXiv, Semantic Scholar, OpenCitations, Zenodo, DataCite, MathOverflow, OEIS, the authors' publication lists and several public collections of AI-produced mathematics, for the title, the DOI and the main terms.
* The relevant part of the paper by Jorswieck and Boche was read in a copy found online, not in the journal.
* Work that is not indexed, or that uses other names, would be missed.
