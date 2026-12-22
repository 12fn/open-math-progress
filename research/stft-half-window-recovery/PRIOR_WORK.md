# Prior work and credit

This is a short version of a search made on 22 December 2026 by AI agents, in two rounds. No human expert has checked it. GitHub was searched only once, by topic, in its code search. It showed nothing related.

## What was already known

**Jaganathan, Eldar and Hassibi**, *STFT Phase Retrieval: Uniqueness Guarantees and Recovery Algorithms* ([arXiv:1508.02820v3](https://arxiv.org/abs/1508.02820), [doi:10.1109/JSTSP.2016.2549507](https://doi.org/10.1109/JSTSP.2016.2549507)), are the source of the method STliFT, of the conjecture, and of the two cases that are proved: the first $`\lfloor L/2\rfloor+1`$ entries known (Theorem IV.1), and hop one (Theorem IV.2). They report simulations at $`N=32`$ and name a proof of the conjecture as future work. Kishore Jaganathan's [thesis](https://thesis.caltech.edu/9814/1/Kishore_Jaganathan_2016_Thesis.pdf) (Caltech, 2016) repeats it as Conjecture 5.4.1. The authors' [overview](https://arxiv.org/abs/1510.07713) says that the guarantees "only partially explain the excellent empirical performance of STliFT".

**Dennis L. Sun and Julius O. Smith III**, *Estimating a Signal from a Magnitude Spectrogram via Convex Optimization* ([arXiv:1209.2076](https://arxiv.org/abs/1209.2076), 133rd AES Convention, 2012), proposed this kind of semidefinite program for spectrograms, and **already reported that it fails at large hops**. They write: "Recovery is a problem for both algorithms when the hop size is large". In their Table 1, with 20 random signals and at the largest hop for each window, the success rate is 50 to 65 percent at length 16, and 15 to 60 percent at length 32. At all smaller hops shown it is 100 percent.
* Their windows are Hann windows of odd length. If the end points are zero, as the hops suggest, the nonzero part has length $`2L-1`$, one short of what the conjecture asks. This is our inference. The paper does not say it.
* These are numerical failures. The paper has no exact second solution and no open set.

**Tamir Bendory, Robert Beinert and Yonina C. Eldar**, *Fourier Phase Retrieval: Uniqueness and Algorithms* ([arXiv:1705.09590](https://arxiv.org/abs/1705.09590)), restate the theorem with known entries (Theorem 4.2). About the general case they write: "it seems that for $`W\ge2L`$" the program recovers the true matrix "exactly without any prior knowledge on the entries" of the signal. Their Figure 4.2 shows this for $`N=40`$, an all-ones window and 100 Gaussian signals per setting.

**VESPER-QUORUM** by Maciej Nowicki and an AI co-author ([doi:10.5281/zenodo.23124549](https://doi.org/10.5281/zenodo.23124549), 3 October 2026) treats a family of cyclic systems with complete data. According to its description, for an abstract mask in dimension seven the signal is unique, but the positive semidefinite solution is not. It is not shown there that one window can produce this mask. **So the idea that a positive semidefinite competitor can exist although the signal is unique is not new.** We read the description only. It does not mention zero-padded windows, larger hops or this conjecture.

**Horstmeyer, Chen, Ou, Ames, Tropp and Yang**, *Solving ptychography with a convex relaxation* ([doi:10.1088/1367-2630/17/5/053044](https://doi.org/10.1088/1367-2630/17/5/053044), [arXiv:1412.1209](https://arxiv.org/abs/1412.1209), 2015), report for a noisy microscopy setup that the reconstruction "effectively fails" when the overlap drops below about 60 percent. This too is numerical.

**The first example.** The signal and the integer matrix of Theorem 1, and the idea to use a ball around it, came from an earlier AI search for this project.

## Related work on other questions

* An anonymous deposit, [*Symmetric cyclic ptychography: exact ambiguities and one-intensity repair*](https://doi.org/10.5281/zenodo.23941966) (4 November 2026), describes positive semidefinite competitors for a full cyclic scan with hop one, and mentions parity for three-site probes. Only the description was read.
* [Melnyk, Filbir and Krahmer](https://doi.org/10.1109/SampTA45681.2019.9030967) (2019) announce an algorithm with recovery guarantees for any fixed shift length. Only the abstract was seen.
* Hop one: [Bendory and Eldar](https://arxiv.org/abs/1510.00920). Nonconvex recovery for larger hops: [Bendory, Eldar and Boumal](https://arxiv.org/abs/1607.08218).
* Other algorithms or uniqueness of the signal: [Pfander and Salanevich](https://arxiv.org/abs/1611.02540), [Iwen, Preskitt, Saab and Viswanathan](https://arxiv.org/abs/1612.01182), [Preskitt and Saab](https://arxiv.org/abs/1910.03027), [Bendory, Edidin and Eldar](https://arxiv.org/abs/1808.07414), [Bojarovska and Flinth](https://arxiv.org/abs/1503.05800).
* Convex programs for other data: [Huang and Li](https://arxiv.org/abs/2608.02450) for random masks, [Jaming and Rathmair](https://arxiv.org/abs/2310.11214) for continuous signals with a Gaussian window, [Pinilla](https://arxiv.org/abs/2612.33739) for optical gating. [Fu, Li, Zheng and Qiao](https://doi.org/10.1109/TIM.2023.3317376) weight the program against outliers. Of the last one only the abstract was seen.
* A [survey of open problems in phase retrieval](https://arxiv.org/abs/2505.15351) (2025).

## Limits of the search

* On GitHub there was only the one search named above.
* The journal text of the source was not available to us. Quotations were compared with arXiv version 3.
* Lists of citing works from Semantic Scholar (120) and OpenCitations (90) were screened, about 65 papers in full text. OpenAlex reports 121 citing works but refused to list them. One tracker of solved problems (MathDB) refused access, and MathOverflow could be searched only in part.
* [Hop two](every-hop.md#hop-two-the-answer-depends-on-whether-n-is-even-or-odd) had a separate search on 22 December, without GitHub and Stack Exchange. It found nothing earlier. The rates and the other hops were not searched for separately.
* **We do not claim to be first.**
