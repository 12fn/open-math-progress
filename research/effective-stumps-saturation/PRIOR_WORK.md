# Prior work

Checked 22 December 2026. An AI system made this search, and no human expert has checked it.

## What was already known

* **The question.** L. E. Ortiz and J. Belanich, [Some Open Problems in Optimal AdaBoost and Decision Stumps](https://arxiv.org/abs/1505.06999) (2015), Problem 1, asks for bounds on several counts of this kind.
* **Kudriashov** ([Effective decision stumps](https://zenodo.org/records/24130061), November 2026) made the question precise under three conventions. That paper proves the odd ceiling $\binom{2n+1}n-1$, reaches $\binom{2n}{n-1}$ for even samples and proves it exact for $m=4,6$. It also gives an exact enumeration recurrence, every value through $m=6$ with the first saturation at 1, 1, 2, 3 and 9 features for $m=2$ to $6$, the one-feature case for every $m$, and $Q_T=d(m-1)$ for odd $m\ge4d-1$. It leaves the general distinct count and the optimal saturation budgets open.
* **The matching formula.** T. Fleiner, [Covering a symmetric poset by symmetric chains](https://ir.cwi.nl/pub/2168/2168D.pdf) (Combinatorica 17, 1997), proof of Theorem 1.1, gives the graph and the formula "number of pairs minus maximum matching". L. Végh repeats it in [§4.2 of a 2011 paper](https://personal.lse.ac.uk/veghl/papers/vegh-undiraug-11.pdf).
* **The even ceiling.** Kudriashov's local lemma shows that the complements of the survivors form an intersecting antichain. [Milner's theorem of 1968](https://doi.org/10.1112/jlms/s1-43.1.204) then gives the upper bound $\binom{2n}{n-1}$ at once. We found nobody who had put the two together, but the step is short.
* **The shadow estimate** in §8 is a case of Katona's 1964 theorem on shadows of intersecting families.
* **Integer sequences.** The even feature count is [OEIS A378070](https://oeis.org/A378070), and the ceilings are [A010763](https://oeis.org/A010763) and [A001791](https://oeis.org/A001791). None of the entries mentions stumps.
* **Unpruned counts.** J.-S. Leboeuf, F. LeBlanc and M. Marchand ([arXiv:2210.10781](https://arxiv.org/abs/2210.10781)) count all distinct splits. Our [growth-function page](../decision-stump-growth-function/README.md) continues that count. It has no survival condition.

## What we believe is new

The least number of features that reaches the ceiling, for every odd and every even sample size. The proof that the surviving family there is forced. The formula of §11 for odd samples, for example $Q_T(17,8)=122$. The criterion for $d(m-1)$ survivors with even samples. The reduction of prescribed survivors to a path and matching problem.

## Where we looked

arXiv, Crossref, DataCite, Zenodo, Semantic Scholar, zbMATH, OEIS, MathOverflow, GitHub, Hugging Face, rStation, aiXiv, Is It Solved and the Left to Solve boards. OpenAlex would not return its citing lists that day, so some citing papers were not checked. We did not open the archive in a second Zenodo deposit by Kudriashov (24139696). Its description calls the stump item the same result.
