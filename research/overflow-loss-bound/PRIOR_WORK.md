# Prior work and credit

Checked 22 December 2026. **Every part of this result is known in some special case.** We found no earlier proof of the full Conjecture 1. Not finding one is not proof that none exists, and we make no priority claim. We compared the passages below with the papers themselves, in the authors' own copies.

Notation: $`G`$ groups of $`N`$ servers, load $`\rho N`$ per group, $`R_{N,G}=B/B^{\rm IESA}`$. In the 2013 paper the letter $`N`$ counts groups of one server, so its results are about our $`R_{1,G}`$.

## The source

**Yin-Chi Chan and Eric W. M. Wong**, *Blocking Probability Evaluation for Non-Hierarchical Overflow Loss Systems*, *IEEE Transactions on Communications* 66(5) (2018), 2022–2036, [doi:10.1109/TCOMM.2017.2784450](https://doi.org/10.1109/TCOMM.2017.2784450), [author copy](https://yinchi.dev/papers/ChanBlocking2018.pdf).

* Proposition 3 (p. 2029): at full availability IESA is the same as the older estimate OPCA.
* Corollary 3 (p. 2029): for $`N=1`$ at critical load, $`1\le R_{1,G}\le\sqrt2`$. This rests on the 2013 paper.
* Conjecture 1 (p. 2032): the factor $`\sqrt2`$ for every $`N`$ and $`G`$. Figure 9 supports it with numbers for 1,296 servers in total, where the error is largest for $`N=1`$.

IESA itself comes from Eric W. M. Wong, Jun Guo, Bill Moran and Moshe Zukerman, *Information exchange surrogates for approximation of blocking probabilities in overflow loss systems*, 25th International Teletraffic Congress (2013), [doi:10.1109/ITC.2013.6662932](https://doi.org/10.1109/ITC.2013.6662932).

## One server per group, 2013

**Eric W. M. Wong, Bill Moran, Andrew Zalesky, Zvi Rosberg and Moshe Zukerman**, *On the Accuracy of the OPC Approximation for a Symmetric Overflow Loss Model*, *Stochastic Models* 29(2) (2013), 149–189, [doi:10.1080/15326349.2013.783284](https://doi.org/10.1080/15326349.2013.783284). Page numbers are those of the [author copy](https://www.ee.cityu.edu.hk/~ewong/papers/44.pdf).

* **Theorem 1** (p. 9): the estimate is never above the true value, at every load. So $`R_{1,G}\ge1`$. On p. 10 they note equality for one and two servers. This already gives the minimum in our Theorem 2 for $`N=1`$.
* **Corollary** (p. 16): for a fixed load, both probabilities have the same limit as servers are added. It is 0 for $`\rho\le1`$ and $`1-1/\rho`$ for $`\rho>1`$. So the overload ratio tends to 1 for $`N=1`$. Below capacity this does not decide the ratio, because both probabilities tend to 0.
* **(50)** (p. 19): the estimate behaves like $`1/\sqrt{2G}`$ at critical load. On p. 22 they give the factor $`\sqrt2`$.

## Chan's thesis, 2016

**Yin-Chi Chan**, *Surrogate-based Approximation of Blocking Probability in Non-hierarchical Overflow Loss Systems*, PhD thesis, City University of Hong Kong, 2016, [PDF](https://www.ee.cityu.edu.hk/~zukerman/Yin_Chi%27s_PhD_Thesis.pdf). Page numbers are the printed ones. The thesis uses the reciprocal of our ratio.

* **Corollary 4.1** (p. 42): for $`N=1`$ at critical load the estimate divided by the true value tends to $`\sqrt{\pi/4}`$. That is our limit $`2/\sqrt\pi`$ for $`N=1`$.
* **Conjecture 4.1** (p. 42), repeated as **Conjecture 13.1** (p. 159): this limit is also a bound for every $`G`$. That is our Theorem 1 for $`N=1`$, without strictness.
* **Conjectures 4.4 and 4.5** (p. 45): for groups of growing size and fixed $`G`$ and $`k`$, the true blocking tends to $`\max(0,1-1/\rho)`$, and for $`\rho>1`$ several estimates, versions of IESA among them, tend to the true value. **Conjecture 13.5** (p. 160) repeats 4.5 without the condition $`\rho>1`$. For full availability and $`\rho>1`$, bound (16) in our proof implies the part of 4.5 about IESA. It says nothing about $`k<G`$ or about the other estimate named there.

## What is new here, as far as we found

| Part | Known before | Added here |
|---|---|---|
| Upper bound at critical load | $`N=1`$: factor $`\sqrt2`$, the limit $`2/\sqrt\pi`$, and the conjecture that it is a bound | Proof of the strict bound $`2/\sqrt\pi`$ for every $`N`$ and $`G`$, with a limit uniform in $`N`$ |
| Lower bound at critical load | $`N=1`$: the ratio is at least 1, with equality for one and two groups | The best constant 0.99350717434… over all sizes, and strict growth from two groups on, also for $`N=1`$ |
| Overload | $`N=1`$: the ratio tends to 1 as groups are added. Conjectured for growing $`N`$ | One bound for all sizes, and the best constant at each load as a finite maximum |
| Below capacity | Numerical examples of large errors | No bound in either direction, and the threshold for each $`N\ge5`$ |

For numerical errors below capacity, see Yin-Chi Chan, Eric W. M. Wong and Chi Sing Leung, *Evaluating Non-Hierarchical Overflow Loss Systems Using Teletraffic Theory and Neural Networks*, *IEEE Communications Letters* 25(5) (2021), 1486–1490, [doi:10.1109/LCOMM.2021.3052683](https://doi.org/10.1109/LCOMM.2021.3052683). On p. 1489 they report that for 20 groups IESA "becomes less accurate as the offered load decreases".

## Limits of the search

We looked at the papers that cite the 2018 paper, at the authors' publication lists, and at public collections of preprints and claimed solutions. Some citing papers were read only as abstracts. Some sites limited the number of queries. No separate search was made for the [refinements](refinements.md).
