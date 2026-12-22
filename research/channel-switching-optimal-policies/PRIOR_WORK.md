# Prior work and credit

Checked 22 December 2026. We found no earlier proof of the comparisons with all policies. Not finding one is not proof that none exists, and we do not claim to be first.

## The source

Jiesen Wang, Yoni Nazarathy and Thomas Taimre, *The value of information and efficient switching in channel selection*, [*Probability in the Engineering and Informational Sciences* 37(4) (2023), 907–927](https://doi.org/10.1017/S0269964822000286), first online 25 August 2022, and [arXiv:2101.03888](https://arxiv.org/abs/2101.03888). We read arXiv v2 of 24 September 2021, the latest version there. **We did not read the full text of the journal version**, only its abstract and reference list.

These results are theirs:

* **All channels observed.** Theorem 2.1 gives the better of aggressive switching and staying for every $`n`$, with the reward, and proves that this rule is optimal among all policies for $`n=2`$. Section 3 reports policy evaluation with computer algebra for $`n=2,\ldots,8`$ and concludes that they "essentially have a proof of optimality" in these cases. It conjectures optimality for any $`n`$, and shows that the rule agrees with the Whittle index rule. We did not reproduce the computer-algebra checks.
* **Only the selected channel observed.** For two channels they derive equation (2) and the reward (15), and show that these optimize call-gapping and cool-off, which coincide when $`n=2`$. Theorem 2.2 states the cutoff $`\gamma^2`$ against these two families for every $`n\ge2`$. Section 6 says that optimality "within the class of all possible policies" was not studied, and conjectures it for $`n=2`$.
* **Many channels.** They analyze an approximate model labelled $`n=\infty`$, and compare the timer rules numerically for finite $`n`$.

Version 1 compares aggressive switching with staying and already contains the conjecture for two partly observed channels. The conjecture for all $`n`$ under full observation appears in version 2. Chapter 3 of Jiesen Wang's thesis, [*Strategic Decision Making in Service Systems*](https://rest.mars-prod.its.unimelb.edu.au/server/api/core/bitstreams/5d863916-5934-537b-82f3-51f814da0c10/content) (University of Melbourne), has the same comparisons as Theorems 7 and 8 and also states the two-channel conjecture.

## What follows from the source at once

* **Changing pays below $`\gamma^2`$, for every $`n\ge2`$.** At $`c=\gamma^2`$ the paper computes how much a gap $`\tau`$ loses against staying. By (15), lowering the cost adds a term that decays more slowly in $`\tau`$ than this loss. So for any $`c<\gamma^2`$ a long enough gap beats staying, and all but two channels can be ignored.
* **No positive gap is best at zero cost.** The paper's formula for the derivative of (15) is negative for every positive gap when $`c=0`$.
* **Staying is optimal for $`c\ge\gamma`$** with two partly observed channels, because it is optimal even when both are seen.

## What we add

* Under full observation, optimality among all policies for every number of channels.
* Under partial observation with two channels, optimality of the authors' timer rule among all policies.
* Under partial observation with any number of channels, optimality of staying among all policies for every $`c\ge\gamma^2`$.

The method, a bounded function added to the reward and checked against every action, is standard for average-reward control problems.

## Related work on other questions

* Qing Zhao, Bhaskar Krishnamachari and Keqin Liu, [*On myopic sensing for multi-channel opportunistic access*](https://doi.org/10.1109/T-WC.2008.071349), *IEEE Transactions on Wireless Communications* 7(12) (2008), 5431–5440, and Sahand Haji Ali Ahmad, Mingyan Liu, Tara Javidi, Qing Zhao and Bhaskar Krishnamachari, [*Optimality of myopic sensing in multichannel opportunistic access*](https://doi.org/10.1109/TIT.2009.2025561), *IEEE Transactions on Information Theory* 55(9) (2009), 4040–4050. Time is divided into slots and there is no charge for a change.
* Keqin Liu and Qing Zhao, [*Indexability of restless bandit problems and optimality of Whittle index for dynamic multichannel access*](https://doi.org/10.1109/TIT.2010.2068950), *IEEE Transactions on Information Theory* 56(11) (2010), 5547–5567. The same setting with slots and no charge.
* Julia Kuhn and Yoni Nazarathy, [*Wireless channel selection with restless bandits*](https://doi.org/10.1007/978-3-319-47766-4_18), in *Markov Decision Processes in Practice* (2017), 463–485. Index rules for related channel models.

We found nothing in these that settles the two conjectures.

## Limits of the search

* Crossref, OpenCitations and Semantic Scholar list no paper citing the source. OpenAlex shows no citations either, but refused its list of citing papers (HTTP 429). Citation indexes can be incomplete.
* We searched arXiv, DataCite, Zenodo, MathOverflow, OEIS, GitHub, the authors' publication pages and several public collections of AI-produced mathematics by title, identifier and key terms. Some DataCite, GitHub, MathOverflow and Stack Exchange requests were refused or timed out, and MathDB refused access. We did not go round any refusal.
* Work that is not indexed, that is recent, or that uses other names would be missed.
* No search was made for earlier versions of the [referee's extension](audit-opus/EXTENSION.md).
