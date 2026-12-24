# Prior work and credit

*AI-generated, no human review.* A separate AI audit searched for earlier work on 23 December 2026. "Not found" means not found in the places listed below. It is not a proof of absence.

## The source

R. L. Rivest, *ClipAudit: A Simple Risk-Limiting Post-Election Audit*, [arXiv:1701.08312](https://arxiv.org/abs/1701.08312) (28 January 2017). Read in full.

* The paper proposes the rule, computes a table of the constant by simulation (1,000,000 trials per entry, $`n`$ from 100 to 3,000,000, $`\alpha`$ from 0.01 to 0.5) and fits formulas to it. Formula (6) is the best fit. Formula (7) is the one studied here: "To get a formula that is a good fit but always an upper bound on the desired β value, it suffices to raise the constant in the formula to 1.00".
* The paper gives no proof of (7) and says so: "It would be nice to prove a simple formula for β(n, α)." It is a wish and not a printed conjecture.
* Nothing found on this page contradicts the paper's table. All failures of (7) for $`n\ge4`$ lie at $`\alpha<0.0046`$, below the table's smallest value.

## What was found, claim by claim

| Claim on this page | Result of the search |
|---|---|
| The range where (7) holds, and its failures | Not found. |
| The risk grows with $`n`$ and stays below that of a fair coin walk | We have not found this stated as a result or proved. The growth is implicit in Rivest's advice to round $`n`$ up. Two works that may contain more could not be read, see below. |
| A tie is the worst case | Known for two candidates without invalid ballots. The step to any number of invalid ballots was not found. |
| The formula $`G`$ | This formula was not found. This type of bound was known, and so is one lemma of its proof, see below. |
| The limit law for a tie | Classical, only cited here. |

## Credit

* The rule and formula (7) are due to Rivest ([arXiv:1701.08312](https://arxiv.org/abs/1701.08312)), who fitted (7) to simulated values and noted that a proof of a simple formula would be welcome.
* That a tie is the worst case is stated in Rivest's section 4.1. The step to several candidates is in section 6, where footnote 1 thanks Philip B. Stark for the argument.
* That a tie is the worst case for two candidates with no invalid votes was proved for all sample-coherent ballot-polling audits by Huang, Rivest, Stark, Teague and Vukcevic ([arXiv:2008.08536](https://arxiv.org/abs/2008.08536), Lemma 1), extending a theorem of Vora ([arXiv:1902.00999](https://arxiv.org/abs/1902.00999), Theorem 2). We add only that invalid ballots and further candidates cannot make it worse.
* Huang et al. also gave the exact dynamic programme for the risk. Their Table 2 reports a risk of 5.1 percent at a nominal 5 percent for Rivest's best-fit formula (6). It says nothing about (7).
* Testing each winner-loser pair on the ballots for that pair, with no correction for multiplicity, is standard; see Lindeman, Stark and Yates (BRAVO, 2012).
* Explicit bounds with iterated-logarithm growth were known: Howard, Ramdas, McAuliffe and Sekhon ([arXiv:1810.08240](https://arxiv.org/abs/1810.08240), eq. 11). Combined with our comparison with the fair coin, theirs gives a bound for ClipAudit that is looser than ours at usual risk limits and tighter at extremely small ones. The first bound $`X`$ of our Lemma 5 is their bound for one epoch, in the proof of their Theorem 1. The method, a line for each block of geometric length and a sum over the blocks, is often called peeling and is older than their paper, as they say.
* We have not found the monotonicity in $`n`$, or the comparison with the fair coin, stated as a result or proved in the literature. The monotonicity is implicit in Rivest's paper: "one can round n up and round α down as needed" (section 4, similarly in section 3). Rounding $`n`$ up is safe only if the constant does not decrease with $`n`$. For multipliers $`b\ge1`$, our Theorem C proves that rounding up to an even number is safe. The paper also mentions a computation for sampling with replacement as an approximation (section 4), without a comparison of the two. Stopping times with and without replacement were compared by C. L. Mallows ([*SIAM J. Appl. Math.* 24 (1973), 164–168](https://doi.org/10.1137/0124017)), which we know only from its abstract. It may contain the comparison. Siegmund's book *Sequential Analysis* (1985) may too, and was not opened. The argument is short and elementary, and a specialist may regard it as known.
* Tail bounds for sampling without replacement go back to Hoeffding (1963) and Serfling ([1974](https://doi.org/10.1214/aos/1176342611)); see Bardenet and Maillard ([arXiv:1309.4029](https://arxiv.org/abs/1309.4029)). They bound probabilities and do not compare the two risks. (Hoeffding was not opened, Serfling was seen as a catalogue record, Bardenet and Maillard as an abstract.)
* Treating non-votes as a nuisance parameter is discussed by Stark (ALPHA, [arXiv:2201.02707](https://arxiv.org/abs/2201.02707)) and by Ottoboni et al. ([arXiv:1812.06361](https://arxiv.org/abs/1812.06361)).
* The limit law is that of Darling and Erdős ([*Duke Math. J.* 23 (1956)](https://doi.org/10.1215/s0012-7094-56-02313-4)); see also Shorack ([*Ann. Probab.* 7 (1979), 1092–1096](https://doi.org/10.1214/aop/1176994906)) for dependent terms. (The first was seen as a catalogue record, the second as an abstract.)
* For the standardised empirical process, a different statistic, see Jaeschke ([1979](https://doi.org/10.1214/aos/1176344558)) and Eicker ([1979](https://doi.org/10.1214/aos/1176344559)). (Catalogue records only.)
* The proofs use textbook tools: Ville's inequality, Harris' inequality and the Berry-Esseen theorem, with the constant 0.4748 of Shevtsova (2011). A referee compared that constant with Corollary 1 of the source.

Of the papers by Huang et al., Vora, Howard et al., Lindeman et al., Stark and Ottoboni et al. only the relevant parts were read.

## Where we looked

DataCite and Crossref by title, topic and author, Europe PMC, arXiv, Rivest's publication page (it lists no later version or correction), and the front pages of a few sites that collect AI-written mathematics.

## Not opened and not searched

* **Papers that cite these works.** OpenAlex, asked on 24 December 2026, lists 13 works citing Rivest's paper and 12 citing Huang and others. By their titles none is about formula (7) or its range. We read titles only. For Howard and others it lists 886 citing works, and we did not go through them. The first two services tried did not answer.
* **Not read:** Mallows (abstract only), Siegmund's book, Hoeffding, the books of Jennison and Turnbull and of Csörgő and Horváth, a 2021 survey of risk-limiting audits, and Dopp's paper on such audits ([doi:10.2139/ssrn.3393931](https://doi.org/10.2139/ssrn.3393931)). RiLACS and PROVIDENCE: abstracts only. A 2019 talk by Rivest on ballot polling could not be opened.
* **Not searched:** Hugging Face, Zenodo's own search, isitsolved.com, mathdb.com, MathOverflow, OEIS.
* **GitHub:** not searched yet.
