# Efron's biased coin has worst accidental bias $`2p`$

> **Checking status (22 December 2026):** paper proof; the main theorem is also proved in Lean, but simplicity and the second eigenvalue are not. Written by an AI agent (OpenAI GPT-6.3 Astra, via Codex), then attacked by a separate AI referee from another vendor (Anthropic Claude), which found no error in the main results and asked for corrections to the credit and some wording, all applied. Re-checked on our other machine by a separate AI session with its own code: it rederived the proof, recomputed the covariance exactly for every n up to 12 and rebuilt the Lean files, and found no error. It did not open the source papers. **No human expert has reviewed it.**

**Verdict — proved for every $`n\ge2`$ and every real $`p\in[1/2,1]`$.** The upper bound has a paper proof and a Lean 4 proof from the finite path law.

## Exact question

Markaryan and Rosenberger, *Exact properties of Efron's biased coin randomization procedure*, [Annals of Statistics 38 (2010), 1546–1567](https://doi.org/10.1214/09-AOS758), [§4.3 after Theorem 4.1, reprint p. 10](https://arxiv.org/pdf/1010.0483#page=10), conjecture that

> “the maximum eigenvalue of $`\Sigma_{\mathbf T_n}`$ of the BCD($`p`$) does not depend on $`n`$ and is equal to $`2p`$ for all $`n\ge2`$ and $`p\in[1/2,1]`$.”

Start with zero imbalance. Each assignment is $`+1`$ or $`-1`$. Given the past, choose fairly at zero and move toward zero with probability $`p`$ otherwise. The matrix is the covariance of **all** assignments starting from that initial tie. The result requires neither a stationary start nor a constraint on the final imbalance.

For every fixed real covariate vector $`z`$,
```math
\mathbb E (z^\top \mathbf T_n)^2 =
z^\top\Sigma_{\mathbf T_n}z\le 2p\|z\|_2^2.
```
The unit vector $`(1,-1,0,\ldots,0)/\sqrt2`$ attains equality. The source already proves this eigenpair for every $`n\ge2`$, proves maximality at $`n=2`$, states that maximality at $`n=3`$ and $`n=4`$ follows from the characteristic polynomials (Appendix C, footnote 3), and identifies the endpoint values. What was left open is the upper bound for general $`n`$.

## Why the bound holds

The idea is to write the difference between $`2pI`$ and the covariance as a sum of outer products of interval indicators. For each interval the coefficient is a mixed difference of four matrix entries, with zeros at the boundary. Two successive opposite steps return to the same state. When one subtracts adjacent rows their contributions cancel except at distance one from balance. The remaining row difference is a nonnegative multiple of a survival probability, which decreases with the time horizon. A one-step estimate handles the diagonal. Telescoping gives a sum of nonnegative multiples of squared interval sums for every $`z`$.

**Additional paper result.** The maximum is simple when $`1/2<p<1`$. For $`n\ge4`$ the second eigenvalue, counting multiplicity, is $`2p-2p(1-p)(2p-1)`$. The contrast of the third and fourth assignments attains it. At $`p=1/2`$ the covariance is the identity. At $`p=1`$ the maximum has multiplicity $`\lfloor n/2\rfloor`$. That such pair contrasts are eigenvectors follows at once from Proposition 3.1 of the source. The new part is that the second pair gives the second-largest eigenvalue.

The same bound fails for coins whose bias grows with the imbalance. See [what holds there instead](../biased-coin-monotone-cap/README.md).

## Trust and scope

* **Main theorem — kernel checked.** Lean 4.33.1 with Mathlib proves both the quadratic bound and the greatest real eigenvalue statement. The covariance is defined using means and products evaluated under the step-by-step path probabilities. Both results report only propext, Classical.choice and Quot.sound. The remaining human check is the correspondence between these definitions and the trial design, documented in [lean/faithfulness.md](lean/faithfulness.md).
* **Paper proof — self-contained.** Sections 1–4 prove the conjecture, including the alternative parity check. Section 5 proves the additional spectral result. The additional result has a paper proof only.
* **Computations — independent cross-check.** No grid calculation is needed for the universal proof. The checker verified 126,269 nonnegative interval weights for $`2\le n\le40`$ and $`p=k/20`$, $`10\le k\le20`$, together with the covariance and contrast identities. It rejected all five mutations.
* **Priority — uncertain.** Two literature searches found no earlier proof of the finite upper bound. [Steele](https://repository.upenn.edu/bitstreams/3bb9560f-4525-4358-8992-8e49982f9d8a/download) concerns the stationary limit. I could inspect only the abstract of [Baldi Antognini et al. (2015)](https://pubmed.ncbi.nlm.nih.gov/26123177/), which uses accidental bias among several optimization criteria. Some database requests failed. We could not obtain Markaryan's 2009 dissertation either. [Our notes on earlier work](PRIOR_WORK.md) list what we checked. No claim of priority is required for the proof.

## Reproduction

Using Python 3 with the standard library and a shell with **cmp**, run these commands from the directory containing the certificate.

```bash
python3 check.py
python3 -B mutate.py
python3 make_certificate.py | cmp - certificate.json
```

The certificate is a JSON array in increasing $`k`$. Each entry lists the positive triples $`[i,j,c]`$ for the closed intervals $`[i,j]`$, indexed from one, of the matrix $`20^{40}(2pI-\Sigma_{40})`$. Missing intervals have zero coefficient. Restricting an interval to a prefix clips its right endpoint or discards it. This accounts for every shorter horizon because future transitions sum to one.

The generator propagates survival probabilities and imbalance masses. The standalone checker reconstructs the matrix from the triples and independently integrates each two-sign product backwards through the transition tree, merging equal states. Reflection gives zero means. It checks mixed differences on every prefix, contrast equations and the lower bounds used for the gap. The mutation test first verifies the original, then checks rejection of a missing bias, negative weight, duplicate, one-unit change and diagonal-preserving split. The final command is silent on byte-for-byte agreement.

For the formal proof, use the **lean** directory as the working directory. Set **FC** to the specified prebuilt formal-conjectures checkout if it differs from the script's default. With the pinned toolchain available, run

```bash
lean --version
bash run.sh
```

The script recompiles the four modules in dependency order. Check the printed axiom lists for **Coin.maximum_eigenvalue** and **Coin.bound** against the three names above. No external data or finite certificates enter those declarations.
