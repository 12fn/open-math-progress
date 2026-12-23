# How much does a silent neuron tell you?

> **Status (23 December 2026): AI-generated, read by one AI referee, no human review.** An AI agent (Claude) wrote the proofs, one fresh AI referee (also Claude) read them, and a separate AI audit looked for prior work. The referee asked for five corrections of wording, which have been made, and found no error in the mathematics. No human has read it, and it has not been re-checked on our other machine yet. The main bounds are proved in Lean 4.

A neuron that stays silent also tells you something about the stimulus. The usual *single-spike information* leaves that part out. **How large is that part?**

Ross Williamson, Maneesh Sahani and Jonathan Pillow asked this in 2015 for a model neuron with at most one spike per time bin. Let $`\rho`$ be the overall probability of a spike in a bin. They conjectured that silence always carries at least the share $`\rho/2`$ of the information. **This is true for every $`\rho`$ between 0 and 1**, and the exact limits are

```math
1+\frac{\rho}{\ln(1-\rho)}\;<\;\text{share of silence}\;<\;\frac{1-\rho}{\ln(1/\rho)} .
```

Both limits are the best possible for every $`\rho`$, even with only two stimuli. Neither is reached. The lower one is larger than $`\rho/2`$.

| ρ | conjectured, ρ/2 | silence carries more than | and less than |
|---|---|---|---|
| 0.01 | 0.50% | 0.50% | 21.50% |
| 0.05 | 2.50% | 2.52% | 31.71% |
| 0.1 | 5.00% | 5.09% | 39.09% |
| 0.2 | 10.00% | 10.37% | 49.71% |
| 0.5 | 25.00% | 27.87% | 72.13% |
| 0.9 | 45.00% | 60.91% | 94.91% |

Percentages are rounded to two decimals; the exact limits are the formulas.

**This is a small result, and the method is standard.** It is the method of Igal Sason and Sergio Verdú (2016) for comparing two measures of information. The 2015 authors had already proved the limit $`\rho\to0`$, and had plotted the minimum for binary stimuli found by a numerical search. What we add is a proof for every $`\rho`$ and the formulas.

**Links:** [proof](proof.md) · [bounded firing probabilities](bounded-rates.md) (separate, weaker status) · [prior work](PRIOR_WORK.md) · [several spikes per bin](CONJECTURES.md) · [Lean notes](lean/faithfulness.md) · [referee report](audit-opus/AUDIT.md)

## A small example

A light is on in half of the time bins. In the dark the model neuron never fires. In the light it fires with probability 0.4. So $`\rho=0.2`$. One bin then carries 0.2365 bits about the light: 0.2000 through spikes and 0.0365 through silence. The share of silence is 15.4%.

The lower limit is approached when a stimulus that *never* elicits a spike becomes rare and all other stimuli share one spike probability. For the upper limit, the rare stimulus *always* elicits a spike.

## Exact statement

Let $`Q_1`$ and $`Q_0`$ be the laws of the stimulus given a spike and given silence, and $`P=\rho Q_1+(1-\rho)Q_0`$. One bin carries the information $`\rho D(Q_1\Vert P)+(1-\rho)D(Q_0\Vert P)`$, where $`D`$ is the Kullback–Leibler divergence. The share of silence is the second term divided by the sum, $`I_0/(I_0+I_{ss})`$ in the 2015 paper.

**Theorem.** Let $`0<\rho<1`$ and $`Q_0\ne Q_1`$, on any measurable space. Then the sum is finite and positive, and the share lies strictly between the two limits. Every value strictly between them occurs with two stimuli.

* **Proved in Lean 4 and on paper:** both limits and ρ/2, on any measurable space, and that no better limits hold, already with two stimuli.
* **On paper only:** that every value in between occurs, and that the total is at most the entropy of the response.
* **A separate item, on paper only:** [bounded-rates.md](bounded-rates.md) gives closer limits when the spike probability always stays between two known values. The AI referee wrote it, and one more AI session checked it and repaired one step.

**Limits.** The result is about exact probabilities in a model with at most one spike per bin. It is not about estimates from recordings, and it says nothing about brains or patients. The share is not the loss from choosing a wrong stimulus filter. With several spikes per bin there is no positive lower limit, see [CONJECTURES.md](CONJECTURES.md).

## Credit

* **The question, the conjecture, the limit of rare spiking and the numerical curve (Fig. 6):** R. S. Williamson, M. Sahani, J. W. Pillow, *The Equivalence of Information-Theoretic and Likelihood-Based Methods for Neural Dimensionality Reduction*, *PLoS Computational Biology* 11(4) (2015), e1004141, [doi:10.1371/journal.pcbi.1004141](https://doi.org/10.1371/journal.pcbi.1004141).
* **The method:** I. Sason, S. Verdú, *f-Divergence Inequalities*, *IEEE Transactions on Information Theory* 62(11) (2016), 5973–6006, [doi:10.1109/TIT.2016.2603151](https://doi.org/10.1109/TIT.2016.2603151), Theorem 1.

We found no earlier proof. We do not claim to be first, see [PRIOR_WORK.md](PRIOR_WORK.md).

## Running the checks

`bash verify.sh` takes about half a minute without Lean and 45 seconds with it. The Lean step uses up to 5 GB of memory. It needs Python 3. Two of the programs also need `mpmath` and are skipped without it. The Lean step needs Lean 4.33.1 and a built Mathlib; set `FC` to a project that has it. If Lean is missing, the script says so and ends with exit code 77.

The programs test the theorem on random models and close to both limits, and recompute the table and the example. Five altered statements must be rejected, for example the lower limit raised by one part in a million. The proofs do not depend on these runs.
