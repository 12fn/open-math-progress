# What is left

The question for one spike per bin is completely answered, and no new conjecture came out of this work.

**Several spikes per bin.** The 2015 paper also defines the information for spike counts, but states no bound or conjecture for the share of silence there. Two short remarks, by hand and not in Lean. The AI referee read them.

Let the response be a count 0, 1, …, n with n ≥ 2, and let ρ be the probability of a nonzero count. The share of silence is P(count = 0) · D(Q₀‖P), divided by the information of the full count.

* **The upper limit (1−ρ)/ln(1/ρ) still holds.** Merging all nonzero counts into one does not change the silence term and cannot increase the total.
* **No positive lower limit survives.** Suppose the stimulus changes only how many spikes come, not whether any come. Then silence carries nothing, while the total is positive.

So the bound ρ/2 is special to at most one spike per bin.

**Not known to us:** whether the two formulas, above all the upper one, were written down before in the literature on f-divergences. See [PRIOR_WORK.md](PRIOR_WORK.md).
