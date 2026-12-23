SOUND WITH FIXES

> *This report was written on an earlier draft. Its required corrections have been applied since. Some files it names were working files and are not published here; `RESULT.md` is now `README.md`.*

The theorem, both constants, the sharpness and the Lean file are correct. I could not break them. All five required fixes are wording in RESULT.md (fix 4 also touches proof.md); none touches the mathematics.

Files audited (sha256 prefix): Silence.lean 1359f7d2, check.py (here checks/interval_check.py) da8aaeee, RESULT.md 09b561d0, proof.md 4e83e206.

## Required fixes

**1. RESULT.md: the entropy bound has the wrong unit.** I₀ + I_ss is information per spike (source eq. 19), so it is at most H/ρ, not H. The bound by H holds for the information per bin, ρ(I₀+I_ss). proof.md is right, because it works with S + T.

Old: `The total information is finite, at most the entropy of the response.`
New: `The total information is finite: per time bin it is ρ(I₀+I_ss), at most the entropy of the response.`

**2. RESULT.md: the plain sentence reads like a statement about recordings, and names a largest share that does not exist.**

Old: `**In plain words:** when a fraction ρ of time bins contains a spike, the largest share of the information the single-spike method can miss is just under (1−ρ)/ln(1/ρ), and it always misses more than 1 + ρ/ln(1−ρ).`
New: `**In plain words:** take a model neuron that fires at most one spike per time bin, with overall probability ρ, and whose spiking depends on the stimulus. The single-spike information always leaves out more than the share 1 + ρ/ln(1−ρ) of the information in a bin, and always less than (1−ρ)/ln(1/ρ). Any share in between is possible. This is about the exact probabilities of a model, not about estimates from recorded data.`

**3. RESULT.md: the table is rounded, but its headings say "more than".** 5.09% and 27.87% are rounded up (true values 5.0878% and 27.8652%), so "always misses more than 5.09%" is false as printed. On the right, 31.71% is rounded down (true value 31.7118%). The digits themselves are correct.

Old: `"Misses" means the share`
New: `Percentages are rounded to two decimals; the exact limits are the formulas above. "Misses" means the share`

**4. RESULT.md and proof.md: "exact minimum ... numerically".** The source's Fig. 6 is a numerical search, and by this theorem no minimum exists, only an infimum.

Old (both files): `plotted the exact minimum for binary stimuli numerically (their Fig. 6)`
New (both files): `plotted the minimum for binary stimuli found by a numerical search (their Fig. 6)`

**5. RESULT.md: "still misprinted" says more than was checked.** The corrected PDF attached to the 2019 notice was not read, so nobody here knows whether it fixes equation (53). The PDF that PLOS serves was made on 17 April 2015 (file metadata), between first publication (1 April) and republication (23 April), and carries no version mark. The description of the misprint is otherwise correct.

Old: `- **Equation (53) is still misprinted in the PDF we read.** It shows`
New: `- **Equation (53) appears to be misprinted in the PDF we read** (file dated 17 April 2015). We do not know whether the corrected file attached to the notice differs. It shows`

## Suggested, not required

- RESULT.md. Old: `they are approached as a stimulus that never (lower) or always (upper) elicits a spike becomes rare.` New: `they are approached when a stimulus that never (lower) or always (upper) elicits a spike becomes rare and all other stimuli share one spike probability.` (With other informative stimuli present, the limit is different.)
- RESULT.md. Old: `The new content is the proof for every ρ and the explicit constant 1 + ρ/ln(1−ρ).` New: `As far as our search found, the new content is the proof for every ρ and the explicit constant 1 + ρ/ln(1−ρ).` The same sentence in proof.md continues after a semicolon; add the same opening words there.

## What I checked

**1. Proof, by hand: every step holds.**
- Domination ρQ₁ ≤ P and (1−ρ)Q₀ ≤ P gives bounded densities on any measurable space, including atoms, mixed laws and mutually singular pairs (total = entropy, share strictly inside). No topology or σ-finiteness is needed beyond probability measures.
- Adding multiples of f − ρ is legitimate, since ∫f dP = ρ. a(0) = L−ρ, b(0) = ρ, h(0) = h(ρ) = h′(ρ) = 0, h″ = L(f−c)/(f(1−f)). Convexity up to f = 1 and concavity down to f = 0 follow by continuity. 0 < c < ρ is proved, so ρ does lie in the convex part.
- Equality forces f ∈ {0, ρ} a.e. with mean ρ, hence f = ρ a.e. and Q₀ = Q₁.
- The exchange of roles is right. S+T > 0 is derived without circularity.
- ρ/2 comparison, power series, and both families with rate δ: correct. The second-order term is confirmed numerically.
- "Every value between": the set is [0,ρ)×(ρ,1], which is connected. Q₀ = Q₁ is f₁ = f₂ = ρ and is excluded. a and b are continuous on [0,1] including the ends, and the total is positive there, so the share is continuous at f₁ = 0 and f₂ = 1. Correct.

**2. Source (PLOS PDF, pages 11, 12 and 24 read as images).**
- Weights and total match (18), (19), (21), (48) and (52). The common factor ρ cancels in the share.
- The quotation is exact, and the omission is marked. "For all values of ρ" is the source's wording; page 11 repeats it as "for all p(r = 1)". Equation (53) adds "for any choice of distributions Q0 and Q1".
- "Misses" matches the source: "the standard MID estimator will necessarily neglect at least 10% of the total mutual information" (page 11, 20% of bins). RESULT.md rightly says this is not the loss from a wrong filter. The theorem applies to the full stimulus or to any projection of it, with Q₀ and Q₁ the laws of whichever is used.
- (53) prints Q₁ in all three divergences, so the ratio is identically 1/2. One denominator term must have Q₀. The numerator may have either, by symmetry at ρ = 1/2. The value 0.2787 is right.
- The source states no conjecture for several spikes per bin. Fig. 6 agrees with the formula by eye.
- Other reading: if ρ is the probability of a nonzero count and several spikes per bin are allowed, the lower bound fails and the upper bound holds. The remark in CONJECTURES.md is correct (20,000 random tables, plus the argument by merging counts).

**3. Lean.** Compiles in 5 s under the 6 GB cap. No sorry, no native_decide, no added axioms. All main theorems, and H_pos, density_pos and half_lt_lo, use only propext, Classical.choice and Quot.sound.
- `KL`, `mix`, `silence`, `spike` and `share` are the real terms; 0·log 0 and 0/0 cause no harm because P = 0 forces Q = 0.
- `measure_share_bounds` uses klDiv Q0 P and klDiv Q1 P, the right order in Mathlib. P is `mixM`, that is ρ·Q1 + (1−ρ)·Q0. Finiteness is stated separately, so `toReal` hides nothing.
- `lower_sharp` and `upper_sharp`: for each ρ and each ε > 0 there is a binary pair. Right order of quantifiers.
- Not vacuous: I applied the measure theorem to two different point masses and it compiled.
- The prose claims no more than Lean proves, and lists correctly what is on paper only.

**4. Programs.** My `ref.py` works from the joint table with 60 digits: 29,841 random pairs, 2 to 12 stimuli, ρ from 1e-4 to 1−1e-4, near-equal pairs included; both families down to δ = 1e-12; singular pairs; a law mixing a Gaussian with an atom. No violation. Every table entry agrees to the digits printed. `check.py` passes and refuses -O. Three altered copies were each rejected: lower constant × 1.000001, upper constant × 0.999999, and table entry 0.2787 changed to 0.2788.

**5. Size.** Fair. It says "a direct application of known methods", credits Sason and Verdú, and says no human has reviewed it. Fix 2 removes the one sentence that reads as a claim about recordings.

## Not checked

- The corrected PDF of the 2019 notice, and the XML of the article (refused by robots.txt of the file host; not retried). The notice itself was read and is described correctly.
- Sason and Verdú's paper was not fetched; its use here is judged from the proof, which is self-contained.
- The prior-work search was not repeated. In particular, I did not search for an earlier appearance of the upper constant.

Note on conduct: my first run of the unaltered check.py (seconds long) and small text and image tools ran without the memory cap; all other computing ran under it. I first saved the source PDF and its text in the session scratchpad, outside the allowed folders. Both were new files, nothing was overwritten, and I moved them to my own folder. Three web requests were made (PDF, refused XML, notice).
