# Final checkpoint, 21 December 2026

**DONE.** No earlier checkpoint was present at this level. The initial [prior-work check](PRIOR_WORK.md) found no general settlement in the requested sources. The [result](README.md), [proof](proof.md), [status](ESCALATION.md) and [patterns](CONJECTURES.md) cover the success rule in [TARGET.md](TARGET.md). No changes were made under base/.

## Current state

* Sections 1–4 give the rule, a self-contained existence argument for a common complex factor, effective localization, the two-sided squared peak bound and a terminating algorithm on grouped exponential lists. Keeping the actual slope in (7) handles exact zeros and arbitrarily small surviving slopes. The general dyadic periodic plateau criterion is Fourier support contained in an antipodal pair.
* Sections 5–7 use missing bits of \(k\) to reduce all sign patterns to closed expressions. Only \(k=2\) has any plateau. All fixed \(k>2\) have explicit nonzero equivalents on every class, including the exceptional four-way Fourier tie at three. Section 8 recovers the X endpoints eventually and the Y equivalent. The supplied X theorem gives the stronger all-length result in its range.
* Section 9 is an additional paper result. It gives a necessary and sufficient lower cutoff for relative accuracy uniformly as \(D\) grows. Section 10 identifies the verification boundaries.
* The [exact computation](checks/README.md) passed all 1,488 classes for \(2\le k\le32\) in four workers. It agreed on center sets, leading winners, zero slopes, exact squared limit, sign, degree, base and coefficient. All 1,872 before-squaring checks against direct contractions passed. All ten single mutations were rejected. The generator can query individual classes beyond the certificate range.
* The [Lean replay](lean/README.md) passed on 4.33.1 with FC Mathlib. The two main results in [Local.lean](lean/Local.lean) prove the local asymptotic and the eventual exact implication for finite power sums, assuming the two grouped identities. The seven reports from [Audit.lean](lean/Audit.lean) use only propext, Classical.choice and Quot.sound. The global argument, Fourier classification, closed rule and uniform extension are proved on paper.

## Approaches discarded or limited

* The center evaluation alone misses genuine \(N|B|^2\) gains. In the Y classes it is exactly \(1/2\) at both real centers. An absolute remainder estimated only in terms of the nearest ray does not give a zero-slope equality and may overwhelm small terms. The comparison in (5)–(7) fixes both issues.
* Restricting the maximization to real factors would fail at powers of two above two. The conjugate winning rays stay away from the real locus. Maximizing the absolute size of corrections would also give the wrong order for negative corrections. Section 4 gives signed comparisons.
* The crude bound \(Lq^N\) suffices at fixed \(D\) but loses precision near the uniform threshold. Section 9 replaces it by phase-distance sums. A second-harmonic example at \(D-1\) rules out the unrestricted \(N/D^2\to\infty\) extrapolation. Lengths next to cancellation at \(D/2+1\) detect the sharper \(\log\log D\) term.
* The filtered OpenAlex endpoint returned HTTP 429. Checking the individual records confirmed the ten citation edges matching the displayed count. Search coverage and priority remain uncertain.

## Next steps and distance to completion

The target is complete on paper, with partial formal verification and a separate finite certificate. No missing mathematical step is known. No further session is required for the stated success rule. For auditing, replay the commands in [README.md](README.md). A separate full formalization could first encode the finite grouped identities (8), next the global localization and signed maximum comparison, and then the bit classification. An independent external review could concentrate on (7), the four centers at three and the uniform estimates (16)–(19). No external review has taken place here.
