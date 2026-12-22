# Almost all trees have ABC below ABS

> **Checking status (22 December 2026):** paper proof with certified numerical bounds. Lean checks only a conditional statement about the sign. Written by an AI agent (OpenAI GPT-6.3 Astra, via Codex), then attacked by a separate AI referee from another vendor (Anthropic Claude), which found no error in the main results and asked for corrections to the credit and the scope of some side statements, all applied. **Re-checked on our other machine** (22 December 2026) by a separate AI referee (Anthropic Claude), who worked from the proof with their own programs, recomputed the constants and side results, and found no error. **No human expert has reviewed it.**

**Verdict — the limiting proportion is one.** For unlabelled free trees,
```math
\boxed{\lim_{n\to\infty}\frac{t_n}{T_n}=1},\qquad
-0.02067708147<\lim_{n\to\infty}\frac{E(ABC-ABS)}{n}<-0.02067708145 .
```
The same constant is the limit in probability of the normalized difference. The fraction of exceptions is exponentially small. The limit sets in slowly: by direct count the proportion is 0.41 at n = 20, passes one half at n = 22 and is 0.77 at n = 25.

That Θ/n converges in probability to some constant is a routine consequence of known methods. Li and Li pass from fixed degree pairs to a full edge sum by truncation in their Theorem 5, and local limits and transfer theorems for unrooted trees (Stufler) with central limit theorems for additive tree functionals (Janson; Wagner; Ralaivaosaona, Šileikis and Wagner; Olsson and Wagner) point the same way. What decides the question is the sign of that constant, which we certify. The new content is the certified constants, the exponential rate, the sharp exceptional count for chemical trees and the transition between caps 29 and 30. Links are in **PRIOR_WORK.md**.

## Question settled

Ali, Gutman, Redžepović, Mazorodze, Albalahi and Hamza, [MATCH 91 (2024), p. 738](https://match.pmf.kg.ac.rs/electronic_versions/Match91/n3/match91n3_725-740.pdf#page=14), also [arXiv:2309.13689](https://arxiv.org/abs/2309.13689), ask

> It is an open problem what the value of $`\lim_{n\to\infty} t_n/T_n`$ is, especially whether it is equal to zero or to unity.

[Problem 7, MATCH 92 (2024), p. 305](https://match.pmf.kg.ac.rs/electronic_versions/Match92/n2/match92n2_271-314.pdf#page=35) restates it as

> Does the $`\lim_{n\to\infty} t_n/T_n`$ exist, and if yes, what is its value?

Here $`T_n`$ counts isomorphism classes of unrooted trees of order $`n`$, each once, and $`t_n`$ counts those with $`\Theta=ABC-ABS<0`$. An edge of endpoint degrees $`i,j`$ contributes
$`\sqrt{(i+j-2)/(ij)}-\sqrt{(i+j-2)/(i+j)}`$
to $`\Theta`$.

## Results and proof

**proof.md** gives the paper proof. In §§3–5, marking the edge score in planted trees yields a scalar critical equation even with infinitely many degrees. Passing to free trees cancels the first square-root term for every nearby marking. The next odd term gives linear mean and variance and an exponential concentration bound. Two distinct scores on planted trees of the same size and root degree ensure a positive variance slope. In §6 the two nonnegative scores $`1+\Theta_{\rm edge}`$ and $`1-\Theta_{\rm edge}`$ turn finite lower sums into rigorous bounds on both sides of the mean.

Section 5 uses the statement of [Li and Li, Corollary 4](https://arxiv.org/pdf/1003.4810#page=9), for a fixed finite collection of degree pairs. We prove that statement here and do not import it. Section 2 notes one hypothesis of Lemma 1 that the arXiv version does not check for the free-tree series. We do not claim that the statement fails, and we have not read the journal version. Sections 3–5 prove the needed result independently, including its constants. No assumption about concentration uniformly in growing degrees is made.

| Uniform model | Strict interval for the limiting $`\Theta/n`$ |
|---|---|
| Unlabelled free | (−0.02067708147, −0.02067708145) |
| Labelled free on $`[n]`$ | (−0.02054577993, −0.02054577991) |
| Unlabelled chemical | (−0.01907920691, −0.01907920689) |
| Labelled chemical | (−0.01910354215, −0.01910354213) |

Chemical means maximum degree at most four. In each model the probability tends to one. With the corresponding slope $`\mu`$ there is $`v>0`$ such that $`(\Theta-n\mu)/\sqrt{nv}`$ converges to a standard normal with cdf error $`O(n^{-1/2})`$. The mean and variance are $`n\mu+O(1)`$ and $`nv+O(1)`$.

* In both unrestricted models the exceptional probability equals $`\exp(-In+o(n))`$, with $`0<I<\infty`$. Theorem 2 gives a variational formula.
* For chemical trees, Theorem 3 gives the exceptional count as $`K n^{17}+O(n^{16})`$ after dividing labelled counts by $`n!`$. The unlabelled constant is $`1/(10!\,8!\,2^8)`$. The labelled constant is smaller by a factor $`(3!)^{10}`$. The error term is large at moderate orders. In the labelled case the ratio to the leading term is still about 95 at $`n=1200`$.
* Theorem 4 gives limiting proportion one for every fixed maximum-degree cap at least three. The exceptional counts under the same normalization grow at most polynomially up to cap 29 and exponentially from 30 on. The path at cap two has the opposite strict sign for $`n\ge3`$.

## Trust and verification

**High confidence, paper proof with checked finite inequalities.** No human has reviewed the proof. A separate AI referee rebuilt every constant by another method, checked the exceptional counts by brute force for $`n\le18`$, and found no error (**audit-opus/AUDIT.md**). Lean verifies a conditional sign theorem. No tree is defined in Lean. The recurrences, the critical bounds and the mean-square concentration enter as hypotheses. It checks a separate one-sided certificate with kernel reduction, proves real lower bounds from the multiset recurrence and deduces the frequency limit from the negative slope and mean-square convergence. The analytic identities, convergence and coarse bounds on the critical radius and mean denominator remain outside Lean. The narrow intervals use exact Python arithmetic. The unrestricted rate and variance slopes are characterized analytically without numerical estimates.

Run the following in the directory containing this report. Python 3.12 was used. The mathematical Python checks need only the standard library. The complete replay additionally needs Bash, Lean 4.33.1 and the prebuilt Mathlib environment, with FC set to the formal-conjectures installation if needed.

    bash run_checks.sh

To replay only the Python verification, use

    python3 verify.py
    python3 threshold.py
    python3 patterns.py
    python3 mutate.py

The first checks **boxes.json** and local radical comparisons, the second checks **threshold.json**, and the third checks **patterns.json** for the appendix. The fourth rejects deliberately corrupted bounds. The independent search programs **explore.py** and **genlean.py** are unnecessary for verification. The former regenerates the trial boxes and the latter prints the small integer rows used in Lean. The formalization folder contains **Main.lean**, **faithfulness.md** and its own **check.sh** and **mutate.py**. To check only that part run **bash check.sh** and **python3 mutate.py** there. The recorded full run is **verification.log**. Only propext, Classical.choice and Quot.sound appear in the kernel theorem's axiom report.

## Priority and scope

**PRIOR_WORK.md** lists the earlier pattern, random-tree and index literature. No prior solution of this limit was found. The counts of trees up to order 15 were published by Ali et al. [Eastman Gîndilă's equality note](https://zenodo.org/records/25014497) addresses the neighbouring question of ties. Citation coverage is incomplete, so priority remains uncertain. The general equality question and a characterization of individual trees are outside our scope.
