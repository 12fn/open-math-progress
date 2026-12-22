# Audit: the monotone bias cap for imbalance coins

> *This report was written on an earlier draft. Its required corrections have been applied since. Some files it names were working files and are not published here; `RESULT.md` is now `README.md`.*

## Verdict: SOUND WITH FIXES

All five claims survive. I found no false theorem. One sentence in the proof of §B is a paste error that makes the step read as nonsense (the step itself is correct). The other required fixes are credit, two misleading headlines and internal wording. The credit fix matters most: **the counterexample coin belongs to a family Soares and Wu proposed in 1983**, and they already state and prove 2 as the bound for the big stick asymptotically.

| Claim | Verdict | Basis |
|---|---|---|
| (a) n = 240 and n = 800 examples | Correct | own DP, their exact script, Lean |
| (a) gap 1/60000 for every small M | Correct, paper only | line by line, constants recomputed |
| (b) largest eigenvalue <= 2, every inward coin | Correct | line by line, Lean, 6,000 random coins |
| (c) limit 1+R, R <= M^2, 1+R <= Lambda <= 2, Lambda = 2 iff R = 1 | Correct under finite second moment, paper only | line by line, independent stationary computation |
| (d) three designs | Formulas correct, presentation misleads (R3) | independent stationary computation |
| (e) 2 optimal without monotonicity, 12-patient example | Correct | exact recomputation |

## Required fixes

### R1. proof.md §B: stray sentence in the key estimate
Replace

> Under the fair law each sign has conditional mean \(D_t/t\) given \(D_t\), by exchangeability of the first \(t\) signs. Using the Markov property after step \(i\), with \(E[T_j\mid D_i]=-P^{j-i-1}b(D_i)\) for \(j>i\) and \(\sum_{j=1}^n T_j=D_n\), gives

with

> Under the fair law each sign has conditional mean \(D_t/t\) given \(D_t\), by exchangeability of the first \(t\) signs. Hence \(E_0[U_tf(D_t)]=(L_t/t)\,E_0[|D_t|1_{\{|D_t|\ge K\}}]\). Substituting this in the formula for \(Q\) and summing the errors, with \((2M/n)\sum_{t<n}\sqrt2\,tM\le\sqrt2\,nM^2\), gives

The deleted words are copied from §1 and have no role here.

### R2. README.md headline oversells the named designs
"Proved for all three named designs at every trial length" suggests a sharp design-specific cap. All three have ceiling M = 1, so 1+M is just the universal bound 2. Replace the bold opening with

> **The cap \(1+M\) is false for nondecreasing coins. The bound 2 holds for every coin that never favours the larger group, at every trial length.** The big stick, Chen's design and the adjustable coin all have ceiling \(M=1\), so for them \(1+M\) is just this universal bound 2.

Same change in proof.md, "Main result": replace "and it is the required \(1+M\) for the three named nontrivial designs" with "and it equals \(1+M\) for the three named designs, since each has \(M=1\)".

### R3. The table invites reading the stationary limit as the worst case
It is only a lower bound for a trial started at balance, and often a poor one. A statistician would take 1.33 for Chen's design with B = 2, p = 3/4, when a trial of two patients already has 1.5. Add below the table:

> **The stationary limit is not the worst case.** For a trial that starts at balance it is only a lower bound for \(\Lambda\). The first two patients alone give \(\Lambda\ge 2p_1\), from the contrast \((1,-1)/\sqrt2\), so \(\Lambda\ge\max(2p_1,1+R)\). For Chen's design with \(B=2,\ p=3/4\) the stationary limit is \(4/3\), but the largest eigenvalue is already \(3/2\) at \(n=2\). For the adjustable coin with \(a=1\) the stationary limit is about 1.1218, while the largest eigenvalue is about 1.2603 at \(n=20\) and beyond (floating-point computation). We do not have a formula for \(\Lambda\) in these two families.

Replace "The exact stationary limits are the requested alternative to evaluating \(\Lambda\) for each interior Chen or adjustable rule. These bounds concern accidental bias alone." with

> These results concern accidental bias alone. They do not rank the designs, since balance and predictability matter too.

### R4. Missing credit (checked in the Soares–Wu paper itself)
Soares and Wu (1983), full text at https://www2.isye.gatech.edu/~jeffwu/publications/18.pdf.

* Page 2026, display (4.1), defines the family "fair coin while the imbalance is below a(m), probability p >= 1/2 toward balance at or above it". The counterexample is exactly this with constant a = 14, p = 0.505.
* Page 2024: "intuitively 2 should be an upper bound for the accidental bias of BSD(a) for all a. This is proved below." Proposition 1 then gives the asymptotic value 2, from nonpositive autocovariances with absolute sum 1/2. That is the stationary big-stick case of the sign and row-sum argument here.
* Page 2026 warns against using the asymptotic value at small N.

Add to README.md after the counterexample:

> This coin is not exotic. Tossing fairly until the imbalance reaches a threshold and then using a biased coin is the family (4.1) of [Soares and Wu (1983)](https://www2.isye.gatech.edu/~jeffwu/publications/18.pdf#page=11), here with threshold 14 and probability 0.505.

Add after the statement of the bound 2:

> For the big stick, Soares and Wu (1983, §3.3) proposed 2 as the upper bound at every barrier and proved that the asymptotic value is 2, using nonpositive autocovariances. The statement here covers every inward coin and every finite trial started at balance.

**"Adjustable coin".** In Baldi Antognini and Giovagnoli the *adjustable biased coin design* is the whole class: any nonincreasing F on the integers with F(-x) = 1 - F(x) (I read this definition in a later paper from the same line of work, https://rivista-statistica.unibo.it/article/download/1279/691/1815, §2). That is exactly the class of nondecreasing p_k. The formula k^a/(1+k^a) is one special family (Atkinson's survey, arXiv:1405.5051, §2.2). So the refuted cap is a statement about the entire ABCD class, and calling only the power family "the adjustable coin" is wrong. In the table replace "Adjustable \(p_k=k^a/(1+k^a),\ a>0\)" with "Adjustable, power family \(p_k=k^a/(1+k^a),\ a>0\)" and add

> Nondecreasing coins are the *adjustable biased coin designs* of [Baldi Antognini and Giovagnoli (2004)](https://doi.org/10.1111/j.1467-9876.2004.00436.x). The power family in the table is their standard example.

Add the Chen citation: [Chen (1999)](https://doi.org/10.1080/15326349908807570), *Stochastic Models* 15, 953–975.

### R5. Say how small the certified excess is
The Lean example beats 1.01 by 0.00012. That kills the conjectured inequality but means nothing for a trial of 240 patients. Add after the second example:

> The violation at \(n=240\) is tiny, about 0.00012, and has no practical weight for a trial of that size. It shows that the inequality is false. The gap is not always tiny: in floating point the largest eigenvalue for the second example is about 1.0179, and with threshold 48, \(M=1/40\) and \(n=2400\) it is about 1.057, more than twice the allowed excess of 0.025. The constant \(1/60000\) in the theorem is what the short proof gives and is far from sharp.

### R6. No statement of AI origin or checking status
Put under the title of README.md:

> **Checking status (22 December 2026):** written by an AI agent (OpenAI model, via Codex), then attacked by a separate AI referee from another vendor (Anthropic Claude), which rederived the proofs, recomputed the numbers with its own code and rebuilt the Lean files. It found no error in the results and asked for corrections to credit and wording. The bound 2 and the 240-patient counterexample are proved in Lean. The stationary formula, the small-ceiling theorem and the sharpness statements have paper proofs only. **No human expert has reviewed it.**

(Say "all applied" only once they are. Fill in the exact model name.) Delete "The mathematical results beyond the Lean scope have no independent referee report here."

### R7. Internal wording
The link target for the constant coin should be the published page, `../efron-biased-coin-accidental-bias/README.md`.

* README.md: "with the supplied prebuilt Mathlib and standard Python 3, run" and its code block become

  > with Lean 4.33.1, a built Mathlib (set `FC` to a checkout of formal-conjectures that contains it) and Python 3, run `bash lean/run.sh`, `python3 -B check.py` and `python3 -B witness.py`.

  (drop the systemd-run prefixes here and in lean/README.md)
* README.md last paragraph becomes

  > The [constant-coin result](../../efron-biased-coin-accidental-bias/README.md), where the maximum is exactly \(2p=1+M\), is unaffected. For a constant coin the stationary formula gives \(1+(2p-1)^2\), the value of Efron (1971) and Steele (1980). For the big stick it gives 2, the value of Soares and Wu (1983). Our search of earlier work was incomplete and we make no claim of priority.
* proof.md §4: "recovering the limit credited to Soares and Wu in the target" becomes "recovering the limit of Soares and Wu (1983, Proposition 1)".
* CONJECTURES.md: "gives the supplied constant coin, whose maximum is strictly smaller" becomes "gives the constant coin with \(p=101/200\), whose maximum is exactly 1.01 and so strictly smaller". "Open beyond the target" becomes "Open questions".
* lean/README.md: "the prebuilt Mathlib in the user's formal-conjectures checkout" becomes "a built Mathlib, by default the one in a formal-conjectures checkout at `$HOME/lean/formal-conjectures`". "adapt the supplied constant-coin modules" becomes "adapt the Lean files of the constant-coin page".
* lean/Cap.lean comment: "adapted from the special case Walk.lean" becomes "adapted from Walk.lean on the constant-coin page".
* PRIOR_WORK.md: replace the file with

  > # Earlier work
  >
  > Checked 22 December 2026. The search was incomplete and we make no claim of priority.
  >
  > * [Markaryan and Rosenberger (2010)](https://arxiv.org/abs/1010.0483) conjectured the value \(2p\) for the constant coin (§4.3) and pointed out that the finite maximum exceeds the stationary one. See our [constant-coin page](../../efron-biased-coin-accidental-bias/README.md).
  > * [Efron (1971)](https://doi.org/10.1093/biomet/58.3.403) introduced accidental bias and the stationary calculation. [Steele (1980)](https://doi.org/10.1093/biomet/67.2.503) proved the stationary value \(1+(2p-1)^2\).
  > * [Soares and Wu (1983)](https://www2.isye.gatech.edu/~jeffwu/publications/18.pdf) introduced the big stick. Their §3.3 proposes 2 as its upper bound, proves the asymptotic value 2 from nonpositive autocovariances, tabulates finite trials and warns against using the asymptotic value for small trials. Their family (4.1) contains our counterexample coins.
  > * [Chen (1999)](https://doi.org/10.1080/15326349908807570) introduced the biased coin with imbalance tolerance. [Baldi Antognini and Giovagnoli (2004)](https://doi.org/10.1111/j.1467-9876.2004.00436.x) introduced adjustable biased coin designs, which are the nondecreasing coins. We took both definitions from later papers, including [Atkinson's survey](https://arxiv.org/abs/1405.5051).
  >
  > We found no earlier statement of the bound 2 for every inward coin in finite trials, of the general stationary formula, or of the failure of \(1+M\). We could not read Smith (1984), Chen (1999), Baldi Antognini and Giovagnoli (2004) or Shao's 2015 dissertation in full, and any of them could contain part of this.

No guessed pronouns anywhere. The words "session", "scout" and "level 1" occur only in the files that should not ship.

## Optional improvements

* **Stronger corollary, free.** By the last paragraph of §B, U is nondecreasing, so the gap holds for *every* 0 < M <= 1, not just small M. Suggested: "Consequently \(U(M)\ge1+1/60000\) for every \(0<M\le1\)."
* **Shorter proof of 2.** Only the signs of the off-diagonals are needed. With A = I - C_n >= 0 entrywise, \(-x^\top Ax\le|x|^\top A|x|=\|x\|^2-|x|^\top C_n|x|\le\|x\|^2\). With the row sums, Gershgorin's theorem also gives it at once. Say that (1) is there for the equality cases, not because the bound needs it.
* **The 240-patient vector is not a contrast** (its sum is 40). For readers who require covariates orthogonal to the mean: the largest eigenvalue on contrasts is about 1.01024 at n = 240, still above 1.01, and the 800-patient example is a contrast.
* **12 patients.** Numerically 12 is the first length at which this odd-level coin at M = 9/10 passes 1+M. For M = 0.1 the first length is 20.

## Line-by-line notes

**§1.** Edge flow c_{k-1} in both directions checked at 0, at the barrier and at p_k = 1. The density mass/m stays even and nonincreasing in radius on each parity class (all next radii from k are <= k+1 <= all next radii from k+2). Hence the signed arrival mass is >= 0 on positive states since c_k <= c_{k-1}. Unreachable levels carry zero mass, and the Lean proof avoids division there. Identity (1), strictness for B >= 2 and equality at B = 1 are right.

**§2.** p_k r_k + q_k r_{k+1} = b_k, Z = 4 sum c_{k-1}, forward and reverse conditional means, and the sign flip for T under reversal all check. The parity-conditioned starts are legitimate: each parity has mass 1/2 and the parity only fixes the direction of each edge. (1+R)I - C is a second-moment matrix for every n, and alternating signs telescope to two endpoint terms with bounded second moment, so no exchange of limits is hidden. The alternating sums converge absolutely. R <= M^2, the tail replacement and the equality case check. Transient and null-recurrent coins are excluded by the moment hypothesis and are not claimed. Every monotone coin except the all-fair one has a geometric tail.

**§3.** The coupling keeps order because the two radii have equal parity. The upper radius hits zero almost surely by the supermartingale bound. The row estimate uses that all P^t b(s) have the sign of s. The column bound 2 needs the parity law's row sums >= 0, which holds since E[T_i D_0] <= 0. The operator norm step is the Schur test. The compactness argument for Lambda < 2 is complete: fixed edges, infinite components vanish in l2, finite components are killed by positive definiteness of C_n, then the tail estimate. The criterion R = 1 iff all positive biases sit on one parity is right.

**§B.** The likelihood-ratio bound, e^x - 1 <= 2x on [0,1], the Brownian integral and the monotonicity of g check. Numerically A = 0.04242. The hand bound A > 9/896 > 1/100 is correct, 1/300 < A/(2 sqrt 2) holds with 1/100 in place of A, and eta = 1/60000. "No bound depending only on M and tending to 1 at zero can work" follows. Direct check of the scaling formula at M = 0.001, n = 1600: Q-1 = 0.0016737 against M sqrt(n) A = 0.0016970, error allowance 0.00226.

**§4.** Chen's r_k and the truncation bound for the power family check algebraically and numerically.

## Computations (files here)

* core.py computes C_n by dynamic programming. It agrees exactly with full path enumeration on 20 random rational coins at n = 9, and it reproduces nine of the ten values in Table III of Soares and Wu (1983). The exception is a = 10, N = 50, printed as 1.376. I get 1.326, which looks like a misprint.
* n = 240: quotient 1.0101219095242, largest eigenvalue 1.0107403. n = 800: quotient 1.0113044915, largest eigenvalue 1.0179111. The author's check.py and witness.py pass. The 12-patient value 97395731/51200000 is reproduced exactly.
* 6,000 random coins, n <= 40, five shapes including 0/1 biases: largest eigenvalue <= 2, no positive off-diagonal, row sums >= -2e-16.
* 20,000 random monotone profiles: R/M^2 never above 1.
* Largest eigenvalue, stationary law solved by linear algebra:

| Design | 1+R by formula | stationary, n = 800 | from balance |
|---|---|---|---|
| Big stick B = 3 | 2 | 1.99936 | 1.99966 at n = 800 |
| Chen B = 2, p = 3/4 | 1.333333 | 1.333333 | 1.5 from n = 2 |
| Chen B = 4, p = 3/5 | 1.229630 | 1.229549 | 1.229617 at n = 800 |
| Chen B = 5, p = 9/10 | 1.640049 | 1.640043 | 1.8 at n = 50 to 800 |
| Power family a = 1 | 1.121800 | 1.121783 | 1.260336 |
| Power family a = 2 | 1.346293 | 1.346240 | 1.479825 |

## Lean

Rebuilt from a clean scratch copy in 14 s. Six axiom reports, all propext, Classical.choice, Quot.sound. No sorry, axiom or native_decide.

* **Inward.Rule** is a signed probability q with 0 <= q <= 1, q(-s) = 1 - q(s), q <= 1/2 on s > 0. This is exactly an inward coin, including p_k = 1 and arbitrary values at unreachable levels. **Inward.C** is the true covariance (means subtracted) of the first n signs from imbalance 0. **Inward.cap** says every real eigenvalue is <= 2, for every rule and n. It says what the text says.
* **Delayed.monotone_failure** gives a monotone f with values in [1/2,1], the rule built from it, M as the greatest bias over k >= 1 and an eigenvalue of the same C at n = 240 above 1+M. The statement does not display M = 1/100 or the vector. Those are in Delayed.counterexample, rule and coeff.
* Audit.lean (mine, compiles): C_2 has off-diagonal -(1-2q(1)), the diagonal is 1, and the deterministic coin attains 2 at n = 2, so the cap is not vacuous.
* Six corruptions all rejected: cap 2 to 19/10; inward 1/2 to 51/100; numerical threshold 101 to 102; table threshold 14 to 15; profile threshold 14 to 15; conclusion 1+M to 1+2M.

## Not checked

* Smith (1984), Chen (1999), Baldi Antognini and Giovagnoli (2004), Steele (1980) and Shao (2015) in the original. Definitions of Chen's design (fair at 0, p inside, certain correction at imbalance B) and of ABCD were confirmed from secondary sources only. The publisher repository page for the 2004 paper refused access (403).
* The small-ceiling theorem, the stationary formula and the strictness statements are not formalized. I checked them by hand and numerically.
* The onset in M for the 1/60000 gap (the author says it is unspecified) and the true right limit U(0+). My largest single-jump values were 1.075, 1.067, 1.057 at M = 0.1, 0.05, 0.025, on a coarse grid of thresholds and one trial length each.
* Priority beyond a short search.
