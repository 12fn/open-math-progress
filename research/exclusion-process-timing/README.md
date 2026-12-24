# Can good timing move more particles along a line?

> **Checking status (24 December 2026): AI-generated, read by one AI referee, no human review.** The proofs in [proof.md](proof.md) were written by an AI agent (Claude). One fresh AI referee (Claude) read them, found no wrong step and asked for corrections, which are in. The later part on which bonds can gain (sections 10 to 15) was read by another fresh AI referee (Claude), with the same outcome; one theorem in it has been read by fewer readers. A separate AI audit looked for prior work. No human has read any of this, it has not been re-checked on our other machine yet, and nothing here is proved in Lean. Details are [below](#who-did-what).

**Particles hop one way along a line, one per site. The rates at which they enter, hop and leave go up and down in a fixed rhythm. Can this move more particles than constant rates with the same averages? With one or two sites, never. From three sites on it can, for every length, but only by a little: 0.04 % in our first certified example with three sites, and 0.39 % at most in anything we have found.**

**It is enough to vary two of the rates, and any two will do: for every length from three on and every pair, there are suitable constant rates, in general unequal, around which small variations of just these two raise the current (partly computer-assisted). If all average rates are equal, timing never helps with three sites (computer-assisted), and small variations do not help with up to five (computer-assisted).**

**Links:** [proofs](proof.md) · [prior work and credit](PRIOR_WORK.md) · [open questions](CONJECTURES.md) · [referee report](audit/AUDIT.md) and [second report](audit/AUDIT-which-bonds.md) · [programs](checks/)

## In plain words

The *totally asymmetric exclusion process* (TASEP) is a standard model for ribosomes moving along a strand of mRNA, and for simple traffic. There is a line of $`L`$ sites. Each site holds at most one particle. A particle enters at site 1 if it is empty, hops to the next site if that is empty, and leaves from the last site. Each of these moves happens at random with a given rate.

Now let the rates vary periodically in time. After a while the process settles into a rhythm. The *current* is the average number of particles that pass per unit of time. We compare it with the current for constant rates that have the same averages. If the rhythm gives more, we call the difference a *gain*. Here is what we found:

* **One or two sites:** no rhythm gives a gain.
* **Three or more sites:** some rhythms do. One set of four rates works for every length, with rate $`10^6`$ on every added bond, and gains more than 0.038 %.
* **Only the entry varies, or only the exit:** no gain, for any length.
* **Entry and exit vary together:** a gain is possible. It is 0.013 % in a certified example with three sites.
* **Any two rates vary together:** a gain is possible for every pair, from three sites on, around suitable constant rates, in general unequal. This is for small variations; how small is not estimated. Partly computer-assisted.
* **Only one hop inside the line varies:** we know no gain. Small variations always lose, for up to four sites (computer-assisted). In general this is open.
* **All average rates equal:** no gain with three sites. Small variations around equal rates give no gain for up to five sites. Both are computer-assisted. Longer lines are open.
* **Size:** the largest gains we know are 0.11 % for three sites, 0.23 % for four, 0.33 % for five, 0.38 % for six and 0.39 % for seven. The schedules were found by unproved search, and larger gains may exist. The gains of these schedules are certified by computer.

**Whose question.** The question for this process is ours. It is suggested by Massas and Margaliot ([arXiv 2607.25435](https://arxiv.org/abs/2607.25435)). They proved that timing never helps in the *ribosome flow model*, a deterministic averaged version of this process, and asked "which nonlinear transport systems exhibit an analogous no-GOE property?" (GOE is the *gain of entrainment*, the gain described above.) They name the exclusion process as background but do not single it out.

**A close neighbour.** Zhou ([arXiv 2610.10602](https://arxiv.org/abs/2610.10602)) already has the same pattern in another model, a modified averaged flow model: no second-order gain with one and two sites, and a gain with three.

## The example with three sites

The period is 0.4. It has two phases of equal length.

| | entry | hop 1 to 2 | hop 2 to 3 | exit |
|---|---|---|---|---|
| phase 1 | 0.95 | 15 | 0.05 | 1 |
| phase 2 | 0.05 | 15 | 0.95 | 1 |
| average | 0.5 | 15 | 0.5 | 1 |

There are eight configurations of the line. Their probabilities obey eight linear equations. We follow them from the definition until they repeat after each period. The table shows how often each site is occupied.

| time | site 1 | site 2 | site 3 |
|---|---|---|---|
| 0, start of phase 1 | 0.4062 | 0.7404 | 0.3082 |
| 0.1 | 0.4331 | 0.7659 | 0.2815 |
| 0.2, start of phase 2 | 0.4620 | 0.7866 | 0.2575 |
| 0.3 | 0.4361 | 0.7601 | 0.2855 |
| 0.4, same as 0 | 0.4062 | 0.7404 | 0.3082 |
| constant average rates | 0.4337 | 0.7638 | 0.2831 |

![Occupation of the three sites over one period](picture.svg)

The next table counts the expected moves in one period.

| | entry | hop 1 to 2 | hop 2 to 3 | exit |
|---|---|---|---|---|
| phase 1 | 0.10766 | 0.05181 | 0.00565 | 0.05639 |
| phase 2 | 0.00565 | 0.06149 | 0.10765 | 0.05692 |
| whole period | 0.113303 | 0.113303 | 0.113303 | 0.113303 |
| constant average rates | 0.113257 | 0.113257 | 0.113257 | 0.113257 |

Every bond carries the same number per period, as it must. Divide by 0.4 to get the currents:

* constant rates: $`J_{\mathrm{av}}=645/2278=0.28314310\ldots`$
* periodic rates: $`J_{\mathrm{per}}=0.28325625\ldots`$

The gain is 0.03996 %. The rhythm has to be fast enough. With the same rates and a longer period, timing hurts:

| period | 0.1 | 0.4 | 1 | 2 | 4 | 10 |
|---|---|---|---|---|---|---|
| gain in % | +0.0093 | +0.0400 | −0.2921 | −1.8155 | −7.2606 | −28.0632 |

The numbers in these tables are ordinary floating point (`checks/three_site_example.py`). The gain is also certified with rigorous rounding, by two programs that share no code (`cert_L3.py`, `cert2_L3.py`), and `nonneg_bounds.py` encloses $`J_{\mathrm{per}}`$ once more.

## Results

$`J_{\mathrm{per}}`$ is the long-run current with periodic rates, $`J_{\mathrm{av}}`$ the current at the averaged rates. The *bonds* are the entry, the hops and the exit.

**1. A gain with three sites.** The example above: $`J_{\mathrm{per}}-J_{\mathrm{av}}\gt1.13\cdot10^{-4}`$. Computer-assisted, with rigorous rounding. (Zhou has the corresponding statement for a modified averaged model.)

**2. A gain for every length from three on.** Use the same four rates and give every added bond the constant rate $`10^6`$. Then the gain is above 0.038 % for every $`L\ge3`$. The schedule does not depend on $`L`$. Smooth rates work as well.

**3. No gain with one or two sites,** for all periodic rates. The case of one site is known: it is the one-site ribosome flow model, so the theorem of Massas and Margaliot covers it. In queueing language it is a loss system of the kind studied by [Svoronos and Green (1988)](https://doi.org/10.1017/s0021900200040808) and by [Chang, Chao and Pinedo (1991)](https://doi.org/10.2307/1427518); of these two we read only the abstracts. Two sites: a proof by hand.

**4. Only the entry varies, or only the exit: no gain, for any length.** In fact the current is a concave functional of the entry rate. The reason is that the number of entries is the *rank function of a matroid* in the set of entry attempts. That such a function has a concave expectation in Poisson rates is due to Dughmi, Roughgarden and Yan ([arXiv 1103.0040](https://arxiv.org/abs/1103.0040), Claims 4.5 and 4.6). One site is known, as above. For two and more sites, we have not found this for lines with blocking. Several papers that could contain it were not readable for us; they are named in [PRIOR_WORK.md](PRIOR_WORK.md). Also, Heyman ([1982](https://doi.org/10.1017/s0021900200028485), abstract only) reports a counterexample to a related conjecture of Ross for a finite waiting room. We have not compared it in detail with this result.

**5. Entry and exit together can give a gain,** 0.013 % in a certified example with three sites. We had guessed the opposite. The guess and the example are in [CONJECTURES.md](CONJECTURES.md).

**6. Upper bounds.** $`J_{\mathrm{per}}/J_{\mathrm{av}}`$ is at most $`4/3`$ for three sites and below 4 for every length. If all average rates are equal, it is below $`8/5`$ from two sites on. We do not claim that these bounds are sharp. The gains we know are far smaller, below 0.4 %.

**7. Very fast rhythms.** As the period $`T`$ goes to 0, the gain vanishes like $`T^2`$: there is no term of first order in $`T`$, for any length. The method, averaging and Magnus expansions, is standard. The term in $`T^2`$ can be positive.

**8. Small smooth rhythms.** With rates $`1+\varepsilon\cos50t`$, $`20`$, $`1-\varepsilon\cos50t`$, $`2`$ the current rises by $`1.0507\cdot10^{-4}\,\varepsilon^2+O(\varepsilon^3)`$, about $`0.019\,\varepsilon^2`$ per cent. That there is no term of first order in $`\varepsilon`$ is known: Katz, Kriecherbauer, Grüne and Margaliot proved it for periodic master equations ([arXiv 2307.03568](https://arxiv.org/abs/2307.03568), Corollary 11). Zhou has positive second-order gains in the modified averaged model.

**Additions by the referee.** *Status: written by the referee, checked by one other AI session. Not in Lean.*

* Running the schedule backwards in time does not change the current, for any length. This rests on a known idea, the reversibility of production lines (Muth 1979 and later papers), and we do not claim it as new. So for fast rhythms only even powers of $`T`$ occur.
* With rate $`10^6`$ on every added bond, the example of result 5 also gives a gain for every length: there the entry and the third hop vary.

**Which bonds can gain.** *Results 9 to 14 were added later. Status: AI-generated, read by one AI referee, no human review. Result 13 and the larger gains in result 14 were found by that referee; result 13 was checked by hand by one other AI session only. Not in Lean.*

**9. Every pair of bonds can gain.** For every $`L\ge3`$ and every pair of bonds there are suitable constant rates, in general unequal, around which varying just these two rates raises the current. The variations are small, and how small is not estimated. Partly computer-assisted: the proof is on paper, with four exact computations for three sites.

**10. Three sites, all rates vary.** With $`A_0,\dots,A_3`$ the average rates and any amplitude,

```math
J_{\mathrm{per}}\le\frac{2A_0+3A_1+3A_2+2A_3}{28}.
```

So if the four averages are equal, timing never helps. Computer-assisted, in exact fractions. The method, a storage function with a polynomial certificate, is known.

**11. One hop inside the line varies alone.** (a) No gain, for any amplitude, at nine sets of constant rates with three sites, and at equal rates with four sites. (b) Small variations always lose, for all constant rates, with up to four sites. Both are computer-assisted and exact. In (b), how small is not estimated. The general statement is open.

**12. Small variations around equal rates** always lose, for two to five sites, unless all bonds vary by the same function. In that case nothing changes. Computer-assisted, exact; how small is not estimated. This is why result 9 needs unequal rates, at least up to five sites.

**13. One store, and one common rhythm.** (a) A single store with room for any number $`C`$ of particles never gains, even if both the entry and the exit vary. (b) In a line of any length nothing is gained if all rates except the entry follow one common rhythm, or all except the exit. Both follow from the argument of result 4 after a change of clock. The case $`C=1`$ of (a) is known: it is the case of one site in result 3, and Fond and Ross ([1978](https://doi.org/10.1002/nav.3800250310), abstract only) treated rates that alternate at random. For constant service, (a) is close to work of Chang, Chao and Pinedo. We do not claim that (a) or (b) is new.

**14. The gain does not die out in long lines.** Some schedule gains more than 0.22 % for every $`L\ge4`$, some more than 0.32 % for every $`L\ge5`$, and some more than 0.38 % for every $`L\ge6`$. Computer-assisted: exact fractions for the first, rigorous rounding for the other two. The schedules use short, high pulses.

## Why it works

*Where a gain comes from.* This is a picture, not a proof. In phase 1 the entry is open and the way from site 2 to site 3 is almost shut. Sites 1 and 2 fill up. In phase 2 the entry is almost shut and they empty. The fast hop between them turns the two sites into a small store. The period must be short, or the store is full before the phase ends.

*How a gain is certified.* For three sites there are eight configurations. The map that takes the probabilities through one period is a matrix of size eight. One program bounds it from below with exact fractions and finds the periodic state, with an error bound. A second one uses interval arithmetic and an inequality that needs no periodic state. The gain is four parts in ten thousand, and the rounding errors are far smaller.

*Every length.* If the added bonds are very fast, site 4 is almost always empty. So the first three sites hardly notice the rest of the line. The error is at most $`3.1\cdot10^{-6}`$, for every length at once. This is much less than the gain.

*Two sites.* After a hop from site 1 to site 2, the next such hop needs one entry and one exit, in either order. This turns the question into an inequality about points on a circle. We take a worst case, write down the conditions it must satisfy, and show that they allow no gain.

*Entry only.* Fix the random clocks of all other bonds. The number of entries is then the largest number of disjoint paths that can be drawn through the space-time picture of the process. Such numbers are matroid ranks. "Parallel" elements of a matroid form classes, and this makes the second derivative of the average minus a sum of squares. So the current is concave in the entry rate, and levelling the rate cannot lower the current.

*Entry and exit in a long line.* Let entries and exits be rare. An extra entry helps a later exit if the line was empty. An extra exit helps a later entry if the line was full. Each helps only after the time a particle, or a gap, needs to cross the line. Two entries in a row hinder each other only for a short time if the first hop is fast. So it pays to let entry and exit take turns.

*Three sites with equal averages.* We look for a quantity, computed from the eight probabilities, that rises at least as fast as the current exceeds its bound. Over one period this quantity returns to its value, so on average the current stays below the bound. The computer finds such a quantity, a polynomial of degree five, and a program proves the inequality in exact fractions.

## What is open

* **C1.** Can one varying hop rate, inside the line, ever help? We think not. It is excluded for two sites, for small variations with up to four sites, and for any amplitude at some fixed rates (result 11).
* **C3.** If all average rates are equal, is there never a gain? This is proved for two and three sites, and for small variations with up to five (results 3, 10 and 12). For longer lines it is open.
* **C4.** How large can the gain be, and does the best gain keep growing with the length? Our searches reached 0.11 %, 0.23 %, 0.33 %, 0.38 % and 0.39 % for three to seven sites. The proved upper bounds are far above that.
* **C5.** That every pair of bonds can help is now proved (result 9). Open: for which constant rates does a given pair help, and how much?

C2, our guess that entry and exit together never help, is false. See [CONJECTURES.md](CONJECTURES.md) for the evidence.

## Credit

* **The question** is suggested by R. Massas and M. Margaliot, who also have the theorem for the ribosome flow model. R. Ofir, T. Kriecherbauer, L. Grüne and M. Margaliot ([arXiv 2210.10404](https://arxiv.org/abs/2210.10404)) had earlier treated several cases of that model.
* **No first-order gain in the amplitude:** Katz, Kriecherbauer, Grüne and Margaliot.
* **The same pattern (none, none, gain) in a modified averaged model:** Zhou.
* **Matroid rank to concavity:** Dughmi, Roughgarden and Yan.
* **One site:** Massas and Margaliot; Svoronos and Green; Chang, Chao and Pinedo.
* **One store with both rates varying:** S. Fond and S. M. Ross (1978) for one place, with rates that alternate at random; Chang, Chao and Pinedo for a finite buffer and constant service. We read only the abstracts.
* **Storage functions:** D. Angeli, R. Amrit and J. B. Rawlings (2012) use them to show that steady operation is best on average. We saw only the title.
* **Polynomial bounds on time averages:** I. Tobasco, D. Goluskin and C. R. Doering ([arXiv 1705.07096](https://arxiv.org/abs/1705.07096)), and C. R. Doering and A. McMillan for periodically driven systems ([arXiv 2008.07856](https://arxiv.org/abs/2008.07856)). We read the abstracts.
* **Steady current at constant equal rates:** Derrida, Evans, Hakim and Pasquier (1993).

We found no earlier statement of results 1, 2, 5, 6, 9 to 12 and 14 or of the two-site case, as of 24 December 2026. This does not show that none exists. See [PRIOR_WORK.md](PRIOR_WORK.md).

## Limits

* These are statements about a mathematical model. They are not advice for cells, for medicine or for roads.
* The gains are tiny. A rhythm chosen without care usually lowers the current.
* The schedules with gains of 0.11 to 0.39 % come from searches. Programs compute each gain with rigorous bounds, but nothing shows that they are the largest.
* Results 9, 11 (b) and 12 are about small variations only. How small is not estimated. For result 14, the rate needed on the added bonds is not estimated.

## Who did what

* An AI agent (Claude) wrote the statements, the proofs in sections 0 to 7 of [proof.md](proof.md) and the first programs.
* One fresh AI referee (Claude) read them. The [report](audit/AUDIT.md) is published here in an edited form. The referee also found the example with varying entry and exit, and wrote sections 8 and 9.
* The AI session that built this page checked sections 8 and 9 and wrote further programs. No referee has read its additions; they are marked in proof.md.
* A separate AI audit looked for prior work.
* The part on which bonds can gain (results 9 to 14, sections 10 to 15 of proof.md) came later. An AI agent (Claude) wrote the proofs and programs. One fresh AI referee (Claude) read them. This [second report](audit/AUDIT-which-bonds.md) is published here in an edited form. The referee also found result 13 and the schedules behind the larger gains in result 14. One other AI session checked result 13 by hand. Another separate AI audit looked for prior work. The AI session that added this part to the page wrote out result 13 in full and wrote the program `one_store.py`; no referee has read that.
* No human has read the proofs. They have not been re-checked on our other machine yet.

## Running the checks

From this folder, run `bash verify.sh`. It needs Python 3.10 or newer with numpy, scipy, sympy, networkx, mpmath and python-flint, and no network. It takes about two minutes. `bash verify.sh full` takes about three minutes and 350 MB of memory. It also runs the part of Theorem 13 with four sites, and one slow altered statement for the bound $`4/3`$.

| Statement | Programs in `checks/` |
|---|---|
| Example with three sites (Theorem 1) | `cert_L3.py`, `cert2_L3.py` (needed by the proof); `nonneg_bounds.py`, `three_site_example.py`; `draw_picture.py` draws the picture |
| Every length (Theorem 2) | `cert_L3.py` (needed by the proof); `check_ext.py` |
| Two sites (Theorem 3) | `check_L2.py`, `check_ext.py` (tests; the proof is on paper) |
| Entry only or exit only (Theorem 4) | `check_entry.py` (test; the proof is on paper) |
| Entry and exit together (Example 4a, Theorem 8) | `certify_entry_exit.py` with `nonneg_bounds.py` (needed by the proof) |
| Upper bound $`4/3`$ (Theorem 5) | `ceil3.py` (needed by the proof) |
| Fast and small rhythms (Theorem 6, Proposition 7) | `cert_small.py` (needed by the proof of Proposition 7); `check_ext.py` |
| Time reversal (Theorem 9) | `time_reversal.py` (test; the proof is on paper) |
| Every pair of bonds (Theorem 10) | `two_bonds_exact.py` (needed by the proof); `two_bonds_check.py` |
| Three sites, and one hop at fixed rates (Theorems 11 and 12) | `storage_certificates.py` with the files in `checks/certificates/` (needed by the proof); `storage_check.py` |
| One hop, small variations (Theorem 13) | `one_inner_bond_exact.py` (needed by the proof); `one_inner_bond_check.py`; with four sites only in `verify.sh full` |
| Small variations around equal rates (Theorem 14) | `equal_rates_exact.py` (needed by the proof); `equal_rates_check.py` |
| One store, one common rhythm (Theorem 15) | `one_store.py` (test; the proof is on paper) |
| Gains for long lines (Proposition 16) | `pulses_exact.py`, `pulses_ball.py` with `pulses.json` (needed by the proof); `pulses_check.py`, `pulses_ball_check.py` |
| Larger gains found by search | `searched_examples.py`, `pulses_ball.py` |

`check_ext_core.py` is a small library for two of the tests. The first two programs share no code, and neither shares code with `nonneg_bounds.py` or `three_site_example.py`. The script also changes statements on purpose and makes sure that the programs reject them.
