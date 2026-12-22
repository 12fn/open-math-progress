# SOUND WITH FIXES

> *This report was written on an earlier draft. Its required corrections have been applied since. Some files it names were working files and are not published here; `RESULT.md` is now `README.md`.*
>
> *This is the first referee's report. `EXTENSION.md` is now [every-network.md](../every-network.md). The [second report](SECOND-AUDIT.md) found that the authors themselves announced the failure of Conjecture 1 in 2021. It therefore replaces fixes F1, F2, F3 and F5 below, which were not applied as written, and amends F4. In particular the sentence in F2 that the authors do not mention the conjecture is not true of the journal version. Passages in square brackets shorten the original.*

The mathematics is right, the Lean is right, and Conjecture 1 is false both as printed and as its authors meant it. The fixes concern credit, scope and internal wording. The credit fix is mandatory: a 2021 paper by the same authors already implies the refutation in a few lines.

## 1. Does it refute the conjecture as stated and as intended?

Yes to both. I read the published 2020 PDF.

* **Quote and definitions.** The quotation is accurate (p. 1315). The definitions of (20), `w` and the phase agree with the use made of them.
* **Admissibility.** Assumption 1 asks for positive cures and nonnegative rates, with cure limits neither 0 nor infinite. Assumption 2 asks for `0 <= v_i(0) <= v_inf,i` with some `v_i(0) > 0`. Assumption 3 asks for `B` symmetric and irreducible, also in the limit. The two-node example meets all three along the whole sequence.
* **This is not an unintended reading.** Section 6.3 is called "Impact of general initial viral states". Its experiment uses seeds that are, in the paper's words, "neither parallel to the steady-state `v_inf` nor small". It says the approximation "does not converge point-wise" for such seeds (p. 1315) and then conjectures convergence of the integral "for general initial viral states". A seed off the `v_inf` direction is the intended case.
* **Why the authors believed it.** Their numerics measured something else. The statistic `V` is a time *average* over `[0, t_conv]`, and `t_conv` grows like `1/(R0-1)`. Figure 2 shows `V` falling linearly in `R0-1`, which is what one gets when the un-averaged integral tends to a nonzero constant. Their own data fit the refutation.
* **Weaker version they may have meant.** The time-averaged error tends to 0. That is true on every network (EXTENSION.md, Theorem D). The sentence before the conjecture speaks of "the L2-norm", which could also suggest integrating the *squared* error over time. That version is false too: on the two-node example the squared error integrates to at least `1/(8(1+r))`, which tends to `1/16`. It holds only for asymptotically parallel seeds.
* **Failure is generic.** Part IV of proof.md alone kills the conjecture on *every* network for *every* seed that is not asymptotically parallel to `v_inf`. RESULT.md undersells this by presenting a two-node curiosity.

## 2. The proof

I checked Parts I to IV line by line and found no error: the value `3/8 = 1/4 + 1/8`, the limit exchanges, the general regular formula, the criterion (including seed fractions tending to 0 or 1) and the Part IV bound.

My own code (`nimfa_check.py`) solves the full equations. At `R0-1 = 1e-1, ..., 1e-4` the two-node integral is 0.343063, 0.370893, 0.374515, 0.374944. The all-equal matrix with loops gives 0.475123, 0.497500, 0.499750, 0.499975. C5, C6, K4 and Petersen with random and one-node seeds match Part III, with errors shrinking in proportion to `R0-1`.

## 3. Lean and verify.sh

On a scratch copy `verify.sh` passes, rebuilding the Lean from source. The nine terminal theorems use only `propext`, `Classical.choice` and `Quot.sound`.

**Proved in Lean:** for the two-node system with `r_n = 1+1/(n+1)` and seed `(a,0)`, a global solution exists in the box, the specialised hypotheses hold, (20) has the stated form, the error is integrable, its integral is at least `1/(2(1+r_n))`, and it does not tend to 0. **Not in Lean:** the conjecture for general matrices, `3/8`, and Parts II to IV. RESULT.md says this honestly.

**The rejection tests can fail.** I tampered with scratch copies:

| tampering | outcome |
|---|---|
| certificate checker made to accept everything | `mutate.py` exits 1 |
| Lean mutation replaced by a no-op | `check.sh` exits 1 |
| Lean mutation replaced by an added true theorem | `check.sh` exits 1 ("Unexpectedly accepted") |
| `sorry` placed in the Lean source | `check.sh` exits 1 |

## 4. Prior work

arXiv:2102.13151, Theorem 4 (Prasse, Devriendt, Van Mieghem; published in Chaos 31 (2021), 063115) solves the equations in closed form when all `beta_ij` are equal, diagonal included. Nothing in Assumptions 1 to 3 of the 2020 paper forbids a positive diagonal. With `N=2`, `beta=r/2` and seed `(a,0)` I confirm that the normalised error is `(1/2)e^{-(1+(r-1)/2)t} sech((r-1)t/2)`, with integral tending to `1/2`. **So the refutation as written follows from that theorem.** PRIOR_WORK.md works this out, but RESULT.md leaves it to line 45 and calls it "a different counterexample". New here, as far as the folder's search shows: the observation itself, a loopless example, `3/8`, the regular-network formula, the general obstruction and the Lean proof.

# Required fixes

**F1. RESULT.md line 3.** Replace with:

> **Verdict — false, both as written and for the general initial states it was meant to cover.** On every network satisfying the assumptions, any sequence of seeds that does not become parallel to $`v_\infty`$ keeps the integral away from zero (Part IV of the proof). A negative answer already follows in a few lines from the closed-form solution of [Prasse, Devriendt and Van Mieghem (2021), Theorem 4](https://arxiv.org/pdf/2102.13151#page=15), for equal infection rates including self-infection, where the integral can tend to $`1/2`$. We give an example without self-infection. On two nodes joined by one undirected edge the integral tends to **$`3/8`$**. A lower bound tending to $`1/4`$ already disproves the conjecture and is verified in Lean 4.

**F2. RESULT.md line 45.** Replace with:

> The refutation is implied by earlier work of the same group. [Prasse, Devriendt and Van Mieghem, Chaos 31 (2021), 063115](https://doi.org/10.1063/5.0048779), [Theorem 4](https://arxiv.org/pdf/2102.13151#page=15), solve the equations exactly when all infection rates are equal, including self-infection. Assumptions 1 to 3 allow self-infection. For two nodes with one initially infected, their formula gives an integral tending to $`1/2`$. They do not mention the integral conjecture. The 2020 paper itself notes that the approximation does not converge pointwise for general initial states. What we add is the example without self-infection, its exact limit $`3/8`$, the formula for networks with equal row sums, the obstruction for general networks, and the Lean proof. The recent [prevalence decay proof](https://arxiv.org/abs/2612.34343) addresses a different conjecture, at or below threshold.

**F3. RESULT.md line 47.** Replace with:

> A search on December 22, 2026 found no explicit resolution of the quoted integral conjecture. Coverage is incomplete, partly because of rate limits on OpenAlex and GitHub web search. We make no claim of priority. The accompanying prior-work report gives the overlap and the search limits.

**F4. RESULT.md, new paragraph after line 29.** Insert:

> **What the original numerics measured.** The experiments in Section 6 of the 2020 paper use the error averaged over the time needed to come close to the steady state. That time grows like $`1/(R_0-1)`$. The average therefore tends to zero even when the integral tends to a positive constant, and the reported linear decrease in $`R_0-1`$ is consistent with the failure of Conjecture 1.

**F5. PRIOR_WORK.md line 3.** Replace with:

> Search date 22 December 2026 UTC. I found no explicit settlement of **the displayed 2020 integral conjecture**. A negative answer does follow by a short argument from Theorem 4 of Prasse, Devriendt and Van Mieghem (2021), as explained below. This is a search report, not a priority claim.

**F6. PRIOR_WORK.md, other lines.**

* Line 8: replace "Appendix F](https://arxiv.org/pdf/2102.13151#page=15) give" with "Appendix F](https://arxiv.org/pdf/2102.13151#page=15), published as [Chaos 31 (2021), 063115](https://doi.org/10.1063/5.0048779), give". Replace "Thus their solution already implies a counterexample" with "Assumptions 1 to 3 allow self-infection, so their solution already disproves the conjecture as stated,".
* Line 17: "## Recheck scope" becomes "## Search scope".
* [Three further changes to the wording of the search report.]

**F7. CONJECTURES.md line 3.** [A change of wording, and:] Replace the last sentence with:

> The case of general networks is treated in a separate note.

**F8.** [Concerns internal working files.]

**F9. RESULT.md line 29, if EXTENSION.md is adopted.** Append:

> Adding that premise would not save the conjecture. On a network with unequal row sums and equal curing rates the integral stays away from zero even for a seed exactly parallel to $`v_\infty`$. On the path with three nodes and $`v(0)=p\,v_\infty`$ it tends to $`(1-p)(3-2\sqrt2)/2`$.

# Optional remarks

1. Several certificate mutations (curing, adjacency, seed, equilibrium) are rejected by comparison with hard-coded values. They show the checker reads its fields, not that the mathematics is tight. The Lean mutation carries the weight.
2. proof.md line 133, "This argument gives necessity only outside the class of Part III", reads oddly. Suggested: "For networks outside the class of Part III this argument gives a necessary condition, not a sufficient one."
3. `(a,0)` lies on the boundary of the admissible box. One sentence could say that interior seeds fail too, by Part IV.

# Extension (separate file)

EXTENSION.md, with full proofs on paper and numerical checks, gives:

* the exact limit of the integral on every network, for seeds that are a non-vanishing fraction of the steady state;
* a criterion: unless the limiting network has equal cures and equal row sums, the integral tends to 0 only for seeds that already converge to the steady state. [This settles a question left open in the draft];
* the true replacements: the time average always tends to 0, and the squared error integrates to 0 exactly for asymptotically parallel seeds, if the seed fraction is not too small;
* **a problem with the 2020 paper's Theorem 3.** For unequal cures and seeds `v(0) = c v_inf` with `c -> 0`, the uniform bound of order `R0-1` fails by a factor `log(1/c)`, and for extremely small `c` the error does not tend to 0. Lemma 11 uses a constant that blows up as `c -> 0`. [The referee asked for an independent check of this point. The second report is that check.]

# Not checked

* **Novelty of anything in EXTENSION.md.** I could not run web searches in this session.
* A second reader for EXTENSION.md. I wrote and checked it myself; none of it is in Lean.
* Most links and all catalogue and search claims in PRIOR_WORK.md. I confirmed only arXiv:2102.13151 and its Chaos reference, the existence and title of arXiv:2612.34343, and that Crossref lists no correction to the 2020 paper.
* The Prasse thesis, the literature citing the 2020 paper, and the IFAC 2020 talk.
* Mathlib and the Lean kernel themselves.

# Files here

`nimfa_check.py` with `nimfa_check.log`: integrals and limits. `extra_checks.py` with `extra_checks.log`: solver cross-check, time average, squared error, and the Theorem 3 test.
