SOUND WITH FIXES

*[This report was written on an earlier draft. Its corrections have been applied since. Some files it names are not published, and `RESULT.md` is now `README.md`. The commands `make check` and `make certificates` are now `verify.sh`. For publication, formulas were put in GitHub's format, and internal working terms and file names were replaced by the notes in square brackets below. Nothing else was changed.]*

The mathematics holds. I could not break either theorem, the cutoff, or the zero-cost statement. Every required fix is about credit, wording or packaging. No proof step has to change.

Notation: a = γ, b = 1−a, d = b/a.

## Why I believe it

**The [question] is right.** I read arXiv v2 (PDF and TeX source).

- Both quotes are accurate. The first is in §2 and §3 ("Nevertheless, we conjecture that π* is optimal in Case I for any n"). The second is in §6 ("We conjecture that for n = 2 call-gapping ... is optimal in the case of partial observation"), right after a sentence about "the class of all possible policies".
- The model (rates 1 and 1/γ−1), the liminf objective, the charge c per change and the two information cases match §2.
- The two conjectures are separate and are treated separately. Neither has been replaced by a weaker statement. The package's policy class is larger than the uniformized MDP of §3.
- I recomputed the timer reward by my own renewal argument. It agrees with the paper's (15) and with the package's γ+2γ(1−γ)r/(2−γ+γr²) to 1e-14 on up to 3000 random (γ,c). The r-form of (2) is exact: multiply (2) by r² and put τ = −γ log r.

**proof.md, line by line.** I rederived every displayed formula by hand.

- *Full observation.* The jump identity is right, including the use of the old index for natural jumps and post-jump states for interventions. Each intervention adds hδ−c ≤ 0. The bound applies to limsup, so liminf causes no trouble.
- *Identity (3).* The integrand on the selected chain is predictable and bounded. Inclusion of the l-th change is decided before the new state is seen, so the conditional mean Sh−h is legitimate for randomized, history-dependent rules. Summation needs E N_T finite. The infinite case gives −∞ when c>0. Both biases are bounded, so the end terms vanish after division by T.
- *Many or accumulating switches.* Each is charged at least its potential gain. At c=0 the pathwise bound by max(X1,X2) covers them.
- *Belief process.* The hidden chain is independent of the continuing observed path given the history at entry. A switch time adds no information about the hidden chain. A dropped channel's belief restarts at its last observed state. This is correct, including for switches triggered by a failure.
- *Leaving good.* D(1) = k[b+a(1−r)²] ≥ bk ≥ h1′, and the slack at p=1 is exactly c. Correct, including on (a,1], which is reached only after leaving a good channel or from the initial state.
- *Join at q.* Values and first derivatives agree. The value match is exactly (4), i.e. equation (2).
- *Root.* The derivative sign a·m(1−r²) − b log r (m−a r²) > 0 is right, Φ(0)=0 and Φ(1)=a², so there is exactly one root in (0,1).
- *Cutoff a² for every n≥2.* The switch increment is a[min(p,a)−min(x,a)] ≤ a². Correct at equality and at the kink.
- *Zero cost.* The mesh rule, the strict loss ε/L and the instantaneous loop are all correct.

**My own numerics** (programs beside this file, output in results.log).

| Test | Outcome |
|---|---|
| Case I, labelled chain, n=2..5, 5 values of γ, 9 costs including 0, 1e-4, γ², γ±0.001, γ (180 cases) | Linear program and value iteration both match the formula (errors 5e-15 and 4e-13). The optimal action is as claimed everywhere |
| Case II, n=2, belief grid on the exact orbits, any switches allowed, γ in {.15,.4,.7,.92}, c/γ² in {0,.02,.3,.7,.98,1,1.02,1/γ} | Never exceeds the formula and converges to it (extrapolated error at most 5e-5, usually below 1e-6). Switching from bad is a threshold at q within grid resolution. Leaving good never gains; its smallest loss is exactly c, as the proof says. At c=0 it is a tie |
| Simulation of the claimed rule (5 cases) | All within 1 standard error of the formula |
| Mesh rule at c=0 | Loss against the best channel falls 0.023, 0.0078, 0.0025 at horizons 50, 200, 800 (γ=.4) |

**Lean and shipped checks, on a scratch copy.**

- `make check` passes under a 4 GB cap. All 17 axiom reports list only propext, Classical.choice and Quot.sound. There is no sorry, admit, native_decide or added axiom.
- The four shipped rejection tests really fail for the stated reason. `make certificates` reproduces full.json byte for byte.
- I added 84 changes of size 1e-12 to gains, biases and switch rates, a dropped row and a dropped state. All were rejected.
- I added three Lean mutations (margin on leaving good, margin on leaving bad, exponent in Φ). All fail to compile.
- restate_tail.lean compiles. It derives a positive root of the paper's equation (2) in its original τ form from `threshold`, and unpacks `System` into plain derivatives and inequalities.

**What Lean covers.** For all 0<a<1 and 0<c<a²: a unique r in (0,1) with Φ(r)=a²−c, and functions f,g on [0,1] with true derivatives satisfying the generator and switching inequalities with gain a+2(1−a)rk, with equality for the claimed action. It also covers three scalar inequalities: `full_flow`, `full_jump`, `costly_jump`. It does **not** cover any stochastic process, the average reward, beliefs, attainment, boundedness of f and g as a stated conclusion, the waiting inequality in the high-cost case, or anything at c=0. RESULT.md and faithfulness.md say most of this. One phrase overreaches (fix 5).

## Required fixes

**1. RESULT.md, "Sharp cutoff": the threshold γ² is the authors'.** Theorem 2.2 states it for every n≥2 against their two timer families. Replace the first two sentences ("Under partial observation ... in that regime. The upper bound uses the sum of positive excesses of hidden beliefs above $`\gamma`$.") with:

> Theorem 2.2 of the paper states the threshold $`\gamma^2`$ for every $`n\ge2`$ when staying is compared with call-gapping and cool-off. We show it is the threshold against all policies: under partial observation with any finite $`n\ge2`$, staying is optimal exactly when $`c\ge\gamma^2`$, with reward $`\gamma`$ in that regime. The upper bound uses the sum of positive excesses of hidden beliefs above $`\gamma`$.

**2. RESULT.md, two-channel result: the reward is the authors' formula.** Replace "There is exactly one solution in $`0<r<1`$. The optimal reward is" with:

> There is exactly one solution in $`0<r<1`$. The optimal reward is the paper's expression (15) at this gap, which simplifies to

**3. RESULT.md, "Zero price": say what the paper actually writes.** Theorem 2.2 covers c=0 by the wording "unique non-negative solution", which gives τ*=0, while §2 requires τ>0. Replace "The source defines positive gaps in §2 and takes a limit in §4." with:

> At $`c=0`$ equation (2) has the solution $`\tau^*=0`$, which Theorem 2.2 allows by asking for a non-negative solution. Section 2 defines call-gapping only for $`\tau>0`$, and §4 obtains the zero-cost value as a limit $`\tau\to0`$.

Replace "Thus the limiting value in the paper is correct while a literal claim of constant-gap attainment at zero is false." with:

> Thus the paper's zero-cost value is correct as a limit, and no positive constant gap attains it.

In proof.md, item 2 of "Questions and answers", replace "The source defines a positive gap in §2 and discusses the zero-cost limit after (15) in §4." with:

> The source defines a positive gap in §2, allows the solution $`\tau^*=0`$ of equation (2) in Theorem 2.2, and discusses the zero-cost limit after (15) in §4.

**4. RESULT.md, credit paragraph: internal words and incomplete credit.** Replace the paragraph starting "The authors already computed" with:

> Wang, Nazarathy and Taimre computed the full-observation policy reward for all $`n`$, proved optimality for two fully observed channels, and reported symbolic checks through $`n=8`$. Under partial observation they derived equation (2) and the reward (15) for two channels, showed that these optimize call-gapping and cool-off, and stated the cutoff $`\gamma^2`$ against those families for every $`n\ge2`$. What is added here is the comparison with all policies. We found no later settlement. Full journal access, citation-service rate limits and incomplete indexing limit that conclusion. The accompanying prior-work report records the sources and limitations. No priority claim is made.

In proof.md, replace "and optimization within the two named partial-observation families for two channels." with:

> and, under partial observation, equation (2), the reward (15) and optimization within the two named families for two channels, together with the stated cutoff $`a^2`$ against those families for every $`n\ge2`$.

**5. RESULT.md, "Trust and scope": Lean wording.** Replace "plus local full-observation and high-price bounds" with:

> plus the pointwise full-observation inequalities and the switching inequality used at high price

**6. PRIOR_WORK.md and checks/README.md: internal words.** [The report gives replacement wording for the passages that used internal working terms. PRIOR_WORK.md has been rewritten, and the content of checks/README.md is now in README.md.]

**7. Leave the working files out of anything public.** [The report lists the working files. None is published.] RESULT.md does not need them.

## Optional remarks

- **Simultaneous changes.** §2 of the paper charges each instant t with U(t−)≠U(t). Read literally, a there-and-back change at one instant is free, and with two channels that would be a free look at the hidden one. The package charges every change, which is the only sensible reading, but it is a convention. Suggested addition after "Each change is charged, including consecutive changes at one instant." in RESULT.md: "This is our reading of the paper's cost rule, which counts instants at which the selection changes. Without it a there-and-back change would reveal the hidden channel for free."
- **A slip in the paper that this proof repairs.** §4 says f′(τ)<0 for c<γ², where f(τ)=0 is equation (2). In fact f(0)=2c and f′(0)=2c(2−γ)/γ>0. For γ=.4, c=.08, f rises from 0.160 to about 0.377 near τ=.3 before it falls. The paper's conclusion of a single root is still true, and §2.2 of proof.md proves it: r²f(τ) = (2−γ+γr²)(Φ(r)−(γ²−c)) with Φ strictly increasing. This deserves one polite sentence.
- The upper bound for c<γ² does not need uniqueness of the root. Any root gives a valid certificate.
- For c>γ² it can still pay to switch **once** from bad when the hidden belief exceeds c/γ, which only an initial state or an earlier departure from good can produce. This has no effect on the average. "Never switch" is optimal for the average, not for every transient.
- In §2.4 "the count tail" refers to the number of switches in a cycle. Saying so would help.
- RESULT.md does not say how the proof was produced or that no human has checked it. If that is the case, say so.

## Not checked

- The full text of the journal version. I read arXiv v2, the Cambridge abstract page and Crossref, which gives 37(4), 907–927.
- Prior work beyond two web searches. I did not repeat the package's search log, and `make prior` [the online search, not published] was not run.
- Low-cost optimality for three or more partly observed channels, which the package does not claim. I ran a coarse grid only, see EXTENSION.md.
- The Lean kernel and Mathlib themselves.
