# Extension: the paper's "n = ∞" reward bounds every finite n, and is the limit

*[Written by the AI referee. Not independently reviewed. The reference to the list of open questions now points to `CONJECTURES.md`, and formulas were put in GitHub's format.]*

This is separate from the audit and is not part of the package. It has had no independent review and no novelty search. Notation is that of proof.md: a = γ, b = 1−a, d = b/a, partial observation (Case II), and every change is charged c.

Wang, Nazarathy and Taimre treat large n through an approximate model labelled n = ∞, in which every switch lands on a channel in steady state. Within their timer policies it gives reward 1 − c(1−γ)/γ² for c<γ² and γ for c≥γ². Write G(c) = 1 − b·min(c,a²)/a² for this number.

**Theorem.** Let V_n(c) be the best long-run average reward over all admissible policies with n partly observed channels, n≥2.

1. V_n(c) ≤ G(c) for every n and every c≥0, even with limsup in the objective.
2. For 0≤c<a²,

   G(c) − V_n(c) ≤ (b/a²) · n/(n−1) · [ c/n + (1−c/a²)·a·log n/(n−1) ].

   Hence V_n(c) → G(c), with error O(log n / n). For c≥a², V_n(c)=a=G(c).
3. In the n = ∞ model itself, the rules found in the paper are optimal among all policies.

## Proof of 1

At c=0 the claim is V_n ≤ 1. Let c>0 and assume E N_T finite, since otherwise the value is −∞. Put h = min(c/a, a) and use the bias

  B = h [ x + Σ_{j hidden} (p_j − a)^+ ].

Along the flow each term (p_j−a)^+ decays at relative rate 1/a. Reward plus drift is therefore

- at x=0: h − (h/a) Σ (p_j−a)^+,
- at x=1: 1 − h d − (h/a) Σ (p_j−a)^+.

Now 1−hd = 1 − b·min(c,a²)/a² = G. Also h ≤ 1−hd, because h(1+d) = h/a ≤ 1. So waiting never exceeds G. A change from state x to a channel with belief p moves the expected bias by

  h[ p − x + (x−a)^+ − (p−a)^+ ] = h[ min(p,a) − min(x,a) ] ≤ h a ≤ c.

Identity (3) of proof.md, applied to n channels, gives E R_T ≤ G·T + O(1). ∎

At h=a this is the package's high-cost potential. The same function handles all costs.

## Proof of 2

Let 0≤c<a², so h=c/a. Fix σ>0 and put ε = a·e^{−σ/a} < a. Use a cool-off rule: whenever the selected channel is bad, move to the channel left longest ago, provided it was left at least σ ago. Count time 0 as a departure from every channel. A channel is entered at most once in any interval shorter than σ, so changes are locally finite.

Every hidden belief is at least a−ε at the moment of entry. The rule leaves only bad channels, so beliefs above a come only from the initial state, and their total contribution to the slack is bounded. The other slacks in identity (3) are:

- each change: c − h·min(p,a) ≤ hε,
- waiting at x=0 with no eligible channel: at most G−h = 1−c/a² per unit time,
- waiting at x=1: none.

*Number of changes.* Each change finds a good channel with conditional probability at least a−ε, and then stays there for a mean time 1/d. At most one such stay is cut off at T, so (a−ε)·E N_T ≤ dT+1. The change rate is at most ν = d/(a−ε).

*Forced waiting.* If the rule waits in a bad channel at time t>σ, all n−1 other channels were left during (t−σ,t]. That takes at least n−1 changes. Hence the forced waiting time up to T is at most σ + σN_T/(n−1), a long-run fraction of at most σν/(n−1).

The average loss is at most ν[ hε + (1−c/a²)σ/(n−1) ]. Taking σ = a·log n gives ε = a/n and the stated bound. For c≥a², staying earns a. ∎

## Proof of 3

In that model every hidden belief equals a. Use B = h x with h = min(c/a, a). The inequalities above hold with all p_j = a. For c<a², switching at once whenever bad has zero slack, and the number of tries at one instant is geometric. For c≥a², staying has zero slack. ∎

## Numerical check

- cooloff_large_n.py simulates the rule for n = 3, 10, 30, 100, 1000 at three (γ,c). All 15 values lie between the two bounds within three standard errors. At γ=.4, c=.6γ² it gives .4682, .6099, .6398, .6400, .6397 against G=.64.
- three_channels.py solves n=3 on a time grid for γ in {.4,.7} and four costs. The values lie between the two-channel optimum and G below the cutoff, and equal γ above it.

## Evidence only, not proved

In the eight n=3 runs, leaving a good channel never paid (smallest loss c, up to numerical error), and whenever switching from bad was optimal the higher-belief channel was the better choice. The belief at which switching starts may fall slightly as the other hidden belief rises, but only by one or two grid cells, so I draw no conclusion about that. Reproduce with three_channels.py. This bears on question 2 in [CONJECTURES.md](../CONJECTURES.md). It does not answer it.
