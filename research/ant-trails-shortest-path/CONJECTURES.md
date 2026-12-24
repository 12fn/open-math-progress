# Open questions and conjectures

*AI-generated, no human review. Nothing on this page is proved.* The notation is that of [proof.md](proof.md). "Evidence" means computer runs in floating point, unless a theorem is named. The runs were repeated for this page unless the text says otherwise.

**A slow fall is not evidence of a trap.** Under additive growth the share of the best path can fall over many powers of ten in time and then recover. The referee saw a share fall to $`10^{-187}`$ and come back. Runs that are still falling at the end are therefore listed as undecided.

1. **Constant inflow on acyclic graphs, every $`\delta`$: does the flow always converge to the unique best path?** Open.
   * Proved: for $`\delta`$ near 1 (Theorem D), and for every $`\delta`$ when the best path meets the rest only at s and d (Theorem E1).
   * Evidence: 200,000 random runs on acyclic graphs without a failure. Random starts are weak evidence here. On graphs with cycles they found no failure either, although failures exist (next item).
   * An argument that looks only at the best path cannot work for every $`\delta`$. A drive from outside that alternates with period 2 beats it at a single vertex. (Found by the author's program, not checked again.)

2. **Constant inflow, directed cycles that lose ants: which losses are enough for a given $`\delta`$?** Open. That every cycle loses *something* is not enough.
   * Known: [Theorem L](proof-lossy-cycle.md) gives a failure for every $`\delta`$, with losses of order $`(1-\delta)^2/10`$ and ants inside at time 0. Theorem D gives convergence for fixed losses and $`\delta`$ close enough to 1.
   * 620,000 random networks and starts, showed no failure. In 420,000 of them cycles were allowed. A junction lost either nothing or between 1 and 70 percent. A hill climb looked for slow cases, and the 17 networks where it ended all recover to a share above 0.99. (The climb itself was run once by the author's program and not repeated.) Structured starts do fail. So these runs say how rare the failure is among random starts, not that it is absent.

3. **Additive growth on acyclic graphs, every $`\delta`$: convergence to the unique shortest path.** Theorem F1 proves it when the shortest path meets the rest only at s and d.
   * Evidence: moderate. In 4,000 random runs on acyclic graphs only 253 passed a share of 0.999 within 100,000 steps, because convergence is so slow. In 8 the share fell at some stage. Followed to 30 million steps, all 8 turned upward.
   * Slow falls over many decades of time occur and turn upward later.

4. **Speed under additive growth.** For graphs as in Theorem F1, $`1-\text{share}`$ falls like $`t^{-2j/(\Gamma_a+2j)}`$ with $`\Gamma_a=4/(1-\delta)+2(k-1)`$, where $`k`$ is the length of the shortest path and $`j`$ the number of extra edges of the next path. Evidence: it matches 6 of 6 runs, and there is a heuristic derivation after Theorem F1.

5. **Traps arise from ordinary starts.** On graphs with a pair of edges u→x, x→u, a positive fraction of random starts with no ants inside is trapped under additive growth, if the starting scents are spread widely enough.
   * Evidence: moderate. On the six-vertex graph H we took mirror-symmetric starts with scaled scent log-uniform between $`e^{-6}`$ and $`e^9`$, $`\alpha`$ log-uniform between $`e^{-9}`$ and $`e^2`$ and $`f_0=b_0=1`$. In 30, 44, 62, 74 and 65 of 2,000 runs ($`\delta=0.1,0.3,0.5,0.7,0.9`$) the share stayed below $`10^{-6}`$ from step 750 to step 1,500. That is 1.5 to 3.7 percent. Some of these may still recover.
   * With scaled scent in $`[0.1,10]`$ none was trapped in our runs (1,200 runs).
   * One start with scaled scent between $`1/30`$ and 30, found by the referee, looks trapped up to step 300 million (`checks/starts.cpp`, `far`). Not proved.
   * Proved: only the starts of Theorems I1 and I2 and the four certified ones.

6. **The trap can grow without tuning.** If the two groups in the loop are not balanced, the logarithm of the scent at the entry swings with an amplitude that grows about like $`t^p`$ with $`p=3\varepsilon/(3\varepsilon+4)`$, $`\varepsilon=1-\delta`$. Evidence: weak. One run at $`\varepsilon=0.964`$ showed 0.45 to 0.5 where the formula gives 0.42. (Seen by the author's program, not checked again.)

7. **Theorem I2 for every $`\alpha>0`$.** The trap without ants inside at the start should exist for every $`\alpha`$, not only for small $`\alpha`$. Evidence: weak to moderate. Runs at $`\alpha=1`$, $`\delta=0.5`$ head into the trap. (Seen by the author's program, not certified and not checked again.)

8. **Ties.** If several paths tie for best, the set of tied steady states attracts nearby starts. Evidence: 20,000 random tie states showed no eigenvalue outside the unit disc. Theorem E3 proves convergence when the tied paths meet the rest only at s and d.

9. **Multiplicative growth: for which growth factors $`A`$ and which graphs does the flow find the shortest path?** Open. "For every $`A>1`$ on every graph" is not true.
   * Known: [Theorem N](proof-multiplicative.md) gives a failure for every $`\delta`$ on a graph with a directed cycle, for $`A`$ up to about $`1+(1-\delta)^2/48`$ and with ants inside at time 0. Theorem E4 gives convergence for every $`A`$ when the shortest path meets the rest only at s and d.
   * Open: larger $`A`$ on graphs with directed cycles, among them the paper's $`\delta=0.9`$, $`A=1.1`$, and acyclic graphs outside E4.
   * Evidence: in 60,000 random runs 59,930 converged, and in the other 70 the share was still rising. As in item 2, this says how rare the failure is among random starts, not that it is absent.

**Is H the smallest example?** The referee looked at smaller graphs under additive growth. With 4 vertices there was no trap in 100,000 runs. With 5 vertices no persistent trap was found in 400,000 runs, but this is not settled: 44 runs ended with a share below $`10^{-15}`$, the referee followed 16 of them, 15 turned upward and one was still falling slowly. These are the referee's numbers. We did not repeat them.
