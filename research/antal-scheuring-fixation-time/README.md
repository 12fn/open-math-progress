# When a single mutant takes over, how long does it take?

Start with one mutant in a population of $`N`$. If its descendants replace everyone, we call that *fixation*. How long does it take on average **among the trials in which the mutant succeeds**? Antal and Scheuring made three conjectures about this time $`T`$ in [§5, p. 17](https://arxiv.org/pdf/q-bio/0509008#page=17) ([journal p. 1940](https://webhomes.maths.ed.ac.uk/~antal/Mypapers/fixtime06.pdf#page=18)).

| Conjecture | Prediction | Answer |
|---|---|---|
| 1. $`a>c`$ and $`b<d`$ | No slower than neutral | **True at every size.** Strict for $`N\ge3`$. |
| 2. Both single mutants fix with probability above $`1/N`$ | No faster than neutral | **True through 14. False at 2494 and at every sufficiently large size.** The least failure lies between 15 and 2494. |
| 3. $`f_1<g_1`$ and $`f_{N-1}>g_{N-1}`$ | No slower than neutral | **True at every size.** Strict whenever the premise holds. The converse fails at $`N=5`$. |

**The game and the clock.** Everyone plays each other individual once, with no self-play. A player of type A earns $`a,b`$ against A and B respectively. A player of type B earns $`c,d`$. With $`i`$ players of type A, their respective total payoffs are
```math
 f_i=a(i-1)+b(N-i),\qquad g_i=ci+d(N-i-1).
```
In the table we use nonnegative payoffs and require both totals to be positive in every mixed population. One update chooses a parent in proportion to its payoff. A copy replaces a uniformly chosen individual, possibly the parent. **Even an update that changes nothing counts.** Either type can be the mutant. Their success probabilities $`\rho_A,\rho_B`$ can differ, but their conditional mean times agree. At neutrality the two types have equal fitness. Each mutant succeeds with probability $`1/N`$. The mean time on success is $`T_0=N(N-1)`$ updates.

> **AI-generated, read by three AI referees, no human review.** The [referee report](audit-opus/AUDIT.md) covers the general time bound, conjecture 3 and the population-size result. The referee also wrote the arguments for conjectures 1 and 2. A second AI referee checked those arguments and added the proof through 14 and the examples at 2494. The AI building this page reviewed both contributions and independently checked the finite results with exact arithmetic. **Re-checked on our other machine by a separate AI session** (also Claude): it read this page and its proofs, recomputed the 2494 examples and the proof through 14 with its own programs, and found no error. It worked offline and did not check quotations or citations. The wording of the second conjecture was then compared with [the preprint, p. 17](https://arxiv.org/abs/q-bio/0509008). The authors tested about 50,000 random games at each size from 2 to 100, far below the failure here.

[General bound and population size](proof.md) · [Conjectures 1 and 2 and the converse of 3](first-and-second.md) · [Prior work](PRIOR_WORK.md) · [Open questions](CONJECTURES.md) · [Lean proof guide](lean/faithfulness.md)

## Why the three tests differ

**Conjecture 1** uses the infinite-population payoff inequalities. Each type does better against its own type than the other strategy would against that same opponent. **Conjecture 3** asks whether a lone mutant of either type starts at a disadvantage in the actual population. Those tests can differ because nobody plays against themselves. For example, take $`(a,b,c,d)=(2,2,1,5/2)`$ at size three. The first test passes. Yet a lone A earns $`2+2=4`$ and each B earns $`1+5/2=7/2`$. The third test fails.

Either test makes $`g_i/f_i`$ decrease as the number of A players grows. The [proof](proof.md) works whenever that ratio is nonincreasing, even for other positive fitness functions. Individual terms in the time formula can exceed their neutral values. Pairing terms across population states gives the bound on the sum.

**A five-player example.** With $`(a,b,c,d)=(0,2,7,0)`$, the A totals are $`8,6,4,2`$ and the B totals are $`7,14,21,28`$ as $`i`$ goes from 1 to 4. Both lone mutants start ahead. The [exact formula](proof.md) gives
```math
 T=\frac{303750}{15811}\approx19.21<20,\qquad
 \rho_A=\frac{96}{15811}<\frac15.
```
So the signs in conjecture 3 are unnecessary. Antal and Scheuring already exhibited fast fixation with both types able to invade. This small example also shows why an initial advantage alone does not meet the probability test in conjecture 2.

**Conjecture 2** asks about the chance of winning the whole contest. At $`N=2494`$ take
```math
 (a,b,c,d)=(10^{-10},1,0.0005959814,0.9983794352).
```
[Exact integer comparisons](first-and-second.md) give
```math
 N\rho_A>4.88169333,\qquad N\rho_B>1.00000887,\qquad
 T/T_0<0.99999482 .
```
The difference in time is small here. In larger populations the time can fall below any chosen fraction of neutral time. For any $`\delta>0`$, at every sufficiently large size some positive game passes both probability tests and has $`T/T_0<\delta`$. The game can depend on the size.

Antal and Scheuring tested about **50,000 random games at each size from 2 to 100**. Nothing here contradicts their numbers. The small-size proof covers every game through 14. The examples give an upper bound of 2494 for the least failing size with nonnegative payoffs. **The exact size is unknown.**

## At what size is a dove least likely to take over?

Now A is a dove, B a hawk, and the payoffs are $`(5.5,5,6,3)`$. Fitness is $`1-w+w\pi`$, where $`\pi`$ is average payoff and $`w`$ is selection intensity. Let $`N_{\min}(w)`$ minimize the dove's **fixation probability** over all integer sizes $`N\ge2`$. We then measure time at that size.

[Pires and Broom, Appendix A, p. 18 and Fig. 6a](https://arxiv.org/pdf/2207.07716#page=18) already reported inverse scaling of this size. [Figure 6b](https://arxiv.org/pdf/2207.07716#page=19) and the accompanying discussion already reported quadratic conditional time there. The [proof](proof.md#ii-the-global-minimum-under-weak-selection) gives the constants and a bounded error in population size. As $`w\downarrow0`$,
```math
 N_{\min}(w)=\frac{s_*}{w}+O(1),\qquad
 \frac{T(N_{\min}(w),w)}{N_{\min}(w)^2}\longrightarrow C_*,
```
```math
 2.341623982718819251<s_*<2.341623982718819252,
 \qquad 1.12526346770320<C_*<1.12526346770321 .
```
Thus successful takeovers take about 12.53% longer than under neutrality in the limit. For sufficiently small positive $`w`$ there is just one turn, allowing two adjacent sizes to tie. The proof gives no explicit cutoff for $`w`$.

## Credit and checks

Antal and Scheuring (2006) gave the time formula, the conjectures and large-population results. **The speedup under weak selection at fixed size was known** from Taylor, Iwasa and Nowak (2006), Altrock and Traulsen (2009) and Wu, Altrock, Wang and Traulsen (2010). Altrock, Traulsen and Galla (2012) reported numerical monotonicity for coordination games with exponential fitness. Chalub and Souza ([arXiv:1408.6501](https://arxiv.org/abs/1408.6501)) gave the leading fixation probability profile when selection weakens as population grows. The [prior-work search](PRIOR_WORK.md) found no general finite-size comparison at arbitrary strength, counterexample meeting both probability tests, or proof of the global minimizing size with these constants.

**Lean 4.33.1 with Mathlib** proves the non-strict comparison from the finite time formula for nonincreasing ratios and its applications to conjectures 1 and 3. The probabilistic interpretation, strictness, converse example, conjecture 2, scaling results and arithmetic certificates are outside Lean.

Run `bash verify.sh` here, offline, with Python 3.10 or later. Set `PYTHON` to select the interpreter. Only the standard library is needed. Allow several minutes.

* [small.py](audit-opus/second/small.py) checks every coefficient in the proof through 14. With GNU C++17 available, [convex.cpp](checks/convex.cpp) independently expands the time formula in a different order.
* [shoot.py](checks/shoot.py) solves the first-step equations with integers for the examples, including both games at 2494. The second referee's [determinant method](audit-opus/second/verify.py) is also available separately.
* The other checks cover the integral bounds, small games, the [separate coefficient conjecture](CONJECTURES.md) through 100 and deliberately damaged inputs.
* The optional Lean step needs `lean` on the path and a built Mathlib in a formal-conjectures checkout. Set `FC` to that checkout. The default is `~/lean/formal-conjectures`. The script reports skipped steps.
