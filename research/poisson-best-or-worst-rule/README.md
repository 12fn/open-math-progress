# The exact Poisson best-or-worst cutoff

> **Checking status (22 December 2026):** Lean checks the rule at every integer mean, that the optimum is unique, and the full description at real means, starting from the paper's payoff formula. The expansions and the comparison with the approximate rule are on paper. Written by an AI agent (OpenAI GPT-6.3 Astra, via Codex), then attacked by a separate AI referee from another vendor (Anthropic Claude), which confirmed the theorem, refuted a side conjecture (now corrected) and asked for wording changes. Separate programs on a second machine computed the best cutoff from the raw rule at every integer mean from 1 to 300 and agree with the formula and with all seven exceptions. That check did not cover the proof or the Lean files. **No human expert has reviewed it.**

**Verdict: among the integer means $`m>1`$ for which it was stated, the printed floor rule has exactly seven exceptions.** For every integer Poisson mean $`m\ge1`$, the unique optimal number of arrivals to skip is

```math
M(m)=
\begin{cases}
0 & 1\le m\le4,\\
\lfloor(m-1)/2\rfloor & 5\le m\le15,\\
\lfloor m/2\rfloor-1 & m\ge16.
\end{cases}
```

After skipping, take the first relative maximum or minimum. If the degenerate mean zero is allowed, all cutoffs tie with success probability zero.

## What was settled

Bayón, Fortuny, Grau, Oller-Marcén and Ruiz, *The Best-or-Worst and the Postdoc problems with random number of candidates*, [Journal of Combinatorial Optimization 38 (2019), p. 109](https://www.unioviedo.es/grau/ARTICULOS%20PUBLICADOS/articulo62.pdf#page=24), report the following observation, which they do not claim to prove.

> In addition, as far as we were able to check, $\lfloor\lambda/2-1\rfloor$ coincides with the exact value of $M(\lambda)$ for every integer value of $\lambda>1$. Hence, we propose the following conjecture.

This is their [Conjecture 1](https://arxiv.org/pdf/1809.06390#page=20).

> $M(\lambda)\approx M^\star(\lambda)\approx\lambda/2-1.$

Here $M$ maximizes the true threshold payoff. $M^\star$ maximizes the real, untruncated quadratic of Theorem 7. The exceptions to the exact assertion are as follows.

| Mean | 4 | 5 | 7 | 9 | 11 | 13 | 15 |
|---|---:|---:|---:|---:|---:|---:|---:|
| Printed rule | 1 | 1 | 2 | 3 | 4 | 5 | 6 |
| Unique optimum | 0 | 2 | 3 | 4 | 5 | 6 | 7 |

The [paper's §5, p. 102](https://www.unioviedo.es/grau/ARTICULOS%20PUBLICADOS/articulo62.pdf#page=17) gives cutoff zero a singleton success term. At every larger horizon its payoff equals that of skipping one. Hence $F^P(0,\lambda)-F^P(1,\lambda)=\lambda e^{-\lambda}>0$. This alone shows that the observation fails at 4. The proof of uniqueness establishes that all seven discrepancies are genuine.

No convention has been changed. The paper defines $M$ as the maximizer of $F^P(\cdot,\lambda)$ and displays $F^P(0,\lambda)$ with the singleton term. Its Figure 1 marks the first two corners of the optimal success probability near 4.8 and 6.6, in agreement with $\tau_2$ and $\tau_3$ below. One remark in the paper (after Proposition 5) uses success probability $1/k$ for accepting the first of $k\ge2$ candidates. The correct value is $2/k$, as in the paper's Proposition 2, because the first candidate is both best and worst so far. Under that remark's value the recipe would give cutoff 1 at means 3 and 4, moving the exception from 4 to 3. If cutoff 0 were forbidden, 2 and 3 would replace 4. The exceptions 5, 7, 9, 11, 13 and 15 do not depend on any of this.

**The approximation symbol has no stated error tolerance.** In ratio, the conjecture holds. In vanishing absolute error, the first approximation fails and the second holds. For either $M-M^\star$ or $M-(\lambda/2-1)$ the complete set of subsequential limits at infinity is $[-1/2,1/2]$ on real means and $`\{-1/2,0\}`$ on integer means. These answers are independent of tie breaking. Theorem 7 already gives the surrogate shift, and Theorem 8 already gives limiting performance.

## Exact answer at every positive real mean

For $l\ge2$ let $\tau_l$ be the unique positive root in $x$ of
```math
\sum_{j=l}^{\infty}\frac{(j+1-2l)x^j}{j!\,j(j-1)}
-\mathbf 1_{\{l=2\}}\,x/2=0 .
```
Cutoff zero is optimal for $`0<x\le\tau_2`$. Each $r\ge2$ is optimal exactly for $\tau_r\le x\le\tau_{r+1}$. Both indicated cutoffs tie at a shared endpoint, and these are all the ties. Cutoff one never wins.

The roots lie in $(2l,2l+1)$ for $2\le l\le7$ and $(2l+1,2l+2)$ thereafter. In particular $\tau_2$ lies between 4.83237962 and 4.83237963. The displacement $\tau_l-(2l+1)$ has its minimum at 3 and maximum at 15 and decreases strictly to zero after 15.

With $z=2l+1$ the switch has an expansion to all algebraic orders beginning
```math
\tau_l=z+4/z+20/z^2+120/z^3+O(z^{-4}).
```
At integer means, the nearest integer to $M^\star(m)$ is the exact optimum for $m=5,6,8,10,12,14$ and every $m\ge16$, and fails only at $1,2,3,4,7,9,11,13,15$. On real means it fails on infinitely many intervals. For $l\ge3$ the surrogate switch $s_l$ given by $2M^\star(s_l)=2l-1$ is late by
```math
s_l-\tau_l\sim\frac{4}{\sqrt{2\pi e}}\sqrt l\,(2/e)^l .
```
The written proof also gives explicit remainder bounds, the exact sign changes of the second and third differences, and a direct check of stopping optimality.

## Verification and trust

**Kernel-checked core.** Lean 4.33.1 with Mathlib proves the integer rule, uniqueness, positive-real switch existence and order, integer brackets, attainment and the full real maximizer equivalence. It starts from the paper's probability formulas. The axiom reports use only `propext`, `Classical.choice` and `Quot.sound`. Finite comparisons use kernel evaluation. The Lean calculation is independent of the Python certificates.

`Bridge.lean` restates the result as the three-case formula above, as the list of exceptions to the printed floor for $m>1$, and shows that cutoff zero has the payoff printed on p. 102.

**Written proof with exact arithmetic.** The additional sharp estimates, curvature, asymptotics, surrogate comparison and stopping-rule appendix are proved in `proof.md` outside Lean. The integer checker verifies the finite inputs, including 202 switch cells of width $10^{-32}$ and polynomial sign certificates for the remainder bound. `CONJECTURES.md` records that a single-interval sign pattern seen in differences of order at most 15 fails at order 16. It is separate and unused.

From the package root, with Python 3.9 or later and no third-party packages, run

```sh
python3 check.py
python3 mutate.py
```

The first command checks `switches.txt` and `enclosure.txt` from scratch and reports the exception list. The second accepts the originals and requires rejection of six corruptions. The numerical proposal program is optional. Running `python3 discover.py` regenerates `switches.txt`, after which rerun the two checks. Only the checker uses proof bounds.

For Lean, put the elan `lean` launcher on `PATH` (usually `~/.elan/bin`), open the `lean` directory and run `bash check`. The build writes `.olean` files there. The runner uses the installed formal-conjectures checkout and its compiled Mathlib. Set `FC` to the checkout location if needed. The dependency mapping, precise theorem names and conventions are in `faithfulness.md`. The recorded build output is in `build.txt`.

**Prior work.** Several parts of this were known.

* Bayón, Grau, Oller-Marcén, Ruiz and Suárez already described the jump of the optimum from 0 to 2 and the later one-step switches at real means, with a figure, in [arXiv:1603.03928](https://arxiv.org/pdf/1603.03928v2#page=10) (2016), p. 10. We did not find a proof there that the switch points exist, are unique and are ordered.
* The limit $M(\lambda)/\lambda\to1/2$ is stated in Theorem 6.2(i) of [José María Grau's research dossier](https://www.unioviedo.es/grau/Proyecto%20Investigador.pdf#page=40), which attributes it to the 2019 paper and gives no separate proof there.
* That the printed value 1 is impossible at means 4 and 5 follows at once from the 2016 formulas.
* [Sánchez Galán's rounding laws](https://arxiv.org/pdf/2608.24552) treat the uniform best-or-worst case and the Poisson best-only case.

We found no earlier proof of the corrected integer rule, of the switch theorem for every real mean, of the switch expansion, or of the exponentially small gap to the approximate switches. The search of 22 December 2026 covered citing papers, Zenodo, DataCite and public AI-mathematics projects. OpenAlex and broad GitHub searches were rate-limited, so it cannot rule out earlier work.
