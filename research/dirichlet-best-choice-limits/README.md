# Best choice from normalized vectors

> **Checking status (22 December 2026):** paper proof with certified numerical bounds, not in Lean. Written by an AI agent (OpenAI GPT-6.3 Astra, via Codex), then attacked by a separate AI referee from another vendor (Anthropic Claude), which found no error in the main results and asked for corrections to one sentence that was too broad and the credit, all applied. On our other machine a second AI referee (also Claude) found all three results sound, corrected a wrong factor in one integral of section 12 (the published bounds stayed true and are now tighter), and asked for one sentence to state its hypotheses. **No human expert has reviewed it.**

Numbers arrive one at a time, and you see each one only as a fraction of the final total. You must stop on the largest, and you cannot go back. How often can you succeed? If the raw numbers are independent with a known law, the classical full-information answer tends to $v\approx0.58016$ ([Gilbert and Mosteller 1966](https://doi.org/10.1080/01621459.1966.10502008); Samuels gave the exact constant; see also [Gnedin and Miretskiy](https://arxiv.org/abs/math/0510568)). Seeing fractions hides the scale but gives away the total.

[The proof](proof.md) gives three results.

* For symmetric Dirichlet vectors of every shape, including shapes that change with the length, one curve describes the limit.
* For general positive laws, the limit need not exist and need not be $v$. We give exact conditions for $v$ under stated hypotheses.
* For regularly varying tails with exponent below two, the success probability stays strictly above $v$ for every continuous law. If in addition some convolution power has a density component, or the law is a lattice law, it converges to a limit strictly above $v$.

The results concern exact observations and known laws. They extend our earlier page on [the largest of $`n`$ uniform spacings](../largest-spacing-best-choice/README.md), which is the shape-one case. **Yi-Shen Lin** ([Stochastics 93, 2021](https://doi.org/10.1080/17442508.2020.1755286)) found the optimal rule for that case at finite $n$ and conjectured the limit $v$. [PRIOR_WORK.md](PRIOR_WORK.md) says which other parts were known.

## 1. Dirichlet arrays

For shape $a_n>0$ per entry, set $T_n=na_n$. Theorem A (§§1–6) proves
\[
   p(n,a_n)-W(T_n)\to0
\]
for **every** array. The curve $W$ is continuous and strictly decreasing from 1 to the classical full-information constant $v$ with $0.5801642<v<0.5801643$. In particular $p(n,a_n)\to v$ **if and only if** $T_n\to\infty$. With $R=\min(n,T_n)\ge2$,
\[
  0\le p(n,a_n)-v_n=O(\log R/\sqrt R),\qquad 0\le v_n-v\le 1/n.
\]
The lower bound $p(n,a_n)\ge v_n$ is a short consequence of a classical fact, the independence of a gamma sample's total and its fractions. The constants are uniform. Equation (1) gives an explicit bound. This includes the fixed-shape rate $O_{a}(\log n/\sqrt n)$.

At finite concentration $\theta$, $W(\theta)$ is the best chance of selecting the largest jump of a gamma process of duration $\theta$, with each jump observed as a fraction of the final total. Equivalently the $\mathrm{PD}(0,\theta)$ masses have independent uniform times. Equations (3)–(4) give a finite-depth recursion at every positive outside record and an optimal rule. The strict decrease follows from differentiating a fixed optimal rule in a common Poisson representation, then revealing one future mass at an indifference point.

| $\theta$ | Certified lower bound for $W(\theta)$ | Certified upper bound |
|---:|---:|---:|
| $1/4$ | 0.987011 | 0.987482 |
| $1/2$ | 0.964136 | 0.964971 |
| $1$ | 0.923564 | 0.924940 |
| $3/2$ | 0.892899 | 0.894691 |

All bounds in this table are strict.

## 2. General laws

* **Regular variation alone fails.** For every $\beta>0$, Theorem B (§7) constructs an atomless positive law with $\Pr(X>x)\sim x^{-\beta}$, $\limsup p_n=1$ and $\liminf p_n<1$. Another such law has $p_n=1$ for every $n$. Exact shares can encode future values. The law with $p_n=1$ uses an algebraically independent set, which already exists by a 1964 theorem of Mycielski. For $\beta>1$ this also rules out sufficiency of finite mean or vanishing maximum-to-sum ratio.
* **A sharp continuous criterion.** Suppose $F$ is continuous, some convolution power has a nonzero density component, and the extreme tail is stable under relative errors of order $n^{-1/2}$ in the sense of (11). Theorem C (§§8–9) proves
\[
    p_n\to v\quad\Longleftrightarrow\quad
    x^2\Pr(X>x)=o\big(\mathbb E[X^2{\bf1}_{X\le x}]\big).
\]
  The lower bound uses the scale-estimation idea of [Petruccelli (1978, Theorem 2.2)](https://users.wpi.edu/~jdp/Papers/secretary%20problem/jdp_dissertation.pdf#page=33). The upper bound and the necessity of the tail condition are the new parts. The tail condition itself is the classical test for sums to have a Gaussian limit. The upper comparison uses a local limit estimate for sums jointly with extreme observations. Failure of the tail condition gives a strict subsequential advantage by changing the decision near the classical cutoff.
* **Lattice inputs.** For unbounded positive lattice laws when any maximum wins, Theorem E (§13) gives the same equivalence with one extra condition on the right, $\Pr(X=x)/\Pr(X\ge x)\to0$. Bounded lattice inputs have limit 1 under that convention. When the relative atoms vanish, the first-maximizer convention has the same asymptotics.
* **Bounded smooth inputs.** For the uniform law on $(0,1)$, and more generally densities proportional to $x^{a-1}h(x)$ there with $a>0$ and $\log h$ Hölder of order above $1/2$ on $[0,1]$, the limit is $1/e$ by Theorem F (§14). Scale regularity in the continuous criterion cannot simply be dropped. The hypothesis at the upper endpoint matters too, because other smooth bounded laws have lower limit at least $v$. Ranks alone give $1/e$. Rank rules were already known to be best for uniforms of unknown scale when no total is announced (Stewart 1978; Samuels, reported by Petruccelli 1980), and Gnedin (1994) has related exchangeable examples. The new point is that the exact fractions still give no asymptotic gain.

## 3. The stable curve that survives under regularity

For continuous laws with the density-component hypothesis above, or for lattice laws, regular variation of exponent $-\beta$ alone within those classes gives the following classification by Theorems C–E.

| Tail exponent | Limit |
|---|---|
| $0<\beta<2$ | $V_*(\beta)$ strictly between $v$ and 1 |
| $\beta\ge2$ | $v$ |

Here $V_*$ uses Poisson jumps of intensity $dt\,\beta x^{-1-\beta}dx$ with the compensated total (18) announced. For $\beta<1$ it is also exactly the normalized stable subordinator game. In that normalized game ($\beta<1$) the total is recoverable from the fine normalized jumps at any positive time. Knowing the total strictly improves on the raw independent limit for every exponent below two in this class. Section 10 gives an integral recursion with a truncation bound. The curve is continuous on $(0,2)$ with
\[
 V_*(0+)=1,\qquad V_*(1-)=V_*(1)>v,\qquad V_*(2-)=v.
\]
Section 12 certifies $0.9164585357<V_*(1/2)<0.9719485974$.

**Open scope.** I have no proof of monotonicity for this restricted stable curve. Without the regularity hypotheses no such curve exists. The continuous criterion does not classify all singular laws or all endpoint behaviors. Section 15 explains the failed shortcuts. See [CONJECTURES.md](CONJECTURES.md) for hypotheses and evidence.

## Verification

The proofs are mathematical arguments with certified numerical enclosures. There is no Lean proof. A second AI system checked the argument line by line and wrote its own numerical tests ([report](audit-opus/AUDIT.md)). It found missing credits and one sentence that was too broad, all corrected here. A later reading on our other machine corrected a factor in the integral of §12. The bounds for $V_*(1/2)$ quoted in the first report are the older, weaker ones. No human expert has reviewed it.

Run the following from this directory with Python 3, Bash and GNU C++17.

~~~sh
systemd-run --user --scope -q -p MemoryMax=8G bash verify.sh
~~~

The script regenerates and compares [the gamma bounds](checked.txt), [the stable bounds](half.txt) and the [certificate output of the earlier page](../largest-spacing-best-choice/checked.txt). The arithmetic and quadrature justifications are in §§6 and 12. The verification script uses no network.
