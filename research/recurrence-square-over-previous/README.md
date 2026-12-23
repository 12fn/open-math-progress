# The recurrence 1 + αx²/y: every solution settles down

**In short.** Start with two positive numbers and make a sequence. Each new number is computed from the two before it: square the last number, divide by the one before it, multiply by a fixed number α, and add 1.

```math
x_{n+1}=1+\alpha\,\frac{x_n^2}{x_{n-1}} .
```

If α is 1 or more, the numbers grow without end. That was known. What happens for α between 0 and 1? In 2017 J. Bektešević, M. Mehuljić, V. Hadžiabdić and S. Kalabušić proved that the sequence settles down for certain starting numbers, if α is below 1/4. They conjectured (Conjectures 5.6 and 5.7) that it always does. **Both conjectures are true: for every α between 0 and 1 and every positive start, the numbers tend to 1/(1 − α).** The proof is a few lines long and is given in full below.

**The idea.** Think of a ball that rolls in a bowl and loses energy all the time. It must come to rest at the lowest point. For the recurrence we give an "energy" V that is computed from two neighbouring terms. It goes down in every step, except at rest.

**An example you can check by hand.** Take α = 1/2 and start with 1 and 2. The limit is 1/(1 − 1/2) = 2. For this α the energy is $`V=\frac1x+\frac{x}{2y}+\frac12\ln y`$, where x is a term and y is the term before it.

| y, x | V | |
|---|---|---|
| 1, 2 | 1/2 + 1 + 0 | = 1.5 |
| 2, 3 | 1/3 + 3/4 + 0.3466 | = 1.4299 |
| 3, 13/4 | 4/13 + 13/24 + 0.5493 | = 1.3987 |
| 13/4, 265/96 | | = 1.3763 |
| at rest: 2, 2 | 1/2 + 1/2 + 0.3466 | = 1.3466 |

> **Checking status (23 December 2026):** short hand proof. The notes behind this page were refereed once, by a separate AI session with its own programs, which found no error in the proof. The text of this page was then refereed once, by another AI session with its own programs. It found no error in the proof. Its small corrections are included. **The convergence, the stability and both conjectures are also proved in Lean 4** ([lean/](lean/README.md)). The statements of the conjectures and the definitions of the sets in them were compared with the page images of the paper. There has been no peer review, and no human expert has checked it.

> **Prior work (23 December 2026):** we found no earlier proof of the two conjectures, but some important places could not be searched, above all lists of papers that cite the source. See [audit/PRIOR_WORK.md](audit/PRIOR_WORK.md).

## The source

J. Bektešević, M. Mehuljić, V. Hadžiabdić and S. Kalabušić, [*Global asymptotic behavior of some quadratic rational second-order difference equations*](https://campus.mst.edu/ijde/contents/v12n2p2.pdf), International Journal of Difference Equations 12 (2017), no. 2, 169–183. Equation (5.1) on p. 178 is

```math
x_{n+1}=\frac{\alpha x_n^2+x_{n-1}}{x_{n-1}},
```

"where the parameter α and initial conditions $`x_0`$ and $`x_{-1}`$ are positive numbers". The conjectures are on p. 182:

> *Conjecture* 5.6. Let 1/4 ≤ α < 1. Then every positive solution of (5.1) has a finite limit.
>
> *Conjecture* 5.7. The basin of attraction $`\mathcal B\left(\frac1{1-\alpha}\right)`$ of a unique equilibrium point $`\frac1{1-\alpha}`$ is equal to $`\bigcup_{k=2}^{\infty}S_k`$.

The basin of attraction is the set of all starting pairs whose solution tends to 1/(1 − α). Conjecture 5.7 is printed without a range for α. The sets $`S_k`$ in it are defined for 0 < α < 1/4 (pp. 180–181), so we read it for these α. With

```math
M=\frac{1+\sqrt{1-4\alpha}}{2\alpha},
```

$`S_k`$ is the set of the starting pairs with $`x_2,\dots,x_{k-1}\ge M`$ and $`x_k\le M`$. For k = 2 only $`x_2\le M`$ is asked.

**What stands.** Both conjectures were right, and the theorems of the paper are not touched.

## What is proved

**Theorem.** Let 0 < α < 1. Every positive solution of (5.1) converges to e = 1/(1 − α), and e is globally asymptotically stable. (This means: all solutions tend to e, and a solution that starts close to e stays close.)

**Corollary.** Conjecture 5.6 is true. Conjecture 5.7 is true, and both sides of its equation are the set of all positive starting pairs.

## The proof

For x, y > 0 let

```math
V(x,y)=\frac1x+(1-\alpha)\ln x+\alpha\Bigl(\frac xy-\ln\frac xy\Bigr).
```

Let y, x, x′ be three terms in a row. Put r = x/y, t = x′/x and w = r/t.

**V goes down.** The recurrence says t = 1/x + αr. So 1/x = t − αr, and 1/x′ = (1/x)/t = 1 − αw. Hence

```math
\begin{aligned}
V(x',x)-V(x,y)&=(1-\alpha w)-(t-\alpha r)+(1-\alpha)\ln t+\alpha\,(t-\ln t-r+\ln r)\\
&=(1-\alpha)(1-t+\ln t)+\alpha\,(1-w+\ln w).
\end{aligned}
```

By the well-known inequality ln s ≤ s − 1, both brackets are ≤ 0. They are both 0 only if t = w = 1, that is x′ = x = y, and then x = 1 + αx, so x = e.

**V keeps the solution away from 0 and from infinity.** The function 1/x + (1 − α) ln x tends to infinity for x → 0 and for x → ∞, and so does r − ln r for r → 0 and for r → ∞. Both are bounded below. So on a set where V ≤ c, first x and r, and then y = x/r, stay between two positive numbers.

**The limit.** V falls along the solution and is bounded below, so it has a limit m. Let (p, q) be any limit point of the pairs $`(x_n,x_{n-1})`$. By continuity V = m at (p, q) and also at the next pair (1 + αp²/q, p). So V does not change in this step, and p = q = e. The pairs stay in a compact set and have only one limit point, (e, e). So they converge to it.

**Stability.** 1/x + (1 − α) ln x is smallest only at x = e, and r − ln r only at r = 1. So V is smallest only at (e, e). The sets V ≤ c are compact, as shown above. So outside any small disc around (e, e), V is larger than its minimum by at least a fixed amount. A solution that starts near enough to (e, e) starts with V closer to the minimum than that. V never rises, and so the solution stays in the disc. ∎

**The conjectures.** 5.6 is the theorem for 1/4 ≤ α < 1. For 5.7 let 0 < α < 1/4. Then e < 2 < M, as the paper notes on p. 180. The solution tends to e, so some term $`x_k`$ with k ≥ 2 is ≤ M. Take the first such k. The terms $`x_2,\dots,x_{k-1}`$ are then above M, so the starting pair is in $`S_k`$. Thus every positive starting pair is in the union, and by the theorem every one is in the basin. ∎

[PROOF.md](PROOF.md) has the same proof with every small step written out.

## Remarks

- **Solutions can first climb very high.** For α = 0.99 and the start 1, 10 the limit is 100. But the terms first grow for 230 steps, up to about 1.46 · 10¹¹⁶. Only after 1934 steps do they stay within 1% of 100. So a short computer experiment could suggest, wrongly, that this solution runs off to infinity. But V never rises on the way.
- **One small point in the paper.** It says $`S_2\subset S_3\subset\dots`$ (pp. 181–182). For the sets as printed this does not hold, since $`S_2`$ asks for $`x_2\le M`$ and $`S_3`$ for $`x_2\ge M`$; it does hold if one keeps only the condition $`x_k\le M`$, and it does not matter for the conjecture, which is true for both versions.

## What is not proved

- We say nothing about how fast the solutions converge.
- For α ≥ 1 we have nothing to add. There every solution tends to infinity, by Lemma 5.3 of the paper.
- The other equations of the paper are not treated here.

## What was known, and by whom

All of this is in the paper of Bektešević, Mehuljić, Hadžiabdić and Kalabušić:

- the equilibrium 1/(1 − α) is locally asymptotically stable for 0 < α < 1, and there are no solutions of prime period two (Proposition 5.2);
- for α ≥ 1 every solution tends to infinity (Lemma 5.3);
- for 0 < α < 1/4 every solution that starts in $`S_2`$ converges, and the union of the $`S_k`$ is contained in the basin (Theorems 5.4 and 5.5);
- the two conjectures.

To use a function that falls along all solutions is a standard method (Lyapunov). A function of a similar kind works for [some other rational recurrences](../rational-recurrence-lyapunov-function/README.md).

## Check it yourself

```sh
sh check.sh        # about ten seconds, needs Python 3.9
```

Set `PYTHON` to choose an interpreter.

[check.py](check.py) recomputes the example, checks the formula for the change of V exactly in 20,000 random cases, follows 120 random solutions with 50 digits, finds the set $`S_k`$ for 300 random starts, and recomputes the solution that climbs to 10¹¹⁶ ([check.out](check.out)). The programs test finitely many cases. The theorem rests on the proof. The Lean file and how to compile it are in [lean/](lean/README.md).

## Not checked

- **Not seen:** any list of papers that cite the source. An earlier proof could be there.
- The two conjectures and the sets $`S_k`$ were compared with the page images (pp. 180–182). The other statements were compared with the text extracted from the PDF file.

## Use of AI

The notes, the programs, the Lean proof, the refereeing, the search for prior work and the text of this page were made by Claude models (Anthropic). The work was directed by Finnegan Norris. Please cite Bektešević, Mehuljić, Hadžiabdić and Kalabušić for the question and the conjectures.
