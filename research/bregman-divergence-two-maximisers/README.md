# The point farthest from a Bregman family: when is it unique?

**In short.** A probability vector P says how likely each of finitely many outcomes is. In statistics one replaces P by the nearest member of a chosen family of simpler vectors. How bad can this get, and which P is worst? To answer this one needs a measure of distance. The usual one is built from the function x ln x. If other functions $`\beta`$ take its place, one gets a whole class of measures, the *Bregman divergences*, and the matching families are called *Bregman families*.

In 2020 Johannes Rauh and František Matúš studied the worst P in this wide setting. Important building blocks are the largest families, those with only one direction u missing. Such a family cuts the set of all probability vectors into two sides. For the classical function x ln x, each side has exactly one farthest point. The authors conjectured that this holds for all functions $`\beta`$ of their class (Conjecture 4.3).

**What is true, and proved here:** the conjecture holds whenever each function has a finite limit at 0 and a second derivative $`\beta''`$ that is strictly decreasing. The classical case is included, and the functions may differ from outcome to outcome.

**Without such a condition it can fail.** With three outcomes, $`\beta(x)=x\ln x+x^4`$ and u = (1, 1, −2) there are at least two farthest points on the same side, mirror images of each other. The authors themselves saw the difficulty. They write that the classical proof cannot be carried over (p. 881), and they say what to expect "if Conjecture 4.3 is wrong" (p. 882). That expectation is correct in this example.

**The example, to be checked by hand.** Nothing changes if outcomes 1 and 2 are exchanged. So if there were only one farthest point, it would be symmetric, and the best symmetric point is (1/2, 1/2, 0). The nearest family member there is (1/3, 1/3, 1/3). Let H(P) be the sum of the three values $`\beta(P_i)`$. The distance of P from the family is H(P) minus the smallest value of H on the line through P in direction u.

| x | β(x) | | x | β(x) |
|---:|---:|---|---:|---:|
| 1/2 | −0.28407 | | 7/10 | −0.00957 |
| 1/3 | −0.35386 | | 3/10 | −0.35309 |
| 0 | 0 | | 14/25 | −0.22635 |
| | | | 4/25 | −0.29256 |
| | | | 7/25 | −0.35028 |

- **At (1/2, 1/2, 0)** the distance is 2 · (−0.28407) − 3 · (−0.35386) = **0.4934**. The exact value is ln(3/2) + 19/216 = 0.49343 to five places.
- **At (7/10, 3/10, 0)** take the point (14/25, 4/25, 7/25) = (7/10, 3/10, 0) − (7/50) u on the line. The distance is at least (−0.00957 − 0.35309) − (−0.22635 − 0.29256 − 0.35028) = 0.50653, so **at least 0.5065**.
- So the best symmetric point is not the farthest one.

> **Checking status (23 December 2026):** short hand proofs, with a computer test (exact bounds for the two numbers above). The notes behind this page contained the example. They were refereed once, by a separate AI session with its own programs, and that session added the theorem and the statement on $`\overline B`$. Both were proved again from the start, and the theorem was tested with a new program, when this page was written. One assumption was added then: $`\beta(0)`$ must be finite. After that a further AI session refereed the whole page once, with its own programs. It found no error in the proofs and corrected some sentences of this text. Nothing is checked in Lean. There has been no peer review, and no human expert has checked it.

> **Prior work (23 December 2026):** we found no earlier answer to the conjecture. The search was short. zbMATH and Crossref could not be searched, and no list of papers that cite the source was available. GitHub code and issues were searched by the authors' names and the topic, with nothing found. See [audit/PRIOR_WORK.md](audit/PRIOR_WORK.md).

## The source

Johannes Rauh and František Matúš, *Maximizing the Bregman divergence from a Bregman family*, Kybernetika 56 (2020), no. 5, 875–885, [doi 10.14736/kyb-2020-5-0875](https://doi.org/10.14736/kyb-2020-5-0875), [arXiv 2001.08813](https://arxiv.org/abs/2001.08813).

- **The functions (p. 876):** "For each z ∈ Z let $`\beta_z:(0,+\infty)\to\mathbb R`$ be a convex differentiable function with $`\lim_{x\to0+}\beta_z'(x)=-\infty`$ and $`\lim_{x\to+\infty}\beta_z'(x)=+\infty`$". There is no condition on the second derivative. Put $`H(P)=\sum_z\beta_z(P(z))`$.
- **The family with one direction missing (p. 881):** let u ≠ 0 have sum 0. The family $`\mathcal F_u`$ is such that every P has its nearest point on the line P + ℝu, and this is the point $`\Pi_P`$ of the line where H is smallest. The divergence of P from the family is $`B(P,\mathcal F_u)=H(P)-H(\Pi_P)`$ (Proposition 2.2, Corollary 2.6). The side $`\mathcal P_u^+`$ consists of all P with $`P-\Pi_P=tu`$, t > 0.

On p. 881:

> **Conjecture 4.3.** The map $`P\in\mathcal P_u^+\mapsto B(P,\mathcal F_u)`$ has a unique local (and global) maximizer.
>
> The proof of the conjecture in the classical case relies on applying properties of the logarithm to the criticality conditions in Theorem 3.2. It is not possible to apply this proof to the general case of the conjecture.

On p. 882, about the largest value $`\overline B(u)`$ of $`B(\cdot,\mathcal F_u)`$ as a function of u:

> […] if Conjecture 4.3 is wrong, it is improbable that $`\overline B`$ is differentiable.

**What stands.** The results of the paper that do not assume the conjecture, among them the equivalence of the global maximisers (Theorem 5.1). Corollary 5.3, most of Lemma 5.4, and Theorem 5.5 on local maximisers assume the conjecture. Under the condition of our theorem this assumption is satisfied. We did not check the proofs of these statements.

## What is proved

**Theorem.** Let every $`\beta_z`$ be as in the source, with a finite limit $`\beta_z(0)`$ at 0, and twice continuously differentiable with $`\beta_z''`$ positive and strictly decreasing. Then for every u ≠ 0 with sum 0 the map of Conjecture 4.3 has exactly one local maximiser. It is the global one, and it is positive exactly where u > 0.

- The classical case $`\beta_z(x)=x\ln(x/\nu_z)`$ has $`\beta_z''(x)=1/x`$. Other examples are $`x\ln x+\lambda x^2`$ with λ ≥ 0 and $`x^2-\sqrt x`$.
- The limit at 0 has to be finite so that H makes sense on the edge of the set of probability vectors, where the maximiser lies. The source does not mention this condition. Without it the statement can fail: for $`-\ln x+x^2`$ all other conditions hold, but the divergence can be infinite at many points of the edge.

**Example.** For Z = {1, 2, 3}, u = (1, 1, −2) and $`\beta_z(x)=x\ln x+x^4`$ there are at least two global maximisers on $`\mathcal P_u^+`$. So Conjecture 4.3 does not hold for the whole class. The second derivative 1/x + 12x² is not decreasing.

**The function $`\overline B`$ in the example.** It is not differentiable at u = (1, 1, −2) (for the family that consists of the uniform distribution only). This is what the authors expected.

The proofs are in [PROOF.md](PROOF.md).

## How the proof works

- **Fix the distance t that P moves along u.** For fixed t the gain H(P) − H(P − tu) is a concave function of P if $`\beta''`$ decreases. So there is one best P for each t.
- **Then let t vary.** The best gain V(t) is again strictly concave. This is the main step, and it follows from the mean value theorem and a weighted average. So there is one best t.

## What is not proved

- The condition is sufficient. We do not say that it is necessary for each single u, and we did not look at second derivatives that decrease but not strictly.
- That the example has exactly two maximisers, near (0.7608, 0.2392, 0) and its mirror image with value 0.51924, is numerical. The proof gives "at least two".
- We do not know whether the conclusion of Theorem 5.5 can fail for some family.

## What was known, and by whom

- **Rauh and Matúš (2020):** the notions, the conjecture and the results that build on it. The classical case, with exactly two local maximisers, one on each side, is quoted there from the dissertation of Johannes Rauh (Leipzig, 2011).

## Check it yourself

```sh
sh check.sh        # a few seconds, needs Python 3.9
```

Set `PYTHON` to choose an interpreter. [check.py](check.py) proves the two numbers of the example with exact fractions. With floating point numbers it climbs to local maxima in the example (two are found) and in 60 random families with decreasing second derivatives (one each), and it tests that V is concave ([check.out](check.out)). The programs test finitely many cases. The theorem rests on the proof.

## Not checked

- **Not seen:** later papers that cite the source, and the dissertation named above.

## Use of AI

The notes, the programs, the refereeing, the search for prior work and the text of this page were made by Claude models (Anthropic). The work was directed by Finnegan Norris. Please cite Rauh and Matúš for the notions and the conjecture.
