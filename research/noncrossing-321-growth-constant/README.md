# How fast do these word counts grow? A proof of Eric Cowan's prediction

**In plain English.** Write each of the numbers 1 to n twice, in any order, under two rules. No two numbers may alternate, as in 1 2 1 2, and there may be no three entries, from left to right, that go strictly down. Let $`a_n`$ be the number of such words. For n = 2 there are six words, and two of them (1212 and 2121) alternate, so $`a_2=4`$. For n = 3 there are 90 words, 30 without alternation, and 19 of those also avoid a descent of three. The counts go on 96, 510, 2814, 15975, …

Eric Cowan predicted in August 2026, from 501 exact terms, that $`a_n`$ grows like $`c\,\mu^n`$, and gave both constants to about 15 digits. **We prove that prediction and add rigorous bounds on both constants:**

```math
\begin{aligned}
a_n&=c\,\mu^n\,(1+\text{an exponentially small error}),\\
6.45786228759112855013093322101675&<\mu<6.45786228759112855013093322101676,\\
0.011770383628688851479&<c<0.011770383628688851501.
\end{aligned}
```

> **Cowan is working on these singularities.** Cowan's paper announces further work on exactly this part of the problem. The prediction is Cowan's. The proof here was found separately, and we make no claim of priority.

> **Checking status (22 December 2026):** hand proof with exact integer arithmetic for the numbers. **Nothing is checked in Lean.** Written by one AI agent (OpenAI's GPT-6.3 Astra), then checked by a separate AI referee (Anthropic's Claude), which found no error in any claim and proved both bounds again with its own programs. The referee asked for changes in credit and wording, which are made here. **No human expert has reviewed it.**

> **Prior-work audit (22 December 2026): the prediction was already public, a proof was not found.** An AI audit found Cowan's numerical prediction and two earlier exact enumerations, by Cowan and by Zixuan He. It found no public proof of the asymptotic. It did not cover the extra results 2 to 4 below.

## The source

- **The question.** Archer, Gregory, Pennington and Slayden (2019) introduced these words, under the name quasi-Stirling permutations, and first raised the counting problem. Kassie Archer and Robert P. Laudone restate it as open in [*Pattern Avoidance in Non-Crossing and Non-Nesting Permutations*](https://ecajournal.haifa.ac.il/Volume2026/ECA2026_S2A1.pdf#page=7), ECA 6:1 (2026), S2R1, §5, p. 7: "it is still open to enumerate non-nesting and non-crossing permutations that avoid the pattern 321". We treat only the non-crossing case.
- **The prediction.** Eric Cowan, [*Noncrossing permutations avoiding 123*](https://doi.org/10.5281/zenodo.22047825) (21 August 2026), §7.2, p. 9. Reading a word backwards turns 321 into 123, so the counts are the same. Cowan calls the prediction numerical and gives

```math
a_n\sim c\mu^n,\qquad \mu=6.45786228759113\ldots,\qquad c=0.0117703836286889\ldots
```

**What stands.** Everything in Cowan's paper that we used. Both constants agree with our bounds on rounding, and our program gives the same counts for all sizes from 1 to 16 in Cowan's table.

## What is proved

Let $`F(z)=\sum_n a_nz^n`$, with $`a_0=1`$.

1. **The simple pole.** $`F`$ has exactly one singularity on its circle of convergence, a simple pole at $`1/\mu=0.154850003835094748\ldots`$. This gives the growth law and the bounds above.
2. **Beyond the circle.** $`F`$ continues to a meromorphic function on $`|z|<1/6`$. We do not say how many poles it has there.
3. **Odd and even.** $`a_n`$ is odd exactly when $`n=2^k-1`$, so for n = 0, 1, 3, 7, 15, … It follows that $`F`$ is not a rational function: no linear recurrence with constant coefficients holds, not even from some point on.
4. **No simple equation for the constant.** $`\mu`$ is not a root of any nonzero integer polynomial within the limits of a table in [PROOF.md](PROOF.md), §7. For example, none has degree at most 4 and coefficients of size at most 1,734,087. The same holds for $`1/\mu`$.

**How the proof works.** Cut the word just after the second copy of its first number, and repeat. Between the pieces only one number has to be remembered: how many labels below the current maximum are still unused. So a word becomes a walk on 0, 1, 2, … that ends at 0. If $`P`$ counts walks up to their first return to 0, then $`F=1/(1-P)`$, and $`1/\mu`$ is the point where $`P=1`$. Exact bounds for $`P`$ at four points locate it.

**A warning about small n.** The law sets in slowly: $`c\mu^n`$ is 55 percent below $`a_{10}`$, still 7.7 percent above $`a_{50}`$, and 0.02 percent above $`a_{200}`$.

## What stays open

- **Cowan's Conjecture 1.1:** $`F`$ is not D-finite, that is, it satisfies no linear differential equation with polynomial coefficients. This is stronger than our statement that $`F`$ is not rational, and we do not decide it.
- Whether $`F`$ is algebraic, and whether $`\mu`$ is an algebraic number. Cowan's Theorem 7.1 rules out several finite ranges of algebraic equations and recurrences.

## What is ours and what is not

- **Archer, Gregory, Pennington and Slayden, then Archer and Laudone:** the words, the question, and simple Catalan bounds.
- **Eric Cowan:** an exact enumeration, the prediction with its simple pole and both constants, the finite exclusions and the conjecture.
- **Zixuan He:** another exact enumeration, *An exact quadratic-state enumeration of monotone-avoiding noncrossing doubled words* (1 December 2026, DOI 10.5281/zenodo.24700496, also listed as WRS-P001042 at World Research State). The Zenodo copy has been removed. The proof was written from the public description only.
- **Ours, as far as we found:** the proof of the prediction, the rigorous bounds, and results 2 to 4.

## Check it yourself

```sh
sh check.sh        # a few seconds, needs only Python 3.9
sh check.sh all    # also the referee's programs, a few minutes, needs mpmath
```

Set `PYTHON` to choose an interpreter.

| Program | What it does |
|---|---|
| [certificate.py](certificate.py) | The bounds on both constants, in exact integer arithmetic ([certificate.out](certificate.out)) |
| [brute.py](brute.py) | Counts from the definition alone, up to n = 6 ([brute.out](brute.out)) |
| [blocks.py](blocks.py) | Counts from the cutting rule, up to n = 16 ([blocks.out](blocks.out)) |
| [symmetry.py](symmetry.py) | Tests the parity proof step by step ([symmetry.out](symmetry.out)) |
| [relations.py](relations.py) | The table of excluded polynomials ([relations.out](relations.out)) |
| [audit/cert.py](audit/cert.py) (written by the referee, like all programs in `audit/`) | Proves tighter bounds with different settings and separate code ([cert_tight.out](audit/cert_tight.out)) |
| [audit/raw.py](audit/raw.py), [audit/dfs.cpp](audit/dfs.cpp) | Counts from the definition. raw.py tests all 113,400 words with n = 5 ([raw.out](audit/raw.out)). dfs.cpp is not run by check.sh |
| [audit/rec.py](audit/rec.py), [audit/he_rule.py](audit/he_rule.py) | A second recurrence with the parity law up to n = 600 ([rec.out](audit/rec.out)), and He's different rule, which gives the same counts up to n = 60 ([he_rule.out](audit/he_rule.out)) |
| [audit/sym.py](audit/sym.py), [audit/lattice.py](audit/lattice.py) | The parity proof up to n = 7 ([sym.out](audit/sym.out)), and stronger exclusions for $`1/\mu`$ ([lattice.out](audit/lattice.out)) |
| [audit/extrap.py](audit/extrap.py), [audit/second.py](audit/second.py) | Numerical estimates only, not proof ([extrap.out](audit/extrap.out), [second.out](audit/second.out)) |

In `lattice.out` the direct test for $`\mu`$ is weaker than our table in degrees 5 and 6 and says NOT IMPLIED there. That is no conflict: reversing the coefficients of a polynomial carries the stronger result for $`1/\mu`$ over to $`\mu`$.

**The referee's tighter bounds,** an independent check with separate code and the same basic principle:

```math
\begin{aligned}
6.457862287591128550130933221016753293460379&<\mu<6.457862287591128550130933221016753293460463,\\
0.011770383628688851489544&<c<0.011770383628688851489566.
\end{aligned}
```

**Referee fixes applied.** Cowan's Theorem 7.1, Conjecture 1.1 and announcement of further work are now in the proof file. The 2019 paper is credited for raising the problem. The range of $`z`$ in §3 and the coefficient field for differential equations are stated. The status of He's record is explained.

## Not checked

- He's manuscript was read only by the prior-work audit, not by the solver or the referee. The 2019 paper is known to the solver and the referee only through citations.
- The computations behind Cowan's Theorem 7.1.
- What happens just beyond the dominant pole. The referee's numerical estimate puts the next singularity near 0.1606, which is not proved.
- Prior work on results 2 to 4, beyond the solver's own searches.

## Use of AI

The proof and the programs in this folder were written by an AI system (OpenAI's GPT-6.3 Astra). The programs in `audit/` were written by the AI referee (Anthropic's Claude). Another Claude agent applied the referee's fixes and wrote this page, which has not been refereed separately. The work was directed by Finnegan Norris. Please cite Cowan for the prediction and Archer, Gregory, Pennington and Slayden for the question.
