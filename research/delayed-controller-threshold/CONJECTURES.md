# Open points

> **Nothing on this page is proved.** These are guesses based on computation, by an AI agent. The second AI referee confirmed some of the values in item 2 but did not test items 1 and 3; a later one tested item 1.

[Back to the page](README.md). Notation: $`b=\beta`$, $`g=g(b)`$, and $`P`$ is the periodic function of Theorem 4(b) in [proof.md](proof.md).

1. **$`P`$ is not constant for any $`b>1`$.** Proved only for $`b=6`$, with a computer. Evidence, in floating point: the variation over one period (largest minus smallest value, divided by the mean) is about 0.27, 0.9, 1.7, 3.8, 8.5 and 17.6 percent for $`b=2,2.5,3,4,6,10`$ ([variation.py](checks/variation.py)). The later AI referee found the same with a program of its own. For $`b<2`$ we have no reliable values.

2. **The bound $`\frac b{b+1}-g(b)<(b+1)^{-(b+3)}`$ holds exactly for $`b>b_0`$, with $`b_0`$ between 1.4 and 1.45.** It is proved for $`b\ge3/2`$. Evidence: the ratio $`r(b)=\big(\frac b{b+1}-g(b)\big)(b+1)^{b+3}`$, which must be below 1:

   | $`b`$ | 1 | 1.05 | 1.2 | 1.3 | 1.4 | 1.45 | 1.5 | 2 | 2.5 | 3 | 4 | 6 | 10 |
   |---|---|---|---|---|---|---|---|---|---|---|---|---|---|
   | $`r(b)`$ | 2.114 | 1.507 | 1.156 | 1.063 | 1.0058 | 0.9855 | 0.969 | 0.909 | 0.914 | 0.928 | 0.953 | 0.977 | 0.991 |

   The value at 1 is $`16(\frac12-\frac1{\mathrm e})`$. The values at 1.2, 1.5, 2, 2.5, 3, 4, 6 and 10 are certified, the others are floating point; the one at 1.45 is from the second referee. The ratio seems to have one minimum, about 0.908 near $`b=2.1`$.

3. **Theorem 8(d) without the hypothesis that $`e_2`$ is non-increasing.** Evidence: eight feedback functions. The tested pairs in which only $`e_1`$ is non-increasing were also ordered. This is weak evidence.
