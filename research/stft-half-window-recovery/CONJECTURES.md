# Open questions

None of this is proved.

## 1. Is the conjecture true with high probability as the size grows?

This is the reading of "most" that we do not refute. Take random complex Gaussian signals, $`N=M=4L`$, $`W=2L`$ and the all-ones window. Does the probability of a second solution tend to 0 as $`L`$ grows, tend to a positive number, or neither?

What we saw, in floating point and with few trials at the larger sizes ([details](random-signals.md)):

| L | 2 | 3 | 4 | 5 | 6 | 8 | 12 | 16 |
|---|---|---|---|---|---|---|---|---|
| second solution, percent | 0 | 2.4 | 2.8 | 3.0 | 2.6 | 2.2 | 1.6 | 1.2 |
| trials | 5,000 | 5,000 | 100,000 | 5,000 | 5,000 | 10,000 | 1,000 | 500 |

From $`L=5`$ on the numbers fall. This fits a limit of 0 but does not show it: at $`L=16`$ there were only six cases. The examples in [every-hop.md](every-hop.md) show that the probability is positive for every $`L\ge3`$. They give no useful size, and say nothing about the limit.

The same question can be asked when $`N`$ grows and $`L`$ stays fixed. With $`L=4`$, $`W=8`$, $`M=16`$ we found 2.8 percent at $`N=16`$ and 1.2 percent at $`N=32`$ (62 of 5,000). A referee's program found 81 of 10,000 at $`N=32`$, so about 1 percent.

## 2. Does hop 2 recover almost every signal?

**Settled for the all-ones window with $`W=4`$ and even $`N`$, and refuted for $`N=9`$.** See [every-hop.md](every-hop.md#hop-two-the-answer-depends-on-whether-n-is-even-or-odd). Our trials were all at even $`N`$ (8, 16 and 32), which is why they found no second solution. A referee's floating-point run found 41 in 5,000 at $`N=9`$ and 8 in 3,000 at $`N=11`$. Open: is there an open set of failures for every odd $`N\ge9`$, and what happens for other windows?

## 3. How much overlap is enough?

We always take $`W=2L`$, the least overlap the conjecture allows. Is recovery of almost every signal true for some larger overlap, for example $`W\ge3L`$ or $`W\ge4L`$? We did no experiments there. In a referee's floating-point runs with the all-ones window and $`W=3L`$, no second solution was found with $`M=N`$ (3,000 signals each at $`N=12,L=2`$ and $`N=18,L=3`$, 2,000 at $`N=24,L=4`$). At $`N=24,L=4`$ with only $`M=4L=16`$ frequencies, 4 of 1,000 signals had a second matrix that fits the data, but none had one with smaller trace.

## 4. Longer signals

For $`N>4L`$ we have one exact example, at $`N=32`$, $`L=4`$. Is there an open set of failures for every $`L\ge3`$ and every $`N\ge4L`$?

## 5. Which windows fail?

The proof covers the all-ones window and windows close to it. In our experiments with random windows at $`N=16`$, $`L=4`$ about 2.7 percent of the pairs of window and signal had a strictly better competitor. Is there any non-vanishing window with $`W=2L`$, $`L\ge3`$, for which almost every signal is recovered?

## 6. What does a solver return?

A second solution shows that the program does not determine the answer. We did not run a solver on such signals, and do not know how far its answer is from the truth.

*Source.* The referee ran the first experiments. An earlier draft had none, and had no conjecture. The referee's counts and those of the page builder are kept apart in [random-signals.md](random-signals.md).
