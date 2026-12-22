# How often do random signals have a second solution?

> **Status: written by an AI referee and checked by one more AI session**, the one that built this page. That session wrote its own program with a different method. A second referee, on our other machine, wrote a third one and found similar rates, for example 2.9 percent at $`N=16`$, $`L=4`$ (60,000 signals) and 2.3 percent at $`N=32`$, $`L=8`$ (6,000). Apart from single examples that are marked as exact, everything here is a floating-point experiment. **No rate is proved.**

## What is counted

* **Second solution** (called "failure" in the [referee report](audit-opus/AUDIT.md)): there is a positive definite matrix that is not $`xx^*`$, fits all the data, and has a trace that is no larger. For the all-ones window with $`W=2L`$ the trace is always equal.
* **Unique:** the program found a numerical certificate that $`xx^*`$ is the only solution.
* **Undecided:** neither.

A second solution does **not** mean that a solver returned a wrong signal. No solver was run on these signals. A solver may return the true matrix, another solution, or something in between. Many of the second solutions have very little room. At $`N=16`$ the referee looked, for each such signal, for the second solution whose smallest eigenvalue is largest. The median of this eigenvalue was only about $`10^{-5}`$ of $`\|x\|^2`$. A small eigenvalue does not mean that the second solution is close to $`xx^*`$. A referee computed the analytic centre of the set of all solutions for 102 such signals at $`N=16`$. An interior-point method aims at this point. Its best rank-one approximation gives a signal whose relative error, after the best global phase, has median 6 percent (1 to 17 percent for the middle 80 percent of the cases). This is a floating-point computation, not a run of a standard solver.

## Results

In every row $`W=2L`$ and $`M=4L`$. Signals have independent standard Gaussian entries, complex unless the row says real. "Random window" means a new complex Gaussian window for every signal. All other rows use the all-ones window.

| N, L | Signals and window | Referee: trials, second, undecided | Page builder: trials, second, undecided |
|---|---|---|---|
| 8, 2 | | not run | 5,000, 0, 0 |
| 16, 2 | | 5,000, 0, 0 | 5,000, 0, 0 |
| 32, 2 | | 1,000, 0, 0 | 1,000, 0, 0 |
| 12, 3 | | not run | 5,000, 120, 0 |
| 16, 4 | | 100,000, 2,499, 397 | 100,000, 2,783, 0 |
| 16, 4 | real | 100,000, 2,929, 454 | 10,000, 302, 6 |
| 16, 4 | random window | 10,000, 233, 130 | 10,000, 269, 59 |
| 20, 5 | | not run | 5,000, 149, 0 |
| 24, 6 | | not run | 5,000, 128, 0 |
| 32, 8 | | 6,000, 92, 40 | 10,000, 215, 0 |
| 32, 8 | real | 3,000, 113, 21 | not run |
| 48, 12 | | not run | 1,000, 16, 0 |
| 64, 16 | | not run | 500, 6, 0 |
| 32, 4 (M = 16) | | 1,000, 4, 9 | 5,000, 62, 0 |

**The two programs agree.** The page builder's counts are a little higher because the referee's program leaves the cases with least room undecided. We ran both on the same 6,500 signals of the referee ($`N=16`$ and $`N=32`$, all-ones window). They never contradicted each other. Of the 40 signals that the referee's program left undecided, ours found a second solution for 35 and none for 5.

**What is exact.** With the all-ones window, the page builder's program confirms each second solution in whole-number arithmetic: the lag sums vanish exactly and the matrix is positive definite. So the counts of second solutions in that column are lower bounds that do not depend on rounding, for these pseudo-random signals. The counts "unique" are floating point, and so are all counts for random windows.

**Sampling error.** For 2,783 in 100,000 the usual 95 percent range is 2.7 to 2.9 percent. For 215 in 10,000 it is 1.9 to 2.4 percent.

**Hop 2.** No second solution was found at $`N=8,16,32`$. For even $`N`$ and $`W=4`$ there is a proof that almost no signal has one. For odd $`N`$ this is false: a referee's floating-point run found 41 in 5,000 at $`N=9`$. See [every hop](every-hop.md#hop-two-the-answer-depends-on-whether-n-is-even-or-odd).

## Comparison with the paper and the survey

* The paper runs 100 complex Gaussian trials for each choice of parameters at $`N=32`$, with $`M=4L`$ and the all-ones window (Section V). Its Figure 2 shows success probability 1 for $`L=8`$, $`W=16`$, which is a row above.
* At a rate of 1.5 percent, 100 trials show no failure with probability $`0.985^{100}\approx0.22`$. At our 2.15 percent it is 0.11. This assumes that every signal with a second solution would be noticed. That need not be so, since a solver can still return the true matrix or one very close to it.
* A later survey by [Bendory, Beinert and Eldar](https://arxiv.org/abs/1705.09590) (Figure 4.2) reports 100 Gaussian trials for each choice at $`N=40`$, and counts recovery errors below $`10^{-4}`$ as success.

So the rates here do not contradict the published simulations. They also do not say how STliFT performs in practice.

## An exact example at the size plotted in the paper

One of the referee's random signals with $`N=M=32`$, $`L=8`$, $`W=16`$ was rounded to fractions with denominator $`2^{50}`$. Its second solution was then confirmed exactly: all lag sums vanish, and $`xx^*+H`$ is positive definite. The numbers are in [`complex_example.json`](checks/complex_example.json), and [`exact_examples.py`](checks/exact_examples.py) checks them with separate code. As in the [proof](proof.md#3-a-full-dimensional-ball), all signals close enough to this one have a second solution as well.

For the all-ones window at $`N=32`$, $`L=4`$, $`M=16`$ the referee had numerical evidence only. An exact example is now on the page [every hop](every-hop.md#longer-signals-and-fewer-frequencies).

## How the programs work

Take the all-ones window. For a signal $`x`$, exactly one of two things is true.

1. Some change $`H`$ that the data cannot see is positive definite on the vectors orthogonal to $`x`$. Then $`xx^*+tH`$ is a second solution for all small $`t>0`$.
2. Some nonzero positive semidefinite combination $`Y`$ of the measurement matrices has $`Yx=0`$. If its rank is $`N-1`$, then $`xx^*`$ is the only solution.

The referee's program (`num.py`) follows a barrier function through the positive definite matrices. The page builder's program ([`random_signals.py`](checks/random_signals.py)) minimizes a smooth function of $`Y`$ without constraints, by Newton steps in a trust region. Its minimum is a matrix $`H`$ as in case 1. If there is no minimum, the iteration runs into a $`Y`$ as in case 2. The output of all runs is in [`random_signals.log`](checks/random_signals.log).

For a general window the trace is not fixed by the data. There the programs look for a second matrix whose trace is not larger (referee) or strictly smaller (page builder).
