# Half-window overlap does not guarantee STliFT recovery of almost every signal

> **Checking status (22 December 2026): AI-generated, read by two AI referees, no human review.** The main results ([proof.md](proof.md)) were written by an AI agent (OpenAI GPT-6.3 Astra, via Codex), then attacked by a separate AI referee from another vendor (Anthropic Claude). The referee found no error in the proofs and asked for a more careful reading of the word "most". This has been applied. The first referee has not read the corrected text. **Re-checked on our other machine by a separate AI session** (also Claude): it proved both theorems again by hand, checked every example and the counts with its own programs, and found no wrong mathematical statement. It had no network, so it did not compare the quotations with the paper. Its corrections of scope and wording are included. A third AI session compared the first example with its own floating-point program: the measurements and the trace stay the same, and the second answer is positive definite at sampled points of the ball. The pages on [random signals](random-signals.md) and [every hop](every-hop.md) give their own status at the top. Lean checks the core of the first example only, see below.

**STliFT is a method that rebuilds a signal from the strengths of its short-time Fourier transform. We give a whole ball of signals for which a second answer fits the data and is exactly as good.** Neighbouring windows overlap by half, as Conjecture IV.1 of Jaganathan, Eldar and Hassibi (2016) asks. So the conjecture is false if "most signals" means almost every signal, or a generic signal. **It is not refuted if "most" means with high probability.** The paper does not define the word.

**Links:** [proof](proof.md) · [random signals: how often?](random-signals.md) · [every hop from 3 on](every-hop.md) · [prior work and credit](PRIOR_WORK.md) · [open questions](CONJECTURES.md) · [scope of the Lean proof](lean/faithfulness.md) · [referee report](audit-opus/AUDIT.md)

## In plain words

Slide a short window along a sound recording. At each stop, measure how strong each frequency is inside the window. This gives a spectrogram. It contains strengths only, and the phases are lost. Can the recording be rebuilt from the strengths? The same question comes up in optics and microscopy, where detectors record only intensity.

STliFT is one way to do it. It does not look for the signal $`x`$ itself but for the table $`X=xx^*`$ of all products of two entries. The measured strengths are linear in this table. So one can ask a computer for a table that fits the data, is positive semidefinite, and has the smallest possible trace. This is a convex problem with no false optima. If the true table is the only solution, the signal follows from it, up to one global phase.

The authors proved that this works for almost all signals in two special cases. In general they made a conjecture: the solution is unique for "most" signals as soon as neighbouring windows overlap by at least half (and there are enough frequencies). They based it on simulations.

**Our answer.** Take signals of length 16, a window of eight ones, and move it by 4 each time. We give one signal, and a fixed change $`H`$ of its table, which none of the measurements can see. The changed table is still positive definite and has the same trace. So it is a second solution. The same $`H`$ works for every complex signal in a small ball around the first.

**A look at the example.** The signal is $`(-4,1,-3,-4,3,-3,4,-4,-1,3,-6,1,2,-2,6,-1)`$. When the window covers the first five entries, the measurements see only five sums of the table: along its diagonal, along the next diagonal, and so on. In units of 1/100000, the change along the first two is

| Diagonal | Changes seen by this window | Sum |
|---|---|---|
| main | 0, 160393, −244890, 40965, 43532 | 0 |
| next | 117479, 122302, −223436, −16345 | 0 |

The same happens on every diagonal and for every position of the window.

## Exact statements

**The conjecture**, from p. 4 of the [preprint](https://arxiv.org/pdf/1508.02820#page=4):

> The convex program (4) has a unique solution $`X_0=x_0x_0^\star`$, for most non-vanishing signals $`x_0`$, if (i) $`w`$ is non-vanishing (ii) $`2L\le W\le\frac N2`$ (iii) $`4L\le M\le N`$.

Here $`N`$ is the length of the signal, $`W`$ the length of the window $`w`$, $`L`$ the hop (how far the window moves), and $`M`$ the number of frequencies measured. The window is padded with zeros at the ends and does not wrap around. Program (4) minimizes the trace over positive semidefinite matrices that fit all measured intensities.

**Theorem 1.** Let $`N=M=16`$, $`W=8`$, $`L=4`$, with the all-ones window. For every complex signal within distance $`10^{-4}`$ of the one above, program (4) has at least two solutions: the true matrix and a positive definite one.

**Theorem 2.** Let $`N=M=4L`$ and $`W=2L`$, where some whole number $`k\ge1`$ satisfies $`4k\le L`$ and $`3L<13k`$. This covers every multiple of 4 and every $`L\ge40`$.

* For the all-ones window there is a nonempty open set of signals with at least two solutions.
* Arbitrarily close to the all-ones window there are open sets of windows, and for them open sets of signals, where the true matrix is **strictly worse** than another one that fits the data. Then the true matrix is not a solution at all.

Smaller examples, each checked in exact arithmetic, extend this to [every hop $`L\ge3`$](every-hop.md). At hop 2 there is an example with $`N=9`$, while for even $`N`$, $`W=4`$ and the all-ones window almost every signal is recovered.

## What this refutes, and what it does not

* **Refuted:** recovery of almost every signal, and recovery of generic signals. The ball has positive volume.
* **Not refuted:** recovery with high probability. The paper uses "almost all" in its theorems and "most" in this conjecture, which it says is "[b]ased on extensive numerical simulations". It reports success "with very high probability" over 100 random complex Gaussian signals for each choice of parameters. A [later survey](https://arxiv.org/abs/1705.09590) writes that "it seems that for $`W\ge2L`$" recovery is exact. Nothing here contradicts these simulations.
* **Not affected:** the paper's theorems. Theorem III.1 is about signals, not about the program. Theorem IV.1 assumes that some entries are known. Theorem IV.2 has hop one.
* **Not claimed:** that two different signals have the same data. Our second solution is a matrix of full rank and does not come from a signal.
* **Not covered:** windows longer than twice the hop. All our examples have $`W=2L`$, the smallest overlap that the conjecture allows. For $`W>2L`$ we prove nothing.
* **Not tested:** what a solver returns for these signals.

**How often does it happen?** For random complex Gaussian signals and the all-ones window, a second solution was found for 1.5 to 3 percent of the signals at two sizes. "Failure" here means only that a second solution exists. It does not mean that a solver returned a wrong signal.

| Size | Program | Signals | Second solution found | Undecided |
|---|---|---|---|---|
| $`N=16`$, $`L=4`$ | referee | 100,000 | 2,499 (2.5 %) | 397 |
| $`N=16`$, $`L=4`$ | page builder | 100,000 | 2,783 (2.8 %) | 0 |
| $`N=32`$, $`L=8`$ | referee | 6,000 | 92 (1.5 %) | 40 |
| $`N=32`$, $`L=8`$ | page builder | 10,000 | 215 (2.2 %) | 0 |
| $`N=16`$, $`L=4`$ | second referee | 60,000 | 1,720 (2.9 %) | 1 |
| $`N=32`$, $`L=8`$ | second referee | 6,000 | 140 (2.3 %) | 0 |

These are floating-point experiments, each run by one AI session. No rate is proved, and nothing follows for large $`N`$. The second size is one for which the paper plots success probability 1, from 100 trials. This is no contradiction: at a rate of 1.5 percent, 100 trials show no failure with probability 22 percent, even if each failure would be noticed. At 2.15 percent it is 11 percent. Details are on [a separate page](random-signals.md).

## Why it works

The measurements at one window position see the table only through its *lag sums*: for each distance $`d`$, the sum of the entries $`X_{i,i+d}`$ inside the window. When $`N=4L`$ and $`W=2L`$ there are six window positions, and few enough lag sums that many changes $`H`$ make all of them zero. We also need $`xx^*+H`$ to be positive. This is a condition on $`x`$, and it holds for some signals and not for others. Where it holds strictly, it still holds after a small change of $`x`$. This gives the ball.

For the all-ones window every signal entry is covered exactly twice. So the data fix the trace, and minimizing it does not help. If the window is tilted slightly, the balance breaks, and the other matrix can win.

## What Lean proves and what it does not

Lean 4 with Mathlib checks the case $`N=M=16`$, $`L=4`$, $`W=8`$ with the all-ones window. Only the axioms `propext`, `Classical.choice` and `Quot.sound` are used.

* **Proved:** the measurements are the squared short-time Fourier magnitudes. There is a nonempty open set of signals for which the program has two different solutions. Recovery fails to hold almost everywhere, for every measure that gives positive weight to nonempty open sets, such as volume.
* **Not in Lean:** the radius $`10^{-4}`$, Theorem 2, other hops, other windows, and all rates.

See [lean/faithfulness.md](lean/faithfulness.md).

## Credit

* **The method and the conjecture** are due to Kishore Jaganathan, Yonina C. Eldar and Babak Hassibi, *STFT Phase Retrieval: Uniqueness Guarantees and Recovery Algorithms*, [arXiv:1508.02820v3](https://arxiv.org/abs/1508.02820), [*IEEE Journal of Selected Topics in Signal Processing* 10(4) (2016), 770–781](https://doi.org/10.1109/JSTSP.2016.2549507). We compared the quotations with the preprint. We could not read the journal text.
* **Failures at large hops were reported before.** Dennis L. Sun and Julius O. Smith III ([2012](https://arxiv.org/abs/1209.2076)) used the same kind of program for spectrograms. At the largest hops only 15 to 65 percent of their 20 test signals were recovered. Their windows seem to fall just outside the conjecture.
* **That a positive semidefinite competitor can exist although the signal is unique** is also known for another, abstract system: [VESPER-QUORUM](https://doi.org/10.5281/zenodo.23124549) (2026).
* **The integer example** came from an earlier AI search for this project.
* **What we add**, as far as a limited search shows: an exact second solution under the conditions of the conjecture, the open sets, the further hops, the nearby windows, and the rates.

We found no earlier answer. GitHub was searched only once, by topic, and we do not claim to be first. See [PRIOR_WORK.md](PRIOR_WORK.md).

## Running the checks

From this folder, run `bash verify.sh`. It uses `python3`, or the program named in the variable `PYTHON`. The first part needs only Python 3 and takes a few seconds. The random signals need numpy. The Lean step needs `lean` on the path and a checkout of [formal-conjectures](https://github.com/google-deepmind/formal-conjectures) with a built Mathlib. Its place is read from the variable `FC`, and the default is `~/lean/formal-conjectures`. We used Lean 4.33.1.

| Command | What it checks |
|---|---|
| `python3 checks/check.py` | Theorem 1 in exact arithmetic: all lag sums are zero, 16 positive leading minors, the radius. Also that the numbers printed in `proof.md` are the ones checked. |
| `python3 checks/mutate.py` | Five damaged versions of the example are rejected. |
| `python3 checks/nearby_window.py` | One exact window close to all ones for which the true matrix is strictly worse. |
| `python3 checks/hop_two.py` | The example for hop 2 and $`N=9`$, with its radius. |
| `python3 checks/exact_examples.py` | The examples for hops 3, 5, 7, 11, for $`N=32`$ with $`L=4`$ and $`L=8`$, and the rule that carries them to every hop. |
| `python3 checks/random_signals.py 16 4 2000 7001` | 2,000 random signals. Each second solution is confirmed in exact arithmetic. `verify.sh` also asks that their number lies between 40 and 80 (we get 60). |
| `bash lean/run.sh` | Compiles the Lean files and prints the axioms. |
| `bash verify.sh` | All of the above, and that Lean rejects altered data. |

Not part of `verify.sh`: `checks/compare.py` runs both rate programs on the same signals, and `lean/generate.py` rebuilds `Data.lean`. The programs in `audit-opus/programs/` are the referee's own. Run them from that folder.
