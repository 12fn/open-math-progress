# Many transmitters, and a receiver that hears only plus or minus

## In short

Many transmitters want to talk to one receiver. Their signals add up, and there is noise. **The receiver is very simple: it keeps only the sign, plus or minus, of what it gets.** Such receivers are of interest because they need little energy.

**The simplest plan is to take turns.** One transmitter sends, all others are silent. In engineering this is called *time division*, and the transmitters are called *users*. A user who is not sending is *idle*. For this receiver, taking turns with silent idle users is a very good plan. Is there anything better?

**Answer: with up to 102328 transmitters nothing is better, whatever the powers are. With 102329 or more transmitters of equal power, something is better, at least at one total power.**

**Why could anything else help at all?** The receiver compares the signal with zero. At low power another comparison point would be a little better. The idle users can arrange that: each one sends a tiny constant, and all these constants add up. Take 100,000 idle users. If each sends 0.00002, the sum is 2. But power goes with the square of the signal, so the total cost is only 100,000 · 0.00002² = 0.00004. With very many users a shift is almost free. With few users it costs more than it brings. The border is at 102328.

**How small is the gain?** For 102329 users our plan gains 0.000000000033 bits per use of the channel, which is 7 parts in a billion. For a million users the best gain that we found is about 1.2 percent, at low power. So this is a statement about the exact border and not advice for engineers. For practical numbers of users the message is: take turns, and be silent when it is not your turn.

![Left: the sum rate per unit of power for time division, for a million users and for the limit of infinitely many users. The curves differ only at low power, by a few percent. Right: the number of users from which on something is better than time division, for each total power. The lowest point is at 102328.76](figure/rates.svg)

**Status.** Draft, 9 pages. **The proof for up to 102328 users is computer-assisted.** It needs 508,325 small checks that nobody can do by hand. Two different programs did them. The part for 102329 or more users is one explicit example in exact arithmetic. Everything was found by AI sessions. No human expert has checked it. Details are [below](#status).

**The case of two users is not our claim.** B. Rassouli, M. Varasteh and D. Gündüz asked the question for two users and gave the first step of the proof. A paper of 2022 by S. Banik and co-authors, which we could not read, may contain that case. We claim only the case of three or more users.

## An example with numbers

This is the plan for 102329 users that beats taking turns with silent idle users. The noise has variance 1.

1. Time is divided into 102329 equal slots. In each slot one user is active.
2. Every idle user sends the constant −0.0000174. All of them together shift the signal by −1.7786.
3. The active user sends about −0.0048 most of the time. In one of 468 cases it sends 2.24.
4. So the receiver sees noise around −1.7834 most of the time, and around +0.462 in rare cases.

The total power is 0.0107766. The idle users take less than 0.3 percent of it.

| | rate in nats per use of the channel |
|---|---|
| this plan | 0.003421917603 |
| difference to time division with silent idle users | 0.0000000000227 |

One nat is 1.4427 bits. The program [check/law.py](check/law.py) proves that the difference is positive. It uses only whole numbers.

With 102328 users the same plan is worse than taking turns, by 0.000000000073 nats.

## The result

Let K be the number of users, and let P₁, …, P_K be their average powers. The receiver gets the sign of X₁ + … + X_K + Z, where Z is a standard normal variable. Its threshold is zero. Let g(P) = ln 2 − h(Φ(√P)), where Φ is the normal distribution function and h(q) = −q ln q − (1−q) ln(1−q). This is the best rate of a single user with power P.

**Time division with silent idle users:** one user at a time is active, for a share of time that is proportional to its power, and all others send 0. Its sum rate is g(P₁ + … + P_K).

**Theorem** (computer-assisted).

- **(a)** If K ≤ 102328, then the sum capacity is g(P₁ + … + P_K) for all powers. So time division with silent idle users is optimal for the sum rate.
- **(b)** For every K ≥ 102329 there is a total power P such that K users with *equal* powers P/K have a sum capacity larger than g(P).

The better plan in (b) is also a kind of time division, but its idle users are not silent. For unequal powers and K ≥ 102329 we say nothing.

## How the proof works

1. **From K variables to one.** Only the sum S of all signals matters. A shift of the sum costs power: for independent users the total power is at least Var S + (mean of S)²/K. So (a) follows from one inequality: the information in the sign of S + Z is at most g(Var S + (mean)²/K), for every random variable S. For two users this step is due to Rassouli, Varasteh and Gündüz.
2. **By hand:** the inequality holds if the mean of S is small, and if the power is very small or large. This uses some facts about the normal distribution. A few of them are checked by a program, in one or two variables.
3. **The rest** is a bounded region in the plane (power, mean). For each point three numbers give an upper bound for the information. This is a standard method (duality). The same three numbers work on a small rectangle around the point. The program covers the region with 508,325 such rectangles.
4. **The border.** Near one point the room is only 2 parts in 100 million. There the rectangles are tiny.

## What you have to trust

The program works with intervals: each number has a safe lower and upper bound. But this alone is not enough. For speed the program uses that certain functions rise or fall, and it takes each one at a certain end of a cell. If one end is wrong, the program is wrong and still says "CERTIFIED".

**So the word CERTIFIED is weak evidence.** We tested this. A referee session put 16 errors into the main program, one at a time. It said CERTIFIED every time.

What carries the weight:

- **A second program** by the referee session, with other formulas, another way of rounding, and its own exponential function and logarithm. It takes the list of rectangles from the first program and confirms every one. It rejects the list for 102329 users. It noticed nine of the 16 errors. The other seven did not change the list, and so they cannot be seen in it.
- **Reading.** Table 1 in the paper says for each factor which end is used, and why.

Other assumptions: the C library computes exp and log with an error below eight units in the last place (only the first program needs this), 64-bit mantissas (ordinary double precision would be too close), the compilers, the processor, and the Python package mpmath.

## Files

| Path | Contents |
|---|---|
| [paper/paper.pdf](paper/paper.pdf) | The draft paper, 9 pages. **Start here.** Section 1 has the statement, Sections 2 to 5 the proof of (a), Section 6 the proof of (b), Section 7 the computation and what has to be trusted, Section 8 searches and status |
| [check/run.sh](check/run.sh) | Runs everything |
| [check/law.py](check/law.py) | The proof of (b) in exact arithmetic |
| [check/dual.cpp](check/dual.cpp), [check/iv.h](check/iv.h) | The main program, and the interval arithmetic |
| [check/facts.cpp](check/facts.cpp), [check/pair8.cpp](check/pair8.cpp) | Two small parts of the proof (Lemmas 5 and 7) |
| [check/second/](check/second/) | The second program, by the referee session |
| [check/check.py](check/check.py), [check/gauss.py](check/gauss.py) | Tests with 45 digits |
| [check/logs/full.log](check/logs/full.log) | Output of the full run |
| [figure/figure.py](figure/figure.py), [figure/compute.py](figure/compute.py) | The picture and its numbers |

## Check it yourself

```sh
sh check/run.sh         # about one minute, should end with ALL CHECKS PASS
sh check/run.sh full    # the complete computation with both programs, about four minutes in all
cd paper && tectonic -X compile paper.tex
```

You need Python 3.9 or later and a C++ compiler, on an x86-64 processor. The full run also needs the Python package `mpmath` and 25 MB in the temporary folder. The variables `PYTHON` and `CXX` select the programs. The script

- proves (b);
- tests the lemmas with 45 digits. These are tests, not a proof;
- compares the bounds inside the main program with values that are computed in another way, and tests some of its rectangles directly;
- runs the main program for 1000 users, and for 102328 users near the critical point. For 102329 users it has to fail;
- plants 13 errors in the main program and says who notices them. Twelve are noticed, two of them by the program itself. One is noticed by nobody;
- with `full`: runs the main program completely (about 90 seconds), makes the list of rectangles, and checks it with the second program (about two minutes). **This is the main part of the proof of (a).**

If something is wrong, the script stops with the line `CHECKS FAILED` and a non-zero exit code.

## Credit and prior work

- **The question for two users, the reduction to one variable, and the averaging step:** B. Rassouli, M. Varasteh and D. Gündüz, *Gaussian Multiple Access Channels with One-Bit Quantizer at the Receiver*. The first version, [arXiv:1703.02324v1](https://arxiv.org/abs/1703.02324v1), Section V, states the formula for two users. One maximum there is supported by a plot. The journal version, Entropy 20 (2018), 686, [doi:10.3390/e20090686](https://doi.org/10.3390/e20090686), states the formula as a conjecture.
- **Two users, not read by us:** S. Banik, M. H. Rahman, M. Ranjbar, N. H. Tran and K. Pham, MILCOM 2022, [doi:10.1109/milcom55135.2022.10017986](https://doi.org/10.1109/milcom55135.2022.10017986), and the Master's thesis of S. Banik (University of Akron, 2022). They may contain a proof for two users. By its abstract, which is in the OpenAlex index, the paper treats two users only: for equal powers it gives an upper bound on the sum rate and a simple scheme that reaches it.
- **One user:** J. Singh, O. Dabeer and U. Madhow, IEEE Trans. Commun. 57 (2009), 3629–3639.
- **A moved threshold helps at low power:** T. Koch and A. Lapidoth, *At Low SNR, Asymmetric Quantizers Are Better*, IEEE Trans. Inform. Theory 59 (2013), 5498–5512, [arXiv:1201.2523](https://arxiv.org/abs/1201.2523). We have seen only the title and parts of the abstract.
- **Related, two users and a threshold that adapts:** M. Min, J.-I. Kong and T.-K. Kim, Sensors 23 (2023), 6004, [doi:10.3390/s23136004](https://doi.org/10.3390/s23136004).
- The duality bound is a standard tool.

**What the searches found.** On 24 December 2026 we searched DataCite, the web, and public lists of recent proofs made with AI, and we looked at the titles of 15 of the 16 works that cite the Entropy paper according to OpenAlex. We found nothing on more than two users with this receiver and average power constraints. GitHub and Google Scholar were not searched. If you know of earlier work, please open an issue.

## Status

- **The proof grew in four AI sessions** (all Claude models). The first one treated two and three users and saw that very many users can do better. The second one refereed this, went up to 50 users, and found the example for 102329. The third one refereed that and closed the gap up to 102328.
- **The fourth one refereed the proof for 102328** on 24 December 2026: sound with fixes. It wrote the second program. It found a rounding in the wrong direction in one line of the main program. The line is corrected. The effect was about 6 parts in 10¹⁵, and the corrected program makes exactly the same list.
- **When the paper was written,** every step by hand was proved again. The main program was put into a more readable form. It makes the same list, byte by byte.
- **This text was refereed by a further AI session** (also a Claude model) on 24 December 2026. It proved every step by hand again, read and ran the programs, and found no gap in the proof. It planted ten more errors in the main program; three of them were noticed by nobody. It corrected one number in a side remark (the gain for a million users), some counts and some wording. The corrections are included.
- Not in Lean. No peer review, no human expert.

## Use of AI

The proofs, the programs, the search for prior work and the writing were done by Claude models (Anthropic).

## Cite

See [CITATION.cff](CITATION.cff). Please also cite Rassouli, Varasteh and Gündüz for the question and the reduction.

This work is at [github.com/12fn/open-math-progress](https://github.com/12fn/open-math-progress/tree/main/papers/one-bit-receiver-many-users).

## Licence

Code, figure files and logs: Apache 2.0 ([LICENSE](LICENSE)). Paper: CC BY 4.0 ([LICENSE-paper](LICENSE-paper)).
