# What the Lean file verifies

`Aloha.lean` is checked with Lean 4.33.1 and the built Mathlib of a [formal-conjectures](https://github.com/google-deepmind/formal-conjectures) checkout. Run `bash lean/check.sh`. If the checkout is not at `~/lean/formal-conjectures`, set the variable `FC` to its place. The script reads the toolchain version and the library paths from that checkout and does not change it. It also compares the list of axioms. `dominance` and `coin_laws` use none. The other six theorems use `propext`, `Classical.choice` and `Quot.sound`.

CDF below means the strict cumulative distribution function, the probability that each queue is *shorter* than a given length.

## What each part says

* **The two channels.** The users are ordered 1, 2, 3 in each Boolean triple. The first input of `received` is the transmitting set, the second is the vector of potential success bits. `weighted` gives expectations with integer weights in units of 1/20. Its flag is true for the shared bit. `coin_laws` proves that both laws are normalized and have the same individual success probabilities for every transmitting set (zero for absent users), and that the probabilities of both first bits being on differ. `dominance` proves that with the same bits a larger transmitting set never adds a success for users in the smaller one.
* **The CDF recursion.** `preimage` proves which queue lengths before a slot lead below a given length after it, for the recursion (P5) of the paper. Natural subtraction in it stops at zero. `geom` is the one-queue strict CDF in §4 of [proof.md](../proof.md). `late` averages over an independent arrival of probability 1/4, and `given` applies the two arrival averages with fixed service bits. `indep` and `shared` average over the service bits of the two channels.
* **The gap.** `evolve` starts from two independent stationary **single** queues, as in the second derivation in §4 of the proof. `checks/check.py` starts from empty queues instead. `rate` evaluates the joint CDF at (1,1), the probability that both queues are empty, and multiplies by 4/5. `limiting_gap` and `opportunity_limits` prove that both limits exist and lie strictly on the two sides of 33/160. For separate coins the CDF does not change with time. For the shared coin the sequence is monotone and bounded. The theorem assumes nothing about drift or limits.
* **Queues with given inputs.** `cand` and `backlog` are the supremum formula (1) of the proof for integer sequences. `late_solution` proves that it is finite, nonnegative and satisfies the queue recursion, if arrivals are nonnegative and the candidates tend to minus infinity at each time. `escape` proves that the queue diverges when the sums of arrivals minus services tend to plus infinity. `coalesce` proves that two solutions with the same input are eventually equal, when services are nonnegative and these sums tend to minus infinity.

## What is not in Lean

This is a partial formalization. Lean treats the CDF steps as explicit real functions and the queue paths as integer sequences. These steps are proved on paper only:

* that the functions are the distributions of the random queues,
* the two-sided stationary process, and the ergodic theorem that leads from mean drift to single paths,
* the conclusions about stability and about the open set of rates,
* Theorems 2, 3 and 4.

There is no Lean theorem about random queues or about a stability region.
