# When does a bucket brigade balance itself?

> **Checking status (24 December 2026): AI-generated, read by three AI referees, no human review.** An AI agent (Claude) wrote the [proofs](proof.md). Three AI referees (Claude), each in a separate session, read them: one Sections 1 to 5, one Section 6, one what was added after those two reports. Each said "sound with fixes", and the fixes are in. Theorem 14 was found by the third referee and has been checked by two other AI sessions only, the second one on our other machine. That session read the paper version of all these proofs, with its own programs, and found it sound with small fixes. A separate AI audit looked for prior work, but Theorems 13 and 14 were not part of that search. There is no Lean proof. No human has read any of this, and the page has not been re-checked on our other machine yet.

Workers stand along a line. Each carries one item forward at a constant speed. Nobody can overtake: a fast worker behind a slow one has to walk at the slow speed. When the last worker finishes, everybody walks back at once and takes over the item of the worker behind. The first worker starts a new item. Such a line is called a bucket brigade.

With luck the line *balances itself*: the places where items change hands settle, and from then on each worker always covers the same stretch. Nobody plans this. **For which speeds does it happen, wherever the workers start?**

J. J. Bartholdi III and D. D. Eisenstein proved in 1996 that it happens when the workers are ordered from slowest to fastest. For three workers the full answer was stated in 1999. For four or more it has been named as an open problem. We give a proof for three workers, two simple guarantees for any number of workers, and lines that look safe but can get trapped in a slower rhythm for ever.

This is a mathematical model. It is not advice for real warehouses.

**Links:** [proofs](proof.md) · [prior work and credit](PRIOR_WORK.md) · [conjectures and open questions](CONJECTURES.md) · referee reports [A](audit/AUDIT-A.md), [B](audit/AUDIT-B.md), [2](audit/AUDIT-2.md)

## A small example

Take five workers with speeds 1, 4, 8, 9, 10 (line lengths per unit of time). At best they finish 1 + 4 + 8 + 9 + 10 = 32 items per unit of time. Put them in two orders and let both lines begin at the same places.

![Position against time for the same five workers in two orders. Top: the hand-over places settle. Bottom: a pattern of three items repeats.](picture.svg)

* **Order 1, 4, 8, 9, 10.** The line balances. The output approaches 32.
* **Order 4, 1, 9, 8, 10.** The line falls into a pattern that repeats every three items. The worker of speed 4 is stuck behind the worker of speed 1 for part of two items out of three. The output is 405/13 = 31.15, that is 2.6% less.

The trapped pattern in numbers, with places in units of 1/135 of the line:

| Item | places at the start of the item | time taken | stuck |
|---|---|---|---|
| A | 0, 8, 21, 37, 75 | 6/135 | worker 1 |
| B | 0, 14, 14, 75, 85 | 5/135 | worker 1 |
| C | 0, 19, 19, 59, 115 | 2/135 | nobody |

After item C the places are those of item A again.

The second line also has a balanced state. If it starts close to that state, it returns to it. But if all five workers begin at the start of the line, it ends up in the trap. So it matters where the workers begin, although the last worker is the fastest.

## Two different questions

The workers are numbered from the start of the line, $`v_i`$ is the speed of worker $`i`$, $`n`$ is the number of workers, and $`V=v_1+\dots+v_n`$. There is exactly one balanced state. Its output is $`V`$, the best possible.

* **Stable** means: after a *small* disturbance the line returns to balance. This is decided by the **root test**: all solutions $`z`$ of $`v_nz^{n-1}+\dots+v_2z+v_1=0`$ have size below 1.
* **Balances from every start** is more: the line approaches the balanced state wherever the workers begin.

## Main results

1. **Three workers.** The line balances from every start exactly when $`v_1\lt v_3`$ and $`v_2\lt v_1+v_3`$. This statement is from 1999, where it rests on eigenvalues and a computer search. We give a proof, which also covers the edge of the region. We know of no published proof.

2. **Four or more workers: stable, and still trapped.** For every $`n\ge4`$ there are speeds for which the balanced state is stable, but the line, started elsewhere, settles into a repeating pattern with lower output. The trap also catches all starts close to it. In one family of such lines the output comes as near as we like to $`(n-1)/2^{n-2}`$ of the best, and never reaches or goes below that value. This bound belongs to that family only.

3. **Two guarantees for any number of workers.**
   * If the last worker is faster than all the others together, $`v_1+\dots+v_{n-1}\lt v_n`$, the line balances from every start, whatever the order of the others. One cannot replace $`v_n`$ by $`c\,v_n`$ with a constant $`c>1`$.
   * If only the first worker is out of order, $`v_2\le v_3\le\dots\le v_n`$, and $`v_1(v_1-v_2)\lt v_2(v_n-v_{n-1})`$, the line balances from every start (Theorem 14). This condition is sufficient, not necessary. The root test alone is not enough here: (8, 1, 38, 38, 40) passes it and has a trap.

4. **Four workers, a partial map.** If $`v_3\ge v_4`$ and $`v_2\ge v_1`$, we know exactly when the balanced state is both stable and reached from every start: when the root test holds and the slower of workers 2 and 3 is slower than $`v_1+v_4`$. But these two conditions are not enough for all four-worker lines, because there are further traps. The 1999 paper remarks, without printing an example, that for more than three workers a fastest last worker is not enough. We give lines with the fastest worker last that even pass the root test and still get trapped.

## Trapped lines

All these lines pass the root test, so a small disturbance of the balanced state dies out. All have a trap. The main family, with whole speeds:

| n | speeds from the start of the line | items per cycle | output / best | lower limit in the family |
|---|---|---|---|---|
| 4 | 729, 2430, 2700, 1000 | 3 | 0.7562 | 3/4 |
| 5 | 6561, 29160, 48600, 36000, 10000 | 4 | 0.5083 | 1/2 |
| 6 | 59049, 328050, 729000, 810000, 450000, 100000 | 5 | 0.3212 | 5/16 |
| 7 | 531441, 3542940, 9841500, 14580000, 12150000, 5400000, 1000000 | 6 | 0.1953 | 3/16 |
| 8 | 4782969, 37200870, 124002900, 229635000, 255150000, 170100000, 63000000, 10000000 | 7 | 0.1158 | 7/64 |

Other kinds of traps:

| Speeds | items per cycle | output / best | last worker strictly fastest | from |
|---|---|---|---|---|
| (16, 32, 18, 31) | 4 | 0.9912 | no | Theorem 12 |
| (33, 28, 4, 48) | 5 | 0.99964 | yes | Theorem 12 |
| (4, 1, 9, 8, 10) | 3 | 0.9736 | yes | Theorem 12 |
| (8, 1, 38, 38, 40) | 3 | 0.9865 | yes | Theorem 12 |
| (1, 7, 20, 25, 12) | 3 | 57/65 = 0.877 | no | second family, Theorem 13 |

**Items finished in time 0.** In both families several items are finished at one instant: a group of workers waits at the end of the line, and after the next item is done the following ones are done in time 0. That follows from the rules of the model, and the 1999 paper itself counts such items in its three-worker cycles. All slower cycles that we give for six workers and more contain them. The "only if" parts of Theorems 1 and 10 also use such items in some cases. The four examples from Theorem 12, for four and five workers, contain none.

## Proved, computed, open

| Statement | Status |
|---|---|
| Three workers: balance from every start exactly when $`v_1\lt v_3`$ and $`v_2\lt v_1+v_3`$ | Proved (Theorem 1). Statement from 1999; no published proof that we know of |
| Any n: the root test decides recovery from small disturbances | Lemma 2. Follows from the linear system in the 1996 paper; not claimed as ours |
| Every n from 4 on: an open set of speeds with a stable balance and an attracting slower cycle; explicit speeds | Proved (Theorems 4, 5) |
| Output of that cycle: $`(n-1)(v_1+v_n)/V`$ of the best; always above $`(n-1)/2^{n-2}`$, which is approached but not reached | Proved for this family only (Theorem 6) |
| Any n: $`v_1+\dots+v_{n-1}\lt v_n`$ is enough | Proved (Theorem 7). That a constant above 1 is not enough follows, for a stable balance, from the 1999 paper |
| Any n with $`v_{n-1}\lt v_n`$: an explicit inequality that allows small departures from increasing speeds, for example (51, 50, 80, 100) | Proved (Theorem 9). The inequality is clumsy. That sufficiently small departures from strictly increasing speeds do no harm already follows from the 1996 paper by continuity |
| Any n: if every middle worker has $`v_i\ge v_1+v_n`$, the line does not balance from every start | Proved (Section 5d) |
| Any n from 3 on: a second family of slower cycles; from n = 5 on it contains lines that pass the root test | Proved (Theorem 13). Not part of the prior-work search |
| Any n from 3 on: only worker 1 out of order, with the inequality of result 3 | Proved (Theorem 14). Sufficient, not necessary. Read by two other AI sessions only; not part of the prior-work search |
| Four workers, $`v_3\ge v_4`$ and $`v_2\ge v_1`$: exact condition for stable and balanced from every start | Proved (Theorem 10) |
| Four workers, $`v_3\lt v_2\le v_4`$ and $`v_1\le\frac89v_3`$: balance from every start | Proved (Theorem 11) |
| The conditions of Theorem 10 are not enough for all four-worker lines; stable with $`v_2\le v_3\le v_4\le v_5`$ is not enough for five | Proved by exact cycles (Theorem 12) |
| Four workers, other lines | Open, except where the root test, Section 5, Theorem 12 or Theorem 13 decides. [Two conjectures](CONJECTURES.md) |
| Worst output over all cycles of stable lines | Open. Proved only: above $`1/2^{n-1}`$ of the best |
| A line with a root larger than 1 in size: can it still reach balance from every start? | Open from n = 4 on. For three workers: no |

## Why it is true, in short

* **Three or four workers.** Let $`T_k`$ be the time for item $`k`$. For three workers, and in the settled cases for four, $`T_{k+1}`$ is the largest of a few linear expressions in the earlier times. From this one can build a quantity that stays bounded and changes in one direction whenever $`T_{k+1}\ne T_k`$. So the times stop changing, and the only constant time belongs to balance.
* **A fast last worker.** If $`v_n`$ exceeds the sum $`S`$ of the others, the spread between the largest and smallest item times shrinks at least by the factor $`S/v_n`$ in the long run. So it is 0.
* **The main trap.** Let the middle workers be fast. They all run to the end of the line and pile up there. The next items are finished at once, and all workers are back near the start together. The pattern repeats.

The full proofs are in [proof.md](proof.md).

## What is not known

The complete answer for four workers is open, and so is the largest possible loss. The first condition in result 3 and the inequality of Theorem 9 may have been published before: several papers on this subject could not be read, and two of their abstracts speak of a sufficient condition. See [PRIOR_WORK.md](PRIOR_WORK.md).

## Credit

* **J. J. Bartholdi III and D. D. Eisenstein**, *A production line that balances itself*, [Oper. Res. 44 (1996), 21–34](https://doi.org/10.1287/opre.44.1.21): the model, and balance when workers go from slowest to fastest. They also report, from simulations with work stations, long-term behaviour that depends on the starting positions.
* **J. J. Bartholdi III, L. A. Bunimovich and D. D. Eisenstein**, *Dynamics of two- and three-worker "bucket brigade" production lines*, [Oper. Res. 47(3) (1999), 488–491](https://doi.org/10.1287/opre.47.3.488): the three-worker statement, the necessity of $`v_1\lt v_n`$ for every $`n`$, the three-worker form of our first family (there the balanced state is not stable), and the remark on a fastest last worker.
* **Y. Alghouass, A. Driouch, M. Lagmah and F. Meunier**, *Bucket brigades: uniqueness of the fixed point and three-worker asymptotics*, [arXiv:2604.17127](https://arxiv.org/abs/2604.17127) (2026): the balanced state is unique for every number of workers; the 1999 paper gives no proof for three workers outside $`v_1\lt v_2\lt v_3`$; four or more workers are an open problem.
* Theorem 13 (the family, a short proof and the example) comes from referee B, and Theorem 14 with its proof from the third referee. Both referees are AI sessions.

We found no earlier version of the explicit trapped lines, of the first guarantee, or of the four-worker result. That means: not in what we could open. [PRIOR_WORK.md](PRIOR_WORK.md) says what we did not read.

## Run the checks

```sh
bash verify.sh          # about a minute
bash verify.sh full     # adds longer random runs and a C++ program
```

Python 3.10 or newer with numpy, scipy and sympy is needed. The short run stays below 1 GB of memory and uses no network. Two models of the line, written separately, are used: [check_model.py](checks/check_model.py) moves the workers event by event, [line_paths.py](checks/line_paths.py) computes their paths. Trapped cycles are checked in exact fractions. The script also alters nine statements and makes sure that each is rejected. [Section 7 of the proofs](proof.md#7-what-was-checked-by-program) says what each program checks. The programs test examples; for all other lines the proofs are what counts.
