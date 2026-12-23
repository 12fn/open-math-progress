# Patterns seen but not proved

Everything in the first four sections is **unproven**.

**Conjectures A, B and C rest on floating-point evidence only.** The AI referee read them and did not test them. We ran the commands again, on the same computer, and the results agree with the text. That is a repetition, not an independent test. The commands need NumPy and are run from the folder `checks/`.

## Conjecture A. One fixed rate is enough for M ≤ 12

*For $`9\le M\le12`$, $`N>M`$, and any fixed $`P_D`$ (or any fixed $`P_F`$), the unique optimal placements at the different values of the other rate can be compared with each other.*

* **Evidence.** `python3 fixed_line_scan.py 9 13 720` uses a grid with step 1/720 in both rates. It found no failure at any fixed $`P_D`$ or $`P_F`$ for $`M=9`$ to $`12`$. As a control, the same scan sees 3, 3, 4 and 20 pairs that cannot be compared when both rates vary.
* **Why believe it.** The two regions that conflict are far apart: one near the diagonal, one near $`P_D=1`$. For small $`M`$ no horizontal or vertical line met both.
* **Reason for doubt.** At $`M=13`$ the failing range of $`P_D`$ is only about 0.52 to 0.53, with leads below 0.0002. A thinner one could hide between grid lines at $`M=11`$ or $`12`$.
* **Where it stands.** No proof was attempted. The certificates used for $`M\le8`$ do not compare optima along lines.

## Conjecture B. Failure on lines for every large M

*For every $`M\ge15`$ there is a $`P_D`$ at which two unique optimal placements cannot be compared, and also a $`P_F`$.*

* **Evidence.** $`M=13`$ (fixed $`P_D`$) and $`M=16`$ (fixed $`P_F`$) are proved in Proposition 8.1. The scan found both kinds for each $`M`$ from 15 to 22 (`fixed_line_scan.py 15 15 720` and `fixed_line_scan.py 16 22 120`). For $`M=14`$ it found neither with step 1/720.
* **Why believe it.** The number of different optima, and of pairs that cannot be compared, grows quickly: 25 pairs at $`M=14`$ and 365 at $`M=20`$ with step 1/120.
* **Where it broke.** The two limits used for all $`M\ge13`$ in the main proof have different $`P_D`$ and different $`P_F`$. They say nothing about one line.

## Conjecture C. Share of single detectors near the diagonal

*Fix $`\mu>\log2`$, let $`P_F=\mu/M`$ and let $`P_D`$ decrease to $`P_F`$. As $`M\to\infty`$, the share of detectors that stand alone in an optimal placement tends to $`(\log2)/\mu`$.*

* **Evidence.** `python3 near_diagonal_scan.py`, all partitions for $`M=13`$ to $`26`$. For $`\mu=2`$ the last four shares are 0.348, 0.333, 0.360, 0.346, against 0.347. For $`\mu=1`$ they are 0.739, 0.750, 0.680, 0.731, against 0.693. The agreement is loose. One detector changes the share by 0.04.
* **Why believe it.** Splitting a site of $`s`$ detectors into $`s`$ single ones gains when the other sites show no positive signal with probability above 1/2. With $`m`$ single detectors that probability is about $`e^{-\mu m/M}`$, so the balance is at $`m=M(\log2)/\mu`$.
* **What is proved.** For $`\mu=1`$, at least about $`0.64M`$ single detectors (Lemma A).
* **Where it broke.** Lemma A ignores the event that a large site shows exactly one alarm and is still below the threshold. A matching upper bound needs control of the sizes of the large sites.

## Conjecture D. Perfect detection with a discount

*Fix $`\beta>0`$ and replace the recursion (7.1) of [proof.md](proof.md) by*

```math
B_0=1,\qquad B_n=1+\beta\max_{0\le r<n}(1-f^{\,n-r})B_r .
```

*Then for $`0<f_1<f_2<1`$ every optimal sequence of $`n`$ detectors at $`f_2`$ majorizes every optimal sequence at $`f_1`$.*

For $`\beta=1`$ this is Theorem 7.1.

* **Evidence.** Exact fractions, not floating point. The AI referee, who proposed it, tested $`\beta=1/10,\,1/2,\,9/10,\,1,\,3/2,\,5`$ for $`n\le16`$ at 123 values of $`f`$ (`python3 audit-opus/ref_ext.py`). A separate program tested the five values other than 1 for $`n\le12`$ at 93 values of $`f`$ (part D of `python3 checks/check_equal_sites.py`). Both commands are run from the main folder.
* **Where it stands.** No proof. We have not worked out which steps of section 7 carry over.

## Patterns that failed or were settled

* *At $`P_D=1`$ an optimal placement has nearly equal parts and a tail of ones.* Suggested by samples for $`M\le26`$, **false**: (9,8,6,5,2) for $`M=30`$, $`P_F=0.75`$.
* *At $`P_D=1`$ the optimal placements are totally ordered.* Proved, Theorem 7.1.
* *Every step of the ladder for $`M=6,7,8`$ is needed.* Proved, Proposition 3.2.
* *At a fixed $`P_D`$ the optimal placements can always be compared.* True on the grid for $`M\le12`$, **false** at $`M=13`$.
