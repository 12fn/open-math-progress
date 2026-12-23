# Patterns seen but not proved

**Conjectures A to D are our own questions.** They are not from the paper of Malik, Martins and Swami.

| | Status |
|---|---|
| A | open |
| B | proved for a fixed detection rate and $`M\ge50{,}000{,}000`$. Open for smaller $`M`$, and for a fixed false alarm rate apart from $`M=16`$ |
| C | open. A related statement at a fixed detection rate is proved |
| D | proved |

The proofs are in [discounts-and-large-numbers.md](discounts-and-large-numbers.md).

**What is open in A, B and C rests on floating-point evidence only.** The first AI referee read the three conjectures and did not test them. We ran the commands again, on the same computer, and the results agree with the text. That is a repetition, not an independent test. The commands in sections A to C need NumPy and are run from the folder `checks/`, unless another folder is named.

## Conjecture A. One fixed rate is enough for M ≤ 12

*For $`9\le M\le12`$, $`N>M`$, and any fixed $`P_D`$ (or any fixed $`P_F`$), the unique optimal placements at the different values of the other rate can be compared with each other.*

* **Evidence.** `python3 fixed_line_scan.py 9 13 720` uses a grid with step 1/720 in both rates. It found no failure at any fixed $`P_D`$ or $`P_F`$ for $`M=9`$ to $`12`$. As a control, the same scan sees 3, 3, 4 and 20 pairs that cannot be compared when both rates vary.
* **Why believe it.** The two regions that conflict are far apart: one near the diagonal, one near $`P_D=1`$. For small $`M`$ no horizontal or vertical line met both.
* **Reason for doubt.** At $`M=13`$ the failing range of $`P_D`$ is only about 0.52 to 0.53, with leads below 0.0002. A thinner one could hide between grid lines at $`M=11`$ or $`12`$.
* **Where it stands.** No proof was attempted. The certificates used for $`M\le8`$ do not compare optima along lines.

## Conjecture B. Failure on lines for every large M

*For every $`M\ge15`$ there is a $`P_D`$ at which two unique optimal placements cannot be compared, and also a $`P_F`$.*

* **What is proved.** The half with fixed $`P_D`$, for every $`M\ge50{,}000{,}000`$: Theorem 4 and its addendum in [discounts-and-large-numbers.md](discounts-and-large-numbers.md). At $`P_D=18/25`$ all best placements at one $`P_F`$ are incomparable with all best placements at another. For all but countably many $`P_D`$ near $`18/25`$ the two can be chosen unique. Still open: the half with fixed $`P_D`$ for $`15\le M<50{,}000{,}000`$, and the half with fixed $`P_F`$ for every $`M\ge15`$ except 16.
* **Evidence.** $`M=13`$ (fixed $`P_D`$) and $`M=16`$ (fixed $`P_F`$) are proved in Proposition 8.1. The scan found both kinds for each $`M`$ from 15 to 22 (`fixed_line_scan.py 15 15 720` and `fixed_line_scan.py 16 22 120`). For $`M=14`$ it found neither with step 1/720.
* **Why believe it.** The number of different optima, and of pairs that cannot be compared, grows quickly: 25 pairs at $`M=14`$ and 365 at $`M=20`$ with step 1/120.
* **Where it broke.** The two limits used for all $`M\ge13`$ in the main proof have different $`P_D`$ and different $`P_F`$. They say nothing about one line.

Three patterns for larger $`M`$ come from local search in floating point. The best placements found there are not certified.

* **B1. Theorem 4 seems to hold from a few thousand on.** At $`P_D=18/25`$ the placements found at $`P_F=1/(4\sqrt M)`$ and $`1/\sqrt M`$ are incomparable for $`M`$ = 3000, 5000, $`10^4`$, $`10^5`$ and $`10^6`$, and comparable for $`M`$ = 300, 1000 and 2000. Part of this is `python3 large_M_evidence.py`, run in the folder `checks-discounts/` (no NumPy needed). The rest is the second referee's own search, `audit-opus-discounts/big.py`.
* **B2. Many other detection rates seem to work.** The limit functions for $`P_F=\mu/M`$ and $`P_F=\nu/\sqrt M`$ show incomparable best shares at $`P_D`$ = 0.40, 0.50, 0.70, 0.72, 0.73 and 0.74. They show none at 0.55, 0.60, or from 0.75 to 0.95. Only sizes up to 14 and coarse grids were tried. Regimes such as $`P_F=\nu M^{-1/3}`$ may fill the gaps.
* **B3. A fixed false alarm rate looks different.** On the lines $`P_F=\mu/M`$ ($`\mu`$ from 1 to 15), $`\nu M^{-1/2}`$ ($`\nu`$ from 0.3 to 4) and $`\nu M^{-1/3}`$ ($`\nu`$ from 0.4 to 2.5), with $`P_D`$ from 0.3 to 1, no incomparability of order $`M`$ was seen. If this half of B is true for large $`M`$, it probably comes from smaller terms, or from $`P_F`$ of order 1, as in the example for $`M=16`$. This is absence of evidence on a grid.

The programs for B2 and B3 are not published here, so treat these two as remarks. `checks-discounts/scan_line_heuristic.py` searches along one line at a chosen $`M`$.

## Conjecture C. Share of single detectors near the diagonal

*Fix $`\mu>\log2`$, let $`P_F=\mu/M`$ and let $`P_D`$ decrease to $`P_F`$. As $`M\to\infty`$, the share of detectors that stand alone in an optimal placement tends to $`(\log2)/\mu`$.*

* **Evidence.** `python3 near_diagonal_scan.py`, all partitions for $`M=13`$ to $`26`$. For $`\mu=2`$ the last four shares are 0.348, 0.333, 0.360, 0.346, against 0.347. For $`\mu=1`$ they are 0.739, 0.750, 0.680, 0.731, against 0.693. The agreement is loose. One detector changes the share by 0.04.
* **Why believe it.** Splitting a site of $`s`$ detectors into $`s`$ single ones gains when the other sites show no positive signal with probability above 1/2. With $`m`$ single detectors that probability is about $`e^{-\mu m/M}`$, so the balance is at $`m=M(\log2)/\mu`$.
* **What is proved.** For $`\mu=1`$, at least about $`0.64M`$ single detectors (Lemma A). The same limit $`(\log2)/\mu`$ holds when $`P_D`$ is held fixed and only $`P_F=\mu/M`$ goes to 0 ([Proposition 7](discounts-and-large-numbers.md)). That supports C but does not prove it, because in C $`P_D`$ goes to 0 as well.
* **Where it broke.** Lemma A ignores the event that a large site shows exactly one alarm and is still below the threshold. A matching upper bound needs control of the sizes of the large sites.

## Conjecture D. Perfect detection with a discount (now proved)

*Fix $`\beta>0`$ and replace the recursion (7.1) of [proof.md](proof.md) by*

```math
B_0=1,\qquad B_n=1+\beta\max_{0\le r<n}(1-f^{\,n-r})B_r .
```

*Then for $`0<f_1<f_2<1`$ every optimal sequence of $`n`$ detectors at $`f_2`$ majorizes every optimal sequence at $`f_1`$.*

For $`\beta=1`$ this is Theorem 7.1.

* **Where it stands.** Proved for every $`\beta>0`$, and for discounts that change from step to step: Theorem 1 and Corollary 2 in [discounts-and-large-numbers.md](discounts-and-large-numbers.md). For $`\beta\le1`$ the problem itself is due to Krieger and Samuel-Cahn (2013). They keep $`f`$ fixed. We found no earlier statement of the order in $`f`$, but do not claim that it is new.
* **Tests made before the proof.** Exact fractions, not floating point. The AI referee, who proposed it, tested $`\beta=1/10,\,1/2,\,9/10,\,1,\,3/2,\,5`$ for $`n\le16`$ at 123 values of $`f`$ (`python3 audit-opus/ref_ext.py`). A separate program tested the five values other than 1 for $`n\le12`$ at 93 values of $`f`$ (part D of `python3 checks/check_equal_sites.py`). Both commands are run from the main folder.

## Patterns that failed or were settled

* *At $`P_D=1`$ an optimal placement has nearly equal parts and a tail of ones.* Suggested by samples for $`M\le26`$, **false**: (9,8,6,5,2) for $`M=30`$, $`P_F=0.75`$.
* *At $`P_D=1`$ the optimal placements are totally ordered.* Proved, Theorem 7.1.
* *Every step of the ladder for $`M=6,7,8`$ is needed.* Proved, Proposition 3.2.
* *The order at $`P_D=1`$ survives a discount.* Proved, see Conjecture D.
* *At a fixed $`P_D`$ the optimal placements can always be compared.* True on the grid for $`M\le12`$, **false** at $`M=13`$.
