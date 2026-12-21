# Unproved patterns

The following are **conjectures only**. The counterexample, the upper bound at $h=1$, the strip of violations and the transition theorem in `family.md` do not assume them.

Use the normalization in the last section of [family.md](family.md). For $A=a^2+1\ge8$, $3.9\le W=w/A<4$, write
\[
 S_{A,W}=\{(B,C)\in(0,\infty)^2:\sqrt A(B,C)\text{ has seven distinct images}\}.
\]

1. **Vertical sections (unproved).** For every $B>0$, the section $\{C:(B,C)\in S_{A,W}\}$ is an interval or empty.
2. **Shape of the lower edge (unproved).** For every $H>0$, the projection onto the $B$ axis of $S_{A,W}\cap\{C\le H\}$ is an interval or empty. In particular I conjecture that the full projection is an interval or empty. This says the lower edge cannot rise and then dip again across a gap at the same height.
3. **Onset in strength (unproved).** For each fixed $A\ge8$, if $S_{A,W}$ is nonempty then $S_{A,W'}$ is nonempty for all $W<W'<4$ in this range. The explicit strip proves nonemptiness throughout for $A\ge10$. The remaining range here is $8\le A<10$. The evidence for this last conjecture is weaker than for the first two.

## Evidence and exact scope

Run `python3 check_slices.py` and `python3 mutate.py` in this directory. The first checks every entry of `slices.json` on the following rational grid.

* $A=8,10,17,101$, $100W=390,395$.
* $1000B=320,370,400,425,440,450,460,470,480,490,520,560,600,660$.
* $4000C$ is every integer from 20380 through 20680 inclusive.

Each certificate row is $[A,100W,1000B]$ if the grid slice is empty, or appends the first and last successful $4000C$ (inclusive). Of 112 slices, 68 have a single nonempty run and the rest have none, across 33,712 grid points. The checker also tests every distinct finite lower endpoint as a height threshold on each sampled $(A,W)$ grid. Each sublevel projection is consecutive in the sampled $B$ list. This includes slices where the lower edge reverses direction. For example at $(A,100W)=(101,390)$ the first successful $4000C$ at $1000B=400,470,490$ is respectively $20436,20432,20448$.

At $A=8$ the grid gives no hits at $3.9$ and hits from $B=0.37$ to $0.45$ on the sampled list at $3.95$. In addition, the continuous threshold proof gives hits just below 4 for each $A\ge7$. This and the full adjacent strip for $A\ge10$ motivate conjecture 3. A missed window could be smaller than the mesh or outside the tested box. In particular no absence is inferred from a grid miss.

The checker uses the elimination proved in `family.md`, valid for arbitrary positive $B,C$ on this grid. It evaluates a positive multiple of the septic at integers 0 through 7 and reconstructs it exactly by forward differences. Seven distinct positive roots require degree seven and alternating nonzero coefficients by Viète's formulas. After this filter, a repeated root precludes seven, and otherwise Sturm's theorem counts positive roots by sign variations at zero and positive infinity. Each negative remainder is scaled only by a positive factor. This verifies grid memberships independently of floating-point searches. The optional discovery script `scratch/slicegen.py` uses NumPy and can be rerun on a copy if desired. Its output is not the evidence check.

## Why these patterns seem plausible and what failed

* For conjecture 1, vertical source scans found a single narrow window bounded on each side by loss of a pair of real roots. The exact grid confirms the consecutive runs. I tried using the septic sign brackets to track these endpoints. A set of cuts controls a subinterval of successful levels, but a root can leave its bracket while the seven roots stay distinct. Failure of that sign test cannot rule out another window.
* For conjecture 2, the onset and exit in $B$ were consistent with a single region, and the minimum successful level on the grid is first nonincreasing and then nondecreasing on its support. The two critical branches give a method to parametrize the boundaries, but their ordering in $D$ at fixed image radius gives no ordering of their **source** heights at fixed $B$. The proof of connected contours stops before that implication.
* For conjecture 3, the local cubic splitting argument is qualitative in the distance below 4. Holding the normalized horizontal source coordinate at $0.45$ in a first search and changing only the vertical level along an affine path lost a root pair for some large $A$ near 4. The variable horizontal choice in the uniform proof fixed this on $A\ge10$. It cannot certify the entire range down to $A=8$ by the same cuts. In particular the sign conditions for the cut between the first two small roots depend on $A$. Neither continuation nor the sampled values rule out a second disconnected strength window.

The unsuccessful floating-point path can be reproduced with `OPENBLAS_NUM_THREADS=1 python3 scratch/uni.py` (NumPy 2.5.5). It samples $A=10,11,12,15,17,20,30,100,10^8$, $W=3.9,3.95,4$ at $B=0.45$, $C=5.1054+0.046(0.1-1/A)+0.87(W-3.9)$. This is only a record of the search. Tiny imaginary parts at the smallest roots are unreliable in such scans. Their coalescence in the limit is explained in [family.md](family.md). The conjectures rely on the exact grid and proved results above.
