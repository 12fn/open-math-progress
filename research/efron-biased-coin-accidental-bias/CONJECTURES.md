# Unproved patterns

None. The independent computation checked $`n=2,\ldots,40`$ and $`p=k/20`$, $`10\le k\le20`$, with integer arithmetic. Run `python3 check.py` and `python3 -B mutate.py`. The extra patterns I pursued were complete-pair contrasts, which follow from Proposition 3.1 of the source, and the gap attained by the second pair. Both are proved in §5 of the paper proof.

Even the parity of the zero off-diagonal weights is explained by (3). For $`1/2<p<1`$, $`m_i>0`$ exactly for odd $`i`$, since at any odd time an alternating path to distance one has positive probability. For $`i<j<n`$, the survival decrement is the probability of first hitting zero from one at time $`j-i`$. This is positive exactly at odd times by parity and the path that goes up for half the time rounded down and then descends to zero. In the last column survival is always positive at a finite time by taking only upward steps. The endpoint laws are given in §4.

A natural next question is what happens when the probability depends on the size of the imbalance. We state no conjecture about it.
