# Open points

Nothing on this page is proved.

**1. Conjecture: $`n`$ Gompertz groups with different paces have at most $`4(n-1)`$ turns.**

* Proved for $`n=2`$ ([Theorem C](proof.md#5-different-paces)). For every $`n`$ there are mixtures with at least $`4(n-1)`$ turns (Section 5.5 of the proofs). Open for $`n\ge3`$.
* Evidence for $`n=3`$: `check_slopes.py` tried 128,000 mixtures (seed 1: 8,000; seeds 2 and 3: 60,000 each; run by `bash verify.sh full`). None had more than 8 turns, and 44,256 had exactly 8 (3,320, 25,006 and 15,930). For $`n=2`$, where the bound is proved, 44,000 mixtures gave at most 4. This is one method of search. It works in floating point and stays mostly near its best points, so the evidence is moderate. A fall after the end of the time window of the search would be missed.
* The referee looked for an exception in a different way, with 42 million evaluations for $`n=3`$, also in floating point, and found none. That program is not published here.
* Nothing was tried for $`n\ge4`$.

**2. A guess, with no evidence gathered:** with a common baseline as in [Theorem B](proof.md#3-theorem-b-common-baseline), the slope of the rate has at most $`2(n-1)`$ zeros even when they are counted with multiplicity. The theorem counts only changes of sign.

**3. A question:** is condition 4.3 on the shares sharp for three or more groups? For two groups it is not.
