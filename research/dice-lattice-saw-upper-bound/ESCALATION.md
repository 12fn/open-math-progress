# Assessment

**DONE.** The requested inequality follows even from the smaller certificate. The larger one gives μ < 2.794375. The main remaining uncertainty about this result is bibliographic priority. The exact constant is a separate, much harder question.

The single best lead for a further improvement is to enlarge the pool of stored subsets in `refine.cpp` and prune in smaller batches. Its six-ring search already beats the four-ring witness. The verifier allows any choice of compatible subsets, so every gain can be checked without a convergence theory for the heuristic. There is no guarantee that more rounds or a larger pool will improve the inequality.

A natural harder follow-up from Alm §6.3 is to decide whether μ(D(3.6.3.6)) < μ(D(3.4.6.4)). Alm's estimates for the two duals differ by only about 0.002. The present dice bound cannot separate them using the published dual-ruby lower bound. A comparison would need substantially tighter bounds on both sides or a new comparison argument.
