# DONE

The specified existence problem is fully settled. One graph, one
explicit positive interval, and both rules are covered by the same
kernel-checked theorem. The weakest inequality is the dB endpoint
comparison. Its exact margin is positive. I have high confidence in
this result and much less confidence that the graph or interval is
close to optimal.

**Natural harder follow-up.** Do the two-triangle graphs with a central
pendant amplify simultaneously near neutrality for every arm length
$\ell\ge47$? The interval could depend on $\ell$. The finite evidence
is strong. The uniform argument is missing.

**Single best lead.** Use the two signed combinations of remeeting
quantities at the end of [proof.md](proof.md). All ordinary path sites
cancel from the formula. On the interior of a pair of degree-two
paths the equation is the two-dimensional discrete Poisson equation
with constant forcing. Eliminate the finitely many end gadgets and
bound the resulting Green function at the hub, leaf and triangle.
A sign bound beyond an explicit cutoff would leave only a finite
range for the supplied checker. The key difficulty is bounding
the Bd combination after cancellation, where separate coarse
estimates of the three positive terms could lose the sign.

## EXTENSION

**General question.** Is there a constant $\eta>0$ and a sequence of
connected simple unweighted graphs of unbounded order such that every
graph in the sequence beats its same-order complete graph under both
pure rules, with uniform placement, for **every** $`1<r<1+\eta`$?

**Rating for a one-to-two-day attempt on this machine — LOW.**
This would give an unweighted analogue of the common fitness window
sought in the source. The current result supplies one interval at one
order. The supplementary survey supplies simultaneous positive slopes
at many orders up to 608. On this family both advantages shrink over
the largest sampled lengths, and the row-sum estimate for a quadratic
barrier becomes costly. Even proving the length conjecture would leave
the uniform-window question. Existing simultaneous weighted results
use a freedom in the edge weights that is unavailable here.

**First steps.**

1. Optimize the smaller of the two derivative advantages on families
   with many identical branches and a few exceptional hub types.
   Compare with controls obtained by removing the central leaves.
   Use orbits of ordered pairs under branch permutations to reduce
   the neutral linear systems, then certify promising instances on
   the original graph.
2. Seek a mechanism with a margin bounded away from zero. Track the
   squared-weight remeeting identity under both reciprocal-degree and
   degree weighting. Test a regular core with long clique-ended branches
   and a controlled number of leaf attachments. The recent
   [unweighted dB construction](https://zenodo.org/records/25261092)
   gives a reason to try these components under the joint objective.
3. On a promising family, work directly with the finite-fitness drift
   and compare to a nonlinear function of weighted mutant frequency.
   The present comparison uses the absolute worst change of the
   quadratic correction at each site. A common interval likely needs
   estimates retaining the cancellation between configurations, or a
   different proof based on invasion between modules.
