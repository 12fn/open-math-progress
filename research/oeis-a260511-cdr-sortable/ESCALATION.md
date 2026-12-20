# DONE

The four specified lengths are fully settled at the level of a
computer-assisted proof. The two enumerations agreed state by state, and
a third program checked all local equations. I see no remaining numerical
case within scope. The residual trust in the execution of ordinary programs
is described in [RESULT.md](RESULT.md).

**Best lead for going further.** The contraction in §4 of
[proof.md](proof.md) makes a successful first move depend only on one
smaller word. The obstruction to counting directly from smaller totals
is overlap. The same input can have several successful first contexts.
For instance, for any \(n\ge 3\), the identity with the first and last
signs flipped can be sorted by correcting those endpoints in either
order. Context 1 acts on the first letter alone and context \(n-1\) on
the last letter alone, by the move table in the proof.
A recurrence tracking the intersections of those sets would be more
useful than counting sequences of choices.

**Harder follow-up.** Can one compute the entire sequence of identity
reachability counts through n by a recurrence with a number of integer
operations polynomial in n? The present algorithms still distinguish
individual signed words.
