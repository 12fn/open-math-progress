# DONE for shortlist item 7

All eight requested cells are excluded, with both a Lean proof and independent exhaustive replay. The odd-half-length case is also closed, and the two native programs extend the spectrum through 166 using that theorem. I am confident in the finite verdict. I do not think the general existence question at larger multiples of four is close to settled by these computations.

**Best lead.** Use the half-row parity equations of [proof.md §4](proof.md) inside the descending-lag enumeration. Order sign variables by when their values become necessary. Eliminate the last variables first over the two-element field. At a pivot one could then compute the required sign from earlier variables and test the exact new lag immediately. This would combine the pruning in the two methods without storing truth tables for all assignments.

**Harder question.** Can any new seed occur at $M=4m$ with $m\ge42$? A single survivor would give a counterexample to [the conjecture](CONJECTURES.md). A proof of absence needs an argument uniform in $m$. The first untested multiple of four is 168.
