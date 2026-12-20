# DONE for the better-schedule alternative

The certified 9837 schedule beats 12494 by 2657. The comparison is conclusive. Global optimality is a substantially harder follow-up. I do not think this run came close to proving it. Even the higher reported lower bound of 9040 leaves a gap of 797.

**Single best lead for the follow-up.** Use the exact-cover rows and odd-set inequalities of [proof.md](proof.md) in a certifying branch-and-cut search. Split on whether a particular fractional game-round choice is used. Reoptimize in each child and separate more odd sets there. Record a binary tree with the split choice at each internal node and integer row and cut multipliers plus branch multipliers at each leaf. This would require a warm-started solver and a checker that propagates fixed and excluded choices. The present LP code refactors from scratch and provides only a root bound. First test whether branching can even reproduce 9040 with a compact certificate. The extra root inequalities helped, but further gains there dwindled and a deeper tree could be very large.

**Natural harder question.** What is the exact minimum for the priced 23 rounds? In particular, is there a legal schedule of cost at most 9836?
