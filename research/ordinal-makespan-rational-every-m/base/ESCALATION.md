# DONE

[TARGET.md](TARGET.md) requires a uniform effective error and a constructed rank-only schedule for every positive machine count, valid for unbounded finite input lengths. [Section 4](proof.md) gives a sufficient ordinary horizon at most 16m/ε² for 0 < ε ≤ 1. Section 6 gives a separate optimization with prefix and period both of length ceil(2m/ε). [schedule.py](schedule.py) implements both. The main inequalities and schedule existence are [kernel checked](lean/README.md). All checks passed.

There is no blocker or remaining subgoal for this target. The exact generic problem in Liu–Sidney–van Vliet is a separate research question.
