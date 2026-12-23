# Open points

We found no answer to the following in the works we could read. We offer no conjecture.

**Which plans tie with greedy, for calls of three or more people?** Let $`k\ge3`$, and let $`m`$ calls be too few to inform everybody. The theorem gives the largest total and one kind of plan that reaches it. It does not say which other plans reach it.

* For $`m=2g-2`$ the final state of every best plan is known up to names, see [equality.md](equality.md). Which sequences of calls lead to this state is not described there.
* For $`g\le m\le2g-3`$ the final state need not be unique up to names, not even among greedy plans. Example: six people, calls of three, three calls. The plans 012, 034, 015 and 012, 034, 135 are both greedy and end with 31 of 36 items. In the first plan only one of the three fully informed people owns an item that somebody misses; in the second plan two do. We do not know whether for $`k\ge3`$ every best plan ends in a state that some greedy plan also reaches, up to names.
* For $`m\lt g`$ a plan is best if and only if call $`t`$ brings $`q(1+tq)`$ new items for every $`t`$, by the count at the start of section 3 of [proof.md](proof.md). So every best plan is greedy there.

The case $`k=2`$ is not offered as open: Zixuan He ([doi:10.5281/zenodo.25216045](https://doi.org/10.5281/zenodo.25216045)) claims a description of all best schedules for calls between two people. We read only the abstract.
