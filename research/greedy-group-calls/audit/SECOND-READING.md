# The second reading, in short

On 23 December 2026 a second AI session of the same model family, on our other machine, read the texts as a hostile referee. It checked every line by hand first and wrote its own programs before it opened ours. This is a summary made when the page was built. The full report is not published here; the programs are in this folder and are named `ref_*`.

**Verdict.** Sound. No fatal and no major point. The corrections concerned wording, two small steps left implicit, and two tests that were weaker than they looked.

## What it checked

* By hand: every line of the proof.
* `ref_bfs.cpp`: the largest total over *all* schedules, for every $`m`$ from 1 to $`2g-1`$, with every greedy tie followed. Cases: $`k=2`$, $`n=2..7`$; $`k=3`$, $`n=3..8`$; $`k=4`$, $`n=4..10`$; $`k=5`$, $`n=6..10`$; $`k=6`$, $`n=7..9`$; $`k=7`$, $`n=8,9`$; $`k=8`$, $`n=9`$. Greedy had one total only, equal to the formula, and equal to the largest total whenever $`m`$ calls cannot inform everybody. The output is in `bfs1.txt` and `bfs2.txt`.
* `ref_lemmas.py`: 1.3 million removals as in Lemma 5 and 226,000 runs of the process of section 3.2.
* `ref_search.cpp`: a random local search over 158,646 cases with $`n\le32`$, $`k\le7`$, in all 635 million schedules, against Theorems 1, 2, 3 and the steps of sections 4 and 5. A search of this kind can only find errors; it proves nothing.
* `ref_descent.py`: 40,000 runs of the descent in Case I of Theorem 2.
* `ref_complete.py`: 3168 plans built as in Proposition 11.
* 15 planted errors in our programs. 13 were caught, 2 were not: $`b-q-1`$ in place of $`b-q-2`$ in formula (2), and a completion that is not repaired.

## What was corrected on this page

* Lemma 5 says why everything that passed through the removed person still passes, also when a call keeps only one person.
* The identity before (5) shows its last term and why it vanishes.
* In section 3.3 the uncalled person is excluded by a computation, and $`F\ge1`$ is justified after the reduction.
* Theorem 3 needs no condition that everybody is called. The reason is in Lemma 10.
* Two letters that were used twice have been renamed or explained.
* Both missed errors are now caught, by `checks/check_main.py` on the $`k\times k`$ grid (the example is from `ref_butterfly.py`) and by `checks/check_completion.py`. `verify.sh` plants them again in each run.

## What it added

The corollary for calls of at most $`k`$ people, section 7 of [proof.md](../proof.md). It also recalled that the least number of calls is a known theorem of Lebensold.

## What it did not check

The wording of the source paper; prior work and citations; our longest exhaustive runs; the texts of this page as they now stand, in particular [equality.md](../equality.md).
