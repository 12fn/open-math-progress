# How the constructions were found

The proof uses the data in cert/ and the checkers in the project root. These exploratory programs can suggest other certificates. They are unnecessary for checking the result. Run from the project root using the scope wrapper. The Python searches used pycosat 0.6.6 and swiglpk 5.0.13 in a local virtual environment. Some of them append trial data under discovery/. Time limits, random choices and solver versions can change the search path.

## From ordinary rows to colors

1. [cyc.py](cyc.py) uses the supplied search for repairs of the three middle intervals. Reserve the equally spaced distance and reduce the threshold by one. The count of high entries and their sum relative to the low entries constrain the rows using two high distances. Fitting the remaining omissions and additions separately in each parity gives the full-shift table.
2. [patch.py](patch.py), [lp.py](lp.py) and [reduce.py](reduce.py) release rows near selected indices. Keep candidate distances when a small nonnegative integer combination of row types covers the required multiplicities. At length $p$ each distance demands $p$ copies except $q$, where we try $p-(p\bmod 3)$. Give preference to rows usable in every color. Reusing just the spare distances of the shift-three construction left too few choices.
3. For each surviving set, [tile.py](tile.py) selects the rows and orientations by exact cover on the keys. Every key has one clause requiring coverage and binary clauses for disjointness. Early trials required two periodic covers to have the same rows straddling a fixed cut. Allowing an independent cut for each distance in [flex.py](flex.py) made this much easier. The cut positions become $m_i$ in the proof. Equal crossing rows are stronger than necessary. The final certificate checks just the difference of the key multisets at the two ends.
4. [run9.py](run9.py) and [searchflex.py](searchflex.py) explore the residue 9 lists. The trial pools in g9 and solutions in z9 are retained as examples. [maker9.py](maker9.py) transfers from even to odd using a factor of three on the constant terms of the distance formulas. [ordinary.py](ordinary.py) completes the ordinary rows separately.
5. For residue 15, [pool.py](pool.py) chooses the distances themselves as variables. Freeing $1,t$ and four large distances lets an integer selection meet the count and sum constraints and leaves two intervals of positions. See [star.py](star.py) and [starglue.py](starglue.py) for the set giving lengths 3 and 10, [extra15.py](extra15.py) for other lengths and [com15.py](com15.py) for the middle complement. The endpoint search [ends.cpp](ends.cpp) puts two nested runs in each interval and backtracks over the remaining single pairs. All searches at large example parameters required symbolic rechecking, including the lower limits for each progression.

## Finite repairs

[small.py](small.py) and [s15.py](s15.py) try direct small solutions after fixing some ordinary rows. [tiny.py](tiny.py) and [numerical.py](numerical.py) looked for small integer representatives of the offsets. At 141 the multiplier 9 allowed lengths 3 and 16, with $47=5\cdot3+2\cdot16$. The certificate stores the expanded result.

At 123 the two intervals of endpoint positions in mode 0 are $[1,4]$ and $[8,11]$. Pairing them with differences $2,3,4,5$ fails even allowing folds. One can check by choosing for each difference $d$ a disjoint pair $`x<y`$ with $y-x=d$ or $25-x-y=d$. A direct search for a coloring of all distances also stalled. The repair keeps the middle rows and all the length 3 and 10 data away from selected distances. It then rebuilds just the missing keys. [repair.py](repair.py) found a solution with distances $1,2,6$ released and the ordinary endpoint rows $(5,52),(4,51),(3,50)$. The same idea works at $(105,35)$ with $1,4,5$ released. The latter improves the short-orbit count over using the step 7 solution. [low5.py](low5.py) finds the two length 5 certificates for the exact subgroup corollary.

For example, with pycosat installed locally these searches reproduce the two repairs and test the lower-threshold color lists.

~~~bash
bash scope.sh .venv/bin/python -B discovery/repair.py 6
bash scope.sh .venv/bin/python -B discovery/repair.py 5
bash scope.sh .venv/bin/python -B discovery/low5.py
~~~

No failed search is an exclusion in the proof.
