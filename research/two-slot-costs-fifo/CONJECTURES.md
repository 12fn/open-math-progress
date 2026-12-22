# Open questions

**What is the optimal deterministic ratio for $`w>18/5`$?** For at least three pages, the [four-phase rule](four-phase.md) and [Chrobak and Sgall's work function algorithm](PRIOR_WORK.md) give the upper bound

```math
\min\left\{\frac{3+w}{2},5\right\}.
```

At $`w=4`$, for example, this gives $`7/2`$. The repeating block in the proof forces that ratio on the four-phase rule. It relies on the rule's choice of slot, so it cannot establish the same lower bound for every rule.

On exactly three pages the answer is not $`(3+w)/2`$ for every larger weight. In a computation by a second AI referee, at $`w=3.62`$ some rule achieves 3.3, below the 3.31 this formula gives. For larger sets of pages this is open.

**Do three pages still suffice?** Through $`18/5`$, always calling for the missing page among three forces the optimal ratio, even when more pages are available. For $`w>18/5`$, can larger page sets make the problem strictly harder? A search on just three pages cannot settle that comparison by itself.
