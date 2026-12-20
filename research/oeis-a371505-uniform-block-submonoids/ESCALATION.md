# DONE

Both requested cases are settled. Confidence is high because independent recurrences agree, the Lean kernel verifies the antichain counts from a partition specification, and the paper proof connects them to submonoids.

The single most useful lead for extending the range is the fixed-order mask recurrence in [lean/produce.py](lean/produce.py). Process vertices in an order chosen to keep the number of distinct remaining masks small. Starting with many singletons first and then swapping adjacent vertices worked well here. Merging equal masks at each level also permits discarding the preceding level. This observation is an algorithmic suggestion, with no claim of optimality.

The natural harder follow-up is to certify $n_{17}$ with the same resource cap. I would replace the fixed 256-bit masks in the C++ generator with variable-width masks, try a fresh variable order and measure the sizes of the intermediate layers. The present data establish no value at 17.
