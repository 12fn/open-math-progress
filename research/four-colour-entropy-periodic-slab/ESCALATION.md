# Assessment

**DONE.** The requested lower-bound improvement and rigorous two-sided enclosure hold. The old formula is strictly below the new lower endpoint even before rounding. I am confident in the enclosure given the independent integer contractions, mutation tests and paper proof. Full mechanization and a priority determination are separate issues.

**Best lead for further precision.** Improve the diagonal upper bound first. The proof works with any even number $`2k`$ of diagonal rows and gives $`W^{3k}\le b_k`$ from $`D_k z\le b_k z`$ and rotation invariance. At $`k=8`$ the normalized space would have $`24^7`$ outputs. A direct copy of the current arrays would exceed the search limit. One could process batches of fixed output ends and use a more compact indexing of rotation and layer orbits. This would still require testing the resulting upper inequality. I have no proof of how much tighter it would be.

**Natural harder question.** Can the growth factor be certified in an interval of width below $`10^{-3}`$ for this same odd slab? The present width is $`0.0021475`$.
