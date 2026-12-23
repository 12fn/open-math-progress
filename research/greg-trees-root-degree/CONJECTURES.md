# Open questions

None of this is used in the [proof](proof.md). $`R_2(m)`$ is the share of trees with two branches at the root.

## The share grows with every manuscript

**Conjecture.** $`R_2(m)<R_2(m+1)`$ for every $`m\ge2`$.

`checks/shares.py` confirms this exactly for $`m<400`$, and the referee did so for $`m\le600`$. It is true for all sufficiently large $`m`$, see the remark at the end of [proof.md](proof.md). That remark gives no explicit starting point. A proof would only need an explicit error bound there, so this is probably not hard.

## Other root degrees

For $`k\ge3`$ we did not study whether $`R_k(m)`$ also stays below its limit for every $`m`$.

## A tempting statement that is false

*"Two branches at the top are suspicious if they occur in more than half of all cases."* Among all possible trees they are the majority from $`m=3`$ on. This is a remark of the source paper. It says nothing about any real collection of stemmata.
