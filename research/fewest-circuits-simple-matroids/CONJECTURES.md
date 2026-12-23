# Open questions and guesses

Nothing on this page is proved. [Back to the overview](README.md)

1. **Fewer than $`2n`$ points.** The least number of circuits is known for every size, but we do not have the full list of optimal configurations for $`n<m<2n`$. They are often not unique. For $`m\le3n/2`$ the least number is $`m-n`$, and Dósa, Szalkai and Laflamme showed that it is reached exactly when the circuits are pairwise disjoint.
2. **Bases.** Problem 2 of the 2013 survey asks for the least number of circuits and of bases. We say nothing about bases.
3. **Fields of characteristic 2.** *Guess:* over a field of characteristic 2 with at least 8 elements, the minimum for odd $`n`$ in the range $`2n\le m\le(7n-7)/2`$ is the one for all simple matroids. The upper bound is clear: the examples need the Fano plane and lines of at most 7 points, and these exist there. For a fixed finite field the statement cannot hold for all $`m`$, because the optimal configuration needs long lines when $`m`$ is large, and a line over a field with $`s`$ elements has only $`s+1`$ points.
4. **Finite fields, many points.** What is the least number of circuits over a fixed finite field when $`m`$ is large? We have no data.
5. **Stability.** Is every matroid with a small value of $`S_q(M)=c(M)-\binom q2m+\binom{q+1}3r(M)`$ a direct sum of lines and planes, up to a part of bounded size? The evidence is only the equality cases in [proof.md](proof.md) and the slightly larger values in [all-minimisers.md](all-minimisers.md).
