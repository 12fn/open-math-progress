# Open points

Notation as in [proof.md](proof.md) and [extension.md](extension.md). None of these questions was studied in depth.

1. **Can $`D_{2n-7}`$ be dropped?** For odd $`n\ge9`$ the set $`\{n+2,n+4,\ldots,2n-1\}`$ decides stability, and none of its last three members can be dropped. We do not know about the fourth from the end. A short random search and hill climb at $`n=9`$ and $`n=11`$ found no unstable ring with $`D_{2n-1}`$, $`D_{2n-3}`$ and $`D_{2n-5}`$ all positive. The search was small and its program is not published here, so this is weak evidence. The same question is open for $`D_{2n-6}`$ in the even set $`\{n+3,n+5,\ldots,2n\}`$.

2. **Mixed sets.** The odd set and the even set both decide. We did not study which sets with both odd and even indices decide, for example $`\{9,12,13\}`$ for $`n=7`$. By Proposition A each of them must contain $`2n-1`$ or $`2n`$. In any set these two can be exchanged, because $`D_{2n}=P(0)D_{2n-1}`$; the question is about the other members.

3. **How few determinants are enough?** For $`n=5`$ the smallest size of a deciding set is 2, by the set $`\{7,9\}`$ and Proposition A. For larger odd $`n`$ we know only that it is at least 2 and at most $`(n-1)/2`$.

For practical use none of this matters: the condition $`K<R_1`$ of Page and Perez-Carrasco is simpler than any set of determinants.
