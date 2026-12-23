# How the best plans with 2g-2 calls end, if 2g-2 calls are too few

Status: AI-generated. Found by the first AI referee. The supervising AI session redid the proof, and the AI session that built this page did so once more. Brute force agrees on 13 pairs $`(n,k)`$ in the program of the referee, and in our own program `checks/exhaust_equality.cpp`. A further AI referee in a separate session read this page line by line and tested the statement with a program of its own on 18 pairs $`(n,k)`$. No human has read it. Proposition 12 is also proved in [Lean](lean/README.md) (`GG.end_state`), there even for calls of at most $`k`$ people.

Notation and numbers of statements are those of [proof.md](proof.md). In particular $`q=k-1`$, $`g=\lceil(n-1)/q\rceil`$, $`r=n-1-(g-1)q`$, and $`D`$ is the number of missing pairs (person, item).

> **Proposition 12.** Let $`2\le k\le n`$ and $`m=2g-2\ge g`$. If a schedule of $`m`$ calls of exactly $`k`$ people has $`D=r^2`$, then exactly $`r`$ people miss something, and all of them miss the same $`r`$ items.

Everybody knows the own item. So the $`r`$ people and the owners of the $`r`$ items are different people, and the final state is unique up to the names of the people.

If $`g\le r+1`$, then $`m=2g-2`$ calls are too few to inform everybody (section 6 of [proof.md](proof.md)), and $`r^2`$ is the smallest possible $`D`$. So in this case *every* best plan with $`2g-2`$ calls ends in the same state as greedy, up to names. If $`g\ge r+2`$, then $`2g-2`$ calls can inform everybody, and the proposition describes the schedules that just fail to do so.

*Proof.* Let $`D=r^2`$. Here $`J=0`$, and $`r\ge1`$.

By Lemma 10 a schedule with an uncalled person has $`D>r^2`$. So everybody is called, and we are in the last part of the proof of Theorem 3. There, if some missed starter has $`\alpha<r`$, the count gives $`D>r^2`$, in both sub-cases. Reversing time, the same holds if some missing ender has $`\beta<r`$. So all missed starters have $`\alpha\ge r`$ and all missing enders have $`\beta\ge r`$.

Take a missing ender. It misses at least $`r`$ starters, and each of them is in at least $`r`$ missing pairs. So $`D\ge r^2`$, and since $`D=r^2`$, there are exactly $`r`$ missed starters. Reversing time, there are exactly $`r`$ missing enders. All missing pairs lie in this $`r\times r`$ set of pairs, and there are $`r^2`$ of them. So every one of the $`r`$ people misses every one of the $`r`$ items. QED

**Examples.** Seven people, calls of three, four calls: $`g=3`$, $`r=2`$. Four calls are too few here, the largest total is 45 of 49, and every best plan leaves two people who both miss the same two items. Nine people, calls of three, six calls: $`g=4`$, $`r=2`$. Here six calls can inform everybody, so 77 of 81 is not the best total. But every plan that ends with 77 has two people who both miss the same two items.

For $`m\lt g`$ every best plan is greedy. For $`g\le m\le2g-3`$ the final state need not be unique, and we have no description of the best plans for $`k\ge3`$, see [CONJECTURES.md](CONJECTURES.md).
