# What the Lean theorem says

Lean checks Theorem 1 of the [README](../README.md): the lower bound $`n(n-2)/4`$ and the negative answer to Problem 3. It does not check Theorems 2 and 3, Hoshino's upper bound, or anything in [extension.md](../extension.md). This page explains, in words, why the Lean statement is the statement of the paper. That match is itself not checked by Lean. The AI referee read it and found it correct, and built a `Season` from Hoshino's 8-team schedule with total 32 ([Inst_tail.lean](../audit-opus/Inst_tail.lean)), so the hypotheses can be met.

The sole source for the model is [Hoshino, AAAI 2018, pp. 6196, 6201](https://cdn.aaai.org/ojs/12076/12076-13-15604-1-2-20201228.pdf). The file `Weekend.lean` uses Lean 4.33.1 and prebuilt Mathlib. The check script takes the toolchain and package libraries from the formal-conjectures installation named by FC. It does not download packages or build in that installation.

* With a half of length $`m`$, Team is Fin $`(m+1)`$. Indices of teams and absolute slots are zero-based. Subtracting one from both dates preserves their difference.
* `Season.a` and `Season.z` are the two absolute meeting dates. The first, second and last fields place them in $`[0,m)`$ and $`[m,2m)`$ for every distinct pair. `symA` and `symZ` give shared dates. Each-Half is built into this encoding.
* The sign field requires s to be $`1`$ or $`-1`$ off the diagonal. Positive means home in the first game. opp makes endpoints opposite. The second sign is by definition the negative, giving Each-Venue. The self field sets diagonal signs to zero. Diagonal dates are unused and can be set to zero.
* compact requires exactly one distinct opponent at each slot for each team. `noRepeat` excludes consecutive dates of a pair, precisely No-Repeat. Those conditions and the matrix representation determine the entire game list.
* day sums the indicated signs at a date. `day_sign` uses compactness and disjoint halves. Balanced requires zero sum on every weekend. No-Two-Road implies this because there are exactly $`n`$ road appearances per weekend among $`n`$ teams, and conversely it implies No-Two-Road.
* cost is zero on the diagonal and otherwise $`|a+m-z|`$. As $`z>a`$, this equals the paper's absolute deviation regardless of which date was home. norm halves the ordered sum of the symmetric cost. This equals the sum over $`i<j`$ exactly.
* Thus every valid schedule instantiates the hypotheses, and deleting the unused diagonal recovers such a schedule. The argument does not require the Hamiltonian property discussed elsewhere in the paper.

## Proof correspondence

The function p selects zero-based even dates, the first slot of a weekend. weight is the date plus p. reindex converts a weighted slot sum into a pair sum, paired cancels complete weekends, moment and surplus prove the two identities in Section 1 of the paper proof. B is the sign at the last first-half slot. Z includes the first sign and the adjusted weight difference. row obtains $`m`$ per team after multiplication by B.

For each ordered pair, pair bounds the combined endpoint contribution by $`2\,\mathrm{cost}+1-B_i B_j`$. Summing over ordered pairs counts that combined contribution twice. The correction sums to $`n^2-(\sum B_i)^2\le n^2`$, avoiding a separate equal-partition lemma. `Season.lower` yields $`4D\ge(m+1)(m-1)`$. No-Repeat is stored but unused.

`obstruction` gives arbitrarily large violating sizes for any real $`c,r`$ with $`r<2`$, using real powers. `problem3` negates the exact existential assertion on feasible sizes, taking $`n=2k+2`$ and $`k\ge3`$. No existence theorem is required to disprove the proposed uniform upper bound.

The secondary theorem `reserveSlack` checks two numerical inequalities in Section 4 by kernel reduction. Sections 2 to 4 of proof.md, including the construction, are paper arguments. So is the passage from schedule data to the representation above. The schedule certificates are checked independently in Python. The Lean file imports no experimental output.
