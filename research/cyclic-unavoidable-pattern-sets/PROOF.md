# Minimum unavoidable sets on a circle

**Results.** A criterion using monotone choices of letters decides unavoidability of any given set. At lengths four and five there are exactly **44** and **11,082** minimum sets respectively. We also observe that Conjecture 6.3 of Rupert Li, that the minimum size is $`(k-1)!`$, follows from two of Li's own results. The observation and the criterion have hand proofs. The classifications combine hand proofs with exact finite enumerations outside Lean. No human expert has reviewed this.

## 1. Source, and an observation on the minimum size

**Citation.** Rupert Li, [*Vincular pattern avoidance on cyclic permutations*](https://ecajournal.haifa.ac.il/Volume2022/ECA2022_S4PP3.pdf#page=18), Enumerative Combinatorics and Applications 2:4 (2022), S4PP3, **Conjecture 6.3, p. 18** states

> For all $`k\ge 1`$, the minimum cardinality of an unavoidable subset of $`\overline{S_k}`$ is $`(k-1)!`$.

Use Li's Sections 2 and 6 (pp. 2–3, 15). The host is a circular ordering of distinct values, up to rotation. A totally vincular pattern is a linear order type of a consecutive window. Test all starts, including those crossing the cut. Standardizing a window replaces each value by its rank starting at 1. A forbidden set is unavoidable if no sufficiently long host avoids it. Minimum refers to cardinality. Li also studies inclusion-minimal unavoidable sets, a different enumeration.

**Hand proof using Li.** Partition the $`k!`$ patterns into classes under rotation of positions. Distinct letters give $`k`$ members per class. By Li's Proposition 7.2 (pp. 18–19) the complement of any one class is avoidable. Every subset of that complement is avoidable too. Thus every unavoidable set meets all $`(k-1)!`$ classes. Conversely, Li's Theorem 6.1 (p. 15) supplies the sets prescribing the position of the minimum or maximum. Each has size $`(k-1)!`$, and the window putting the global extreme in the prescribed position meets the set whenever $`n\ge k`$. This gives the conjecture, including $`k=1`$. It is a short consequence of Li's own results. Every minimum set chooses exactly one member per class. Li's stronger minimality statement for the prescribed-position sets and the maximum avoidable size in Theorem 7.1 stand.

**Hand observation for later use.** A single avoiding circle of any length $`n\ge k`$ proves avoidability. Write a representative $`p`$ in $`m`$ consecutive copies, replacing $`p_i`$ in copy $`a`$ by $`m(p_i-1)+a`$ for $`1\le a\le m`$. This uses the labels $`1,\ldots,mn`$ once each. Every window projects onto distinct base positions, so comparisons are unchanged, even across the last seam. This is Li's construction from Proposition 7.2 with a possibly longer base. Zixuan He also uses this lift in [*Maximum cyclic avoidance beyond rotation classes*](https://worldresearchstate.com/research/papers/WRS-P000361/v/1/), addressing Li's Question 7.3.

## 2. A structural criterion (hand proof)

For $`k\ge2`$ put $`d=k-1`$. In the usual overlap graph take the $`d!`$ order types as vertices. For every **allowed** pattern $`w`$ put an edge from the type of its first $`d`$ letters to that of its last $`d`$ letters, retaining the label $`w`$. Parallel edges matter. An important precedent for tests based on this graph is Ehrenborg, Kitaev and Perry, [*A spectral approach to consecutive pattern-avoiding permutations*](https://arxiv.org/abs/1009.2119). Section 1 gives background. Example 3.9 and Lemma 3.10 distinguish the finite overlap graph from a graph of actual real-valued windows. For their example $`\{312,321\}`$ the finite graph has a cycle and the second graph has none. So a cycle in the finite overlap graph alone does not decide avoidability. For example the increasing loop would require a strict increase all the way round. They also give sufficient conditions for lifting a cycle.

**Criterion.** A forbidden set is unavoidable if and only if each strongly connected component admits the following choice. Select a rank $`r_x\in\{1,\ldots,d\}`$ at every vertex $`x`$ of the component. Along every internal edge $`x\to y`$ the selected suffix letter must be at least the selected prefix letter, or the reverse inequality must hold throughout that component. Components may choose different directions. A singleton with no loop needs no comparison.

Li remarks on p. 19 that a characterization of unavoidable sets may be quite difficult. The criterion decides unavoidability of any given set by a finite computation. It does not enumerate the inclusion-minimal sets.

**Sufficiency.** An avoiding circle would give a closed walk in one component. Its selected values would be monotone round the circle and hence constant. Each actual letter is absent from some $`d`$-window since $`n\ge d+1`$. Distinctness makes constancy impossible. Use the lift in Section 1 to relate this test to the original eventual definition.

**Necessity.** Here are the details of a propagation argument. In one component try the nondecreasing direction, measuring ranks from the bottom. Store $`s_x=r_x-1`$, initially zero. For an edge $`w:x\to y`$, let $`g_w(s)`$ be the number of suffix letters strictly smaller than the prefix letter of rank $`s+1`$. The condition is precisely

```math
s_y\ge g_w(s_x).
```

The right side is nondecreasing in $`s_x`$. Raise deficient entries to the required value until stable or until a value reaches $`d`$. Each strict raise is by at least one. Any feasible assignment dominates the initial values and continues to dominate every update. Thus stability gives a choice and overflow proves impossibility. For the nonincreasing direction repeat with all orders reversed.

What does overflow mean? Each current $`s_x`$ has a witnessing path ending at $`x`$ realized by a linear sequence of distinct reals whose final $`d`$-block has exactly $`s_x`$ entries below the minimum of the initial $`d`$-block. Initially take the path of length zero. To realize an update, extend the witness at $`x`$ by appending a fresh real in the gap prescribed by $`w`$ among its last $`d`$ values. If the gap is below the first letter in increasing order that is at least the initial minimum, place the new value strictly below that minimum. This is possible since the lower end of the gap is smaller than the minimum or unbounded below. In every other gap the new value is above the minimum. Avoid the finitely many old values. Among the suffix letters precisely those below the old rank-$`(s_x+1)`$ letter are now below the initial minimum. This realizes $`g_w(s_x)`$, including the overflow case.

Consequently failure in both directions supplies a path ending entirely below its initial block and a path ending entirely above its initial block. Each has length at least $`d`$, since the end blocks are disjoint. Within the component prolong the first path to the **start vertex** of the second, and the second to the start vertex of the first. Separation persists, because any prescribed new gap among letters all below a bound contains another value below the bound, and likewise above.

Take fixed ordered blocks $`A,B`$ of the respective starting types with all of $`A`$ above all of $`B`$. The first prolonged path can now run from $`A`$ to $`B`$, the second from $`B`$ to $`A`$. Indeed in each realization the combined order of the two endpoint blocks is exactly the prescribed one. Map the endpoints in order and insert all intermediate letters in their corresponding open gaps, avoiding collisions also between paths. Concatenate, identifying the common $`B`$ and identifying the terminal $`A`$ with the initial $`A`$ around the circle. The sum of the path lengths is at least $`2d\ge k`$. Each length-$`k`$ window is one of the given edges, because the joins share $`d`$ letters. Standardization gives an avoiding circle, proving necessity.

The criterion also gives a finite witness bound. In a failing component of size $`b`$, at most $`(d-1)b+1`$ strict raises are needed through overflow in either direction. A witness path has length at most this many, and each connecting path needs at most $`b-1`$ edges. Some avoiding circle therefore has length at most $`2db`$.

## 3. The 44 sets at length four

**Encoding (hand).** Use the rotation representatives in lexicographic order starting with 1. At length four these are

```math
1234,\quad1243,\quad1324,\quad1342,\quad1423,\quad1432.
```

A digit is the number of left rotations, starting at zero. For example `100000` replaces just $`1234`$ by $`2341`$. Act on whole sets by reversal of positions, complementation of values, both, or neither. Transforming the host in the same way preserves avoidance, giving four possible images. Rotation of individual patterns is **not** a symmetry used here.

**Complete table (exact computation).** Expand each line by the four operations, dropping duplicates. The certificate columns are in vertex order $`123,132,213,231,312,321`$. A plus requests a nondecreasing selected value, a minus a nonincreasing one. The digit is always rank from the bottom. Two dots denote a singleton component without a loop, possibly with edges to other components.

```text
code    size   ranks
000000    4    -1-1-1-1-1-1
002333    2    -2-3-1-2-2-2
003033    4    -1..-1-1-1-2
010000    4    -1..-1-1-1-2
100000    4    +1-1-1-2-1-1
100022    4    +1-3-3-3-3-3
101033    4    +1-3..-3-3-3
102033    4    +1-3-1-2-2-2
103033    4    +1..-1-2-1-2
110000    4    +1..-1-2-1-2
110010    2    +1+1-1-2+1-2
111000    2    +1+1+1-3-3-3
202133    2    +2-3+2+3-3-3
```

For example, `100000` allows the increasing loop but no exit from $`123`$. Within the other five vertices one can track the minimum except at $`231`$, where one tracks the middle value. This illustrates why fixing one global extreme in a single position misses families.

**How the 44 sets are certified.** The possible component sizes give a structural breakdown. They explain why each of the 44 sets works. That there are no others rests on the finite search. The counts here are exact finite computations by [classify.py](classify.py) on the table.

| Component sizes | Types of certificates | Labelled sets |
|---|---|---:|
| 6 | One monotone choice on all triples | 6 |
| 5, 1 | A five-vertex choice and a singleton | 20 |
| 4, 1, 1 | A four-vertex choice and two singletons | 12 |
| 3, 3 | Two triples of vertices with opposite directions | 6 |

Equivalently there are nine orbits of four and four of two, so $`9\cdot4+4\cdot2=44`$. The certificates cover all sizes of hosts. The exhaustion of the types uses computation. Li's named families in Theorem 6.1 already give eight of the 44 sets, the orbits of `000000` and `101033`.

**Exhaustion (exact computation).** To see the upper bound one needs only circles of length five in addition to the rotation classes. For each of the $`4^6`$ codes, and for each permutation $`t`$ of $`2345`$, let $`p=1t`$. Keep the code only if at least one of the five length-four windows of $`pp`$ starting in the first copy standardizes to a selected pattern. The counts with first and last code digits fixed, rows and columns indexed from zero, are

```math
\begin{pmatrix}
2&0&2&3\\
6&2&2&3\\
3&3&3&2\\
2&2&6&3
\end{pmatrix}.
```

This sums to 44. Every rejected code is avoidable by the lift. Conversely the 44 distinct sets in the table pass the component criterion. Thus in this minimum-size problem at width four, testing lengths four and five suffices.

## 4. The 11,082 sets at length five

**Exact computation.** The minimum size is 24. Use the same encoding with the 24 representatives $`1t`$ for permutations $`t`$ of $`2345`$ in lexicographic order. [classes5.txt](classes5.txt) contains the entire classification up to the same symmetries. Each line gives the code, orbit size and 24 signed ranks in lexicographic vertex order on $`S_4`$. The counts are

| Last host size tested | Surviving labelled transversals |
|---:|---:|
| 5 | $`5^{24}`$ |
| 6 | 78,950 |
| 7 | 12,334 |
| 8 | 11,082 |

All the final survivors have certificates. There are 2,741 orbits of size four and 59 of size two. Ten of the sets are Li's named families from Theorem 6.1. Thus lengths through eight suffice, and seven fails as a cutoff. These cutoffs concern sets of minimum candidate size. No extrapolation to length six is used.

**Algorithm and correctness (hand proof of the enumeration method).** The code in [classify.py](classify.py) uses the following search for both widths.

1. Make one row of patterns for each rotation class, and one for the distinct windows of each length-$`(k+1)`$ circle rooted at 1. Exactly one choice is required per class, at least one per host.
2. Maintain uncovered rows and still available patterns as bit sets. Choose an uncovered row with few available options. An empty row kills the branch. For each possible **first** chosen option in the row, select it, delete all rows hit by it, and remove its whole rotation class from availability. Exclude earlier options of the row in later branches. The implementation can stop scanning rows on finding a singleton, since any other empty row still kills that branch later.
3. This partitions completions uniquely by their first chosen option. When all rows are hit, every class has exactly one representative. No full sweep of $`5^{24}`$ codes is needed. For width five next require the union of the selected patterns' host masks to contain every rooted circle at lengths seven and eight in succession. Rooting at 1 gives each circle exactly once.
4. Check distinctness and closure under the four symmetries. For one representative per orbit compute reachability by successive intermediate vertices, group vertices by mutual reachability, and perform the raises of Section 2 on internal edges. Recheck the final inequalities directly by indexing the letters of each allowed edge. The program would stop with an assertion failure if any survivor lacked a certificate.

Thus the upper bounds use explicit avoiding circles and the lower bounds use only sufficiency of the criterion. The stronger necessity result is independent of the counts. [classify.out](classify.out) records the run.

## 5. Separate exhaustive check at length four

**Hand justification and exact computation.** [independent.py](independent.py) is a separate program by the same author. It starts with all $`\binom{24}{6}=134596`$ sets. It constructs window ranks by counting smaller letters and tests every circle of lengths four and five. It uses neither the branching search nor the monotone criterion.

For length at least six, root a linear representative at its minimum. Retain the joint order of the first three and last three letters, hence $`5!=120`$ states. Seed each order on six letters that passes the three internal windows. Generate transitions by enumerating all seven-letter orders with minimum first. The first six specify the source, the last four give the new test, and deleting the fourth position specifies the target. In a longer prefix this realizes exactly the possible extensions. The new letter fits in the prescribed gap among the six stored letters, choosing a fresh real avoiding the finitely many forgotten values, always above the initial minimum. No forgotten value enters a later window. Conversely every actual extension induces just such an order.

At any reachable state test the three windows crossing the seam, taking three, two or one trailing letters respectively. They depend only on the stored joint order. A successful state is equivalent to a finite avoiding circle, and reachability search terminates on the finite graph. [independent.out](independent.out) gives 4,096 survivors after size four, 44 after size five, and 44 after reachability. Only then does the program read [classes4.txt](classes4.txt) and verify equality of the labelled families.

**Separate certificate check (exact computation).** [verify.py](verify.py), also by the same author, reads both saved lists without importing the generator. It checks the rotation choices, orbit sizes and disjointness. For each representative it flags allowed edges with a missing or mismatched sign or a failed inequality, then computes transitive closure using bit masks. Each flagged edge has no path back to its source, even allowing a path of length zero. Hence every closed walk would have a single sign and satisfy all its comparisons. This verifies the lower bounds separately from the search for representatives. The output is in [verify.out](verify.out). The referee's programs in `audit/` are an outside check of both counts.
