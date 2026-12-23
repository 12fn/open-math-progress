# Six-alternative abundance

For a set $X$ of $n\ge 6$ alternatives let $L(X)$ be its strict linear orders, written best first. Write $`D|_S=\{w|_S:w\in D\}`$, deleting names outside $S$ and counting each resulting order once. Write
```math
m_6(D)=\min_{S\subseteq X,\ |S|=6}\#(D|_S),\qquad
M_6(n)=\max_{D\subseteq L(X),\ D\ \mathrm{Condorcet}} m_6(D).
```
A Condorcet domain is one on which every odd profile, allowing repeated voters' orders, has transitive strict majority. Thus $m_6(D)\ge s$ is precisely $(6,s)$-abundance as in [Karpov, Markström, Riis and Zhou, §2 and Definition 1](https://arxiv.org/pdf/2401.11912#page=2).

**Theorem.** $M_6(6)=45,\ M_6(7)=42,\ M_6(8)=41,\ M_6(9)=39$.
For all $n\ge 8$, $M_6(n)\le 41$. For all $n\ge 9$, $M_6(n)\le 39$.

The values at $n=6,7$ and the bound $M_6(8)\ge 41$ are already in Theorem 5(4–6) of that paper and its proof. They are proved again here.

The only computer-assisted steps below are the two finite lemmas. The files and exact commands are listed in [README.md](README.md).

## 1. Triple test

For distinct $a,b,c$, partition the six orders into
```math
\{abc,bca,cab\},\qquad \{acb,cba,bac\}.
```
A domain is Condorcet if and only if every triple projection misses at least one word in each class.

Indeed, three voters realizing all three words of one class give a strict cycle, so transitivity implies the test. Conversely, majority for an odd profile is a tournament. A failure of transitivity therefore gives a directed triangle, say $a>b>c>a$ in majority. The strict majorities voting for the first two edges intersect, yielding a voter with $abc$. The same argument on the other two pairs of consecutive edges yields $bca$ and $cab$. Reversing the triangle interchanges the classes. This proves the criterion for electorates of every odd size.

## 2. The finite relaxation

For a nonempty domain, relabel according to one of its orders so that the identity belongs to it. This preserves all the quantities at issue, and positive abundance ensures nonemptiness. Now on any triple with labels $`a<b<c`$, the missing word in the first class can be chosen from $bca,cab$, since $abc$ occurs. Choose one missing word in the second class as well. The six possible pairs are exactly the following never conditions, with the position measured **within this triple**.

| digit | forbidden position | two excluded words |
|---:|---|---|
| 0 | $a$ second | $bac,cab$ |
| 1 | $a$ third | $bca,cba$ |
| 2 | $b$ first | $bac,bca$ |
| 3 | $b$ third | $acb,cab$ |
| 4 | $c$ first | $cab,cba$ |
| 5 | $c$ second | $acb,bca$ |

Make a single such choice on each triple of the whole ground set. Denote the resulting function by $f$. For a six-set $S$, define
```math
B_S(f)=\{p\in L(S): p\text{ avoids the two excluded words on each triple of }S\},
\qquad b_S(f)=|B_S(f)|.
```
We have $D|_S\subseteq B_S(f)$, because projecting and then restricting again gives the same order on each triple. In particular, if $D$ is $(6,s)$-abundant then **one and the same** $f$ satisfies $b_S(f)\ge s$ for all $S$. There is no requirement that the words in $B_S(f)$ extend to global rankings. The inclusion is used only for upper bounds. No maximality, inheritance table or hypothesis on discordant domains enters the argument.

## 3. Finite lemma for the upper bounds

Let $R_n(s)$ consist of all labelled assignments $f$ to the $\binom n3$ triples such that $b_S(f)\ge s$ for every six-set. Different choices for the same domain can be counted separately. The computed cardinalities are

| $n$ | $s=39$ | 40 | 41 | 42 | 43 | 44 | 45 |
|---:|---:|---:|---:|---:|---:|---:|---:|
| 6 | 175,160 | 80,858 | 23,598 | 5,558 | 434 | 133 | 45 |
| 7 | 1,220,538 | 700,532 | 48,628 | 7,164 | 0 | 0 | 0 |
| 8 | 4,216,401 | 832,615 | 6,176 | 0 | 0 | 0 | 0 |
| 9 | 40,016 | 0 | 0 | 0 | 0 | 0 | 0 |

Also $R_6(46)=\varnothing$. Here is a proof by exhaustive replay, with details of the checker to specify the computation independently of its generator.

### Reconstruct the complete six-point relation

The checker [check_upper.cpp](check_upper.cpp) represents subsets by binary integers with the least significant bit for the smallest label. Triples are in increasing mask order, i.e. ordered by largest, then middle, then smallest element. Inserting a new largest label into all slots of each smaller permutation generates each permutation exactly once, by uniqueness of its deletion and insertion slot. The checker starts with the 720 resulting words. For each triple and digit, it builds the mask of words to reject by extracting the three-letter subword and comparing against the two literal words in §2.

At a partial assignment let $P$ be the word mask after all its bans. At the root it is full. For any unassigned triple $t$, the six branches have masks
```math
P_d=P\setminus\mathrm{banned}(t,d), \qquad 0\le d<6.
```
All extensions of branch $d$ admit only a subset of $P_d$. Discard that branch when $`|P_d|<39`$. Otherwise assign digit $d$ to triple $t$ and recurse. When no unassigned triple remains, output the assignment with score $|P|$.

The checker chooses a triple minimizing the largest child size. When evaluating a candidate it can stop as soon as the running maximum reaches the best previous maximum, since it then cannot improve that best value. If the chosen maximum is below 39, all children fail. This accounts for all pruning. Induction on the number of unassigned triples proves that every qualifying complete assignment occurs once and has its exact score. The checker compares the sorted scored relation, byte for byte, with [cert/six.txt](cert/six.txt). It uses the independently reconstructed relation for the rest of the proof.

### Simultaneous constraints for the larger orders

Make a rooted prefix tree of the reconstructed 20-digit strings with their scores at the leaves. For each $n=6,7,8,9$, process all triples of the $n$-set in increasing mask order. Run one copy of the tree on each six-set $S$, beginning at its root. A triple $t\not\subseteq S$ contributes no digit to that copy. Otherwise append the digit on $t$. **The order of these appended digits is the local table order.** The largest element in which two subsets differ determines their mask comparison, and the increasing bijection to six consecutive labels preserves that element's side. It also preserves the local roles $a,b,c$.

Try all six digits at every step. Reject a digit as soon as one affected copy has no transition. On success recurse. The checker saves all affected states before the digit loop, reads each trial transition from these saved states, and restores them on return. A failed trial needs no immediate restoration since each successful trial overwrites every affected entry before recursion.

By induction, at a recursive entry each copy points to the prefix consisting of exactly the digits assigned on its six-set. Failure means no extension can lie in $R_n(39)$. At full depth each copy has read 20 digits and carries the correct local score. Conversely each assignment in $R_n(39)$ follows one successful path all the way to the end. Count the minimum leaf score on each complete path and take cumulative sums to get the displayed columns. The checker compares all entries to [cert/counts.txt](cert/counts.txt), guards against count overflow, and rejects if any complete assignment exceeds the claimed bound for that $n$. This last test also checks the stated zero at 46 on six points.

### Independent construction of the certificates

[search.cpp](search.cpp) numbers permutations by lexicographically ordered rank vectors and tests positions by comparing the three ranks. It uses allowed masks, choosing the next triple to minimize the sum of the positive parts of $|P_d|+1-s$. The same inclusion argument proves this pruning valid. For $n>6$ it uses the identity
```math
f\in R_n(s)\quad\Longleftrightarrow\quad
f|_{[n]\setminus\{i\}}\in R_{n-1}(s)\quad\text{for every }i.
```
This follows since each six-set lies in at least one deletion and the local tests depend only on its internal triples. The program starts with the deletion of the last name. For each other deletion, the rules on its old names give the fixed prefix of an $(n-1)$-word. A tree keyed by that prefix supplies its possible suffixes. As the new triples are assigned in order, the program advances precisely the deletions retaining each triple. It tries every digit accepted by all those deletions. At the end all deletions belong to the previous relation. Thus this construction and the simultaneous six-set check compute the same sets by different recursions. Only the checker is needed for the upper-bound proof.

## 4. Finite lemma for the lower bounds

The following certificates list actual rankings. Each row is one order of the labels $1,\ldots,n$ with the best first. The last column gives the number of six-sets at each projection size, written as ordered pairs (size, multiplicity).

| $n$ | number of orders | histogram |
|---:|---:|---|
| [6](cert/orders6.txt) | 45 | (45, 1) |
| [7](cert/orders7.txt) | 96 | (42, 4), (44, 3) |
| [8](cert/orders8.txt) | 211 | (41, 12), (42, 16) |
| [9](cert/orders9.txt) | 486 | (39, 12), (40, 6), (41, 9), (42, 38), (43, 14), (44, 4), (45, 1) |

[check_lower.py](check_lower.py) checks distinctness and permutation validity, sorts each triple by its positions in each order and applies the two cyclic tests of §1. On each six-set it takes the positions of the six names in label order, replaces each by its index in the sorted list of those positions, and counts distinct tuples. Two tuples agree exactly when all pairwise comparisons agree, hence exactly when the restricted orders agree. The checker requires the entire histogram in each row. This gives the four stated lower bounds, independently of how the files were found. The [Lean proof](lean/faithfulness.md) separately verifies enough distinct projections for each bound along with the domain property.

## 5. Conclusion for every number of alternatives

The upper lemma and §2 exclude scores above $45,42,41,39$, respectively. The lower lemma attains each bound. For $6\le k\le n$, restriction to any $k$-set preserves the triple test and retains exactly the original six-set projections inside it. Therefore $M_6(n)\le M_6(k)$. This proves the asserted bounds for all larger $n$. In particular, throughout the range $n\ge6$, threshold 42 is possible exactly for 6 and 7, and thresholds 41 and 40 exactly for 6, 7 and 8. This finishes the proof.
