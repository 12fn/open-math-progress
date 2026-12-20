# Five questions are necessary and sufficient for seven ternary positions

## The game and the claim

Wayne Goddard, [*Static Mastermind*, JCMCC 47 (2003), pp. 225–236](https://combinatorialpress.com/article/jcmcc/Volume%20047/vol-047-paper%2017.pdf#page=2), defines \(g(n,k)\) in §1. The exact entry in the §2 table on p. 226 at **Colours 3, positions 7** is “≤ 5*”. The star credits Bogomolny and Greenwell. The question in the shortlist asks whether this upper bound can be reduced.

**Theorem.** \(g(7,3)=5\). In fact, for every ordered list of four questions there are two different secrets with the same multiplicity of every colour and the same number of exact matches on every question.

All words here have seven positions and alphabet \(A=\{0,1,2\}\), with repetitions allowed. The questions are fixed before any answers. Success means the answers uniquely determine the secret. The inferred word costs no additional question.

Write \(N_a(x)\) for the number of occurrences of colour \(a\) in word \(x\). For question \(q\) and secret \(x\), set
\[
 B(q,x)=\sum_i [q_i=x_i],\qquad
 M(q,x)=\sum_{a\in A}\min(N_a(q),N_a(x)).
\]
The paper characterizes Black plus White as the greatest number of exact matches after permuting the question. Each summand of \(M\) is a per-colour upper bound. For each colour put as many copies as possible in the matching secret positions, then fill the remaining positions arbitrarily with the unused copies. These placements are disjoint and attain all the bounds. Hence the answer is equivalently \((B,M)\) or \((B,M-B)\).

## Five suffice

Here and in [the witness](cert/five.txt) the digits 1, 2, 3 denote 0, 1, 2 respectively. Use the five rows

```text
1133332
2213332
2113223
2121131
3113222
```

This list came from the scout notes. Verification is independent of its discovery. For every integer from 0 through 2186 inclusive, take its seven ternary digits including leading zeroes. This visits each word exactly once. [check.cpp](check.cpp) computes the five replies by removing the exact matches, then matching each remaining question peg to at most one unused secret peg of the same colour. This consumes exactly the smaller remaining multiplicity for each colour. Insertion of the reply tuple into an initially empty ordered set succeeds as a new element in every case. The set has 2,187 elements. A second verification in Lean checks a left inverse on all seven-tuples of colours.

## The lower bound as a property of columns

Regard four questions as a matrix, and write its ordered columns as \(p=(c_1,\ldots,c_d)\), initially allowing \(d\le 7\). For a word \(x\in A^d\) define
\[
 S_p(x)=\left(\left(\sum_{i=1}^d [c_i(r)=x_i]\right)_{r=0}^3,
                      (N_a(x))_{a=0}^2\right).
\]
Call \(p\) good if this map is injective. A full solution must be good. Two distinct inputs with equal vectors have identical \(B\) for each question, and their equal colour counts also give identical \(M\). We can therefore give the questioner the entire secret histogram for free and still prove impossibility.

Three facts reduce the search.

1. **Heredity.** A collision on any subset of positions extends to the whole matrix by putting identical symbols at each other position. Each component of the two vectors increases by the same amount. Every submatrix of a good matrix is good.
2. **Distinctness.** Two identical columns permit a collision by interchanging 0 and 1 at their positions. The two histograms agree and each row has the same number of exact matches. Thus a good matrix has distinct columns.
3. **Symmetries.** Reordering positions can be undone by the same reordering of the secret. Reordering questions permutes the first four components. Relabelling all colours by one bijection, applied also to the secret, leaves the first four components unchanged and permutes the last three. All three operations preserve goodness. The colour permutation must act globally for this argument.

Encode a column by \(\sum_{r=0}^3 c(r)3^r\) in \(\{0,\dots,80\}\). Suppose there were a good seven-column matrix. Among **all** good matrices of that size choose a lexicographically greatest column sequence. This maximum exists by finiteness. It must be strictly decreasing by distinctness and position symmetry. Moreover, if a prefix of it can be transformed by a row permutation and global colour permutation and then rearranged into a lexicographically larger prefix, apply those same row and colour permutations to the entire matrix and rearrange just the prefix. The result is a good matrix larger than the maximum. This contradiction applies regardless of what happens to the suffix.

## The finite refutation

[cert/four.bin](cert/four.bin) is a tree proving that no such greatest sequence exists. Its root has empty prefix and next-column bound 81. Each node is checked by exactly one of the following rules.

* A **collision** supplies different words on the prefix. Check equal counts of all three colours and all four exact-match counts directly. Heredity excludes all completions.
* A **symmetry** supplies the two permutations. Check bijectivity, transform the current prefix and sort the result into descending order. Require a strict lexicographic increase. The maximality argument excludes all completions as the chosen maximum.
* A **split** requires length less than seven. For bound \(b\), check a child for each \(i=b-1,b-2,\dots,0\) with \(i\) appended and new bound \(i\). These are all the possible next columns. An empty child list is legitimate at bound zero since another position is still required.

Induction up this tree excludes the maximum. A split at depth seven would be an unjustified leaf and is rejected. A node cannot silently omit a child because the reader constructs the child list from the prefix itself. This argument needs no assertion about how often each orbit occurs or how the search found its witnesses.

### Exact interchange format

The file is a preorder sequence of unsigned 32-bit little-endian integers \(w\), one per node. No header or trailing data is allowed.

* If \(w\bmod 8\ne0\), the low octal digit refers to the most recently appended position, the next digit to the previous position, and so on. Digits 0 through 6 denote respectively \((0,0),(0,1),(0,2),(1,0),(1,2),(2,0),(2,1)\). Equal symbols can always be changed to 0 on both sides. The reader rejects digit 7 or excess digits.
* Otherwise, if \(w\bmod16=8\), read \(\lfloor w/16\rfloor\) in base 4 from the low end. The first four digits are \(r(0),\ldots,r(3)\) and the next three are \(f(0),\ldots,f(2)\). The new entry in row \(j\) is \(f(c(r(j)))\). The reader rejects excess digits.
* Otherwise the word is 16 times the number of nodes in this subtree, including this node. The reader verifies this size after checking the children.

The standalone reader computes the following counts by traversal. These are counts of nodes in this particular proof, not numbers of equivalence classes.

| Prefix length | Splits | Symmetries | Collisions |
|---:|---:|---:|---:|
| 0 | 1 | 0 | 0 |
| 1 | 4 | 77 | 0 |
| 2 | 54 | 256 | 0 |
| 3 | 780 | 2,217 | 39 |
| 4 | 11,614 | 15,028 | 2,074 |
| 5 | 204,862 | 0 | 80,061 |
| 6 | 41,838 | 0 | 3,549,989 |
| 7 | 0 | 0 | 498,850 |

All 4,407,744 nodes pass. Therefore every four questions have the asserted collision. Appending arbitrary legal rows to any shorter solution would give a four-row solution, so this also excludes shorter lists. Together with the five rows above this proves the theorem.

## Independent computation

[independent.cpp](independent.cpp) uses neither the tree nor any row or colour symmetry. It forms all five-subsets of the 81 columns. For each, it groups secrets by composition by permuting each nondecreasing word, and checks for duplicate vectors of the four black counts within each group. The key is a base-8 numeral with four digits, each at most seven, so no carries can occur. A fresh mark is used for every group. Even testing every group of every subset of sizes 5, 6 and 7 would use fewer than \(3\cdot81^7\cdot3^7<2^{64}\) marks per counter.

For increasing \(a_1<\cdots<a_5\) the table index is \(\sum_{j=1}^5\binom{a_j}{j}\). Indeed the number of five-subsets with smaller largest element is \(\binom{a_5}{5}\). For equal largest element the relative order is that of the remaining four-subsets, and repeating the argument gives the formula. Thus this is a zero-based rank without collisions.

The program visits every increasing six-subset. It rejects it if any five-subset failed, otherwise tests the six-subset directly. Every survivor is extended by every larger seventh column and each extension is tested directly. Heredity makes all omissions safe. No extension survives. This is a separate reproduction of the lower bound. The verification instructions and implementation boundaries are in [RESULT.md](RESULT.md).
