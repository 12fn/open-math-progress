# How few minimal reactions can a set of chemical species have?

> **Checking status (23 December 2026): AI-generated, no human review.** The proof was written by an AI agent (Claude). Two other AI sessions, one of them on our other machine, read it line by line, each with its own programs, and found it sound. The first asked for corrections and the second for small changes of wording, and all of these are in. No human has read it, and it is not formalised in Lean. The proof is by hand, and the programs only support it. The list of all optimal sets in [all-minimisers.md](all-minimisers.md) was written by an AI referee and checked by two more AI sessions, one of them on our other machine.

**The arrangement proposed by Laflamme and Szalkai in 1998 is best for every even rank. For odd rank $`n`$ it is best except for $`2n\le m\le(5n-3)/2`$ species, where one reaction fewer is possible, and no better.** So their conjecture holds for all large sets, with an explicit bound, which is how I. Szalkai stated it in 2014. Read for every size, as printed in 1998, it fails for each odd rank $`n\ge3`$.

**Links:** [proof](proof.md) · [all optimal sets](all-minimisers.md) · [prior work and credit](PRIOR_WORK.md) · [open questions](CONJECTURES.md) · [referee report](audit-opus/AUDIT.md)

## In plain words

Write each chemical species as a list of atom counts. With the atoms H, C, N, the molecule HCN is the vector (1, 1, 1) and CH is (1, 1, 0). A balanced reaction is then a linear relation between such vectors. A reaction is *minimal* if none of its species can be left out. Its species form a *minimal dependent set*: they are linearly dependent, but any smaller part is independent. Laflamme and Szalkai call such a set a *simplex*. In matroid theory it is a *circuit*.

Take $`m`$ species, no two of them proportional, whose vectors span a space of dimension $`n`$, the *rank*. What is the least possible number of minimal reactions? In 1998 Laflamme and Szalkai proposed an answer: put the vectors into planes, as evenly as possible, with the planes independent of each other. If $`n`$ is odd, one dimension is left over. Then one vector lies outside all these planes, and one more lies in the plane spanned by it and a vector of a smallest plane.

**An example with six species.** Here $`m=6`$ and $`n=3`$. The 1998 arrangement has 8 minimal reactions. An example is H, C, CH, N, CN, CN₂. But the six species H, C, N, CH, CN, HCN have only 7:

| number of species | minimal reactions |
|---|---|
| 3 | H + C = CH |
| 3 | C + N = CN |
| 3 | H + CN = HCN |
| 3 | N + CH = HCN |
| 4 | H + C + N = HCN |
| 4 | H + CN = N + CH |
| 4 | C + HCN = CH + CN |

These are balance equations only. Whether such a reaction takes place is a question for chemistry, as the 1998 paper also says. The script `checks/worked_example.py` tests all subsets of both sets.

**The answer.** Seven is the minimum for this size, and the example is typical. For odd rank and $`2n\le m\le(5n-3)/2`$ the best set consists of six vectors like those above, together with planes of 4 or 5 vectors. It has exactly one minimal reaction less than the 1998 arrangement. For all other sizes the 1998 arrangement cannot be beaten by real vectors.

## Exact statements

A finite set of nonzero vectors, no two parallel, is an example of a *simple matroid*. Below, $`c(M)`$ is the number of circuits of a matroid $`M`$ with $`m`$ points and rank $`n`$. A *line* is a set of rank 2, which for vectors means that they lie in a common plane through the origin.

**Theorem 1 (main inequality).** For every simple matroid and every integer $`q\ge1`$,

```math
c(M)\ \ge\ \binom q2\,m-\binom{q+1}3\,n .
```

**Even rank.** Let $`n=2t`$ and $`m=tq+j`$ with $`0\le j<t`$. Then the right side is exactly the number of circuits of the 1998 configuration, $`t\binom q3+j\binom q2`$. So this configuration is optimal for every $`m`$. It is the only optimal one for $`m\ge2n`$.

**Odd rank.** Let $`n=2t+1\ge3`$ and $`m=tq+2+j`$ with $`q\ge2`$ and $`0\le j<t`$. The 1998 configuration has

```math
\mathrm{conj}(n,m)=\binom q2\,m-\binom{q+1}3\,n+\binom q3-q+2
```

circuits. For real vectors:

* The minimum is $`\mathrm{conj}(n,m)-1`$ for $`2n\le m\le(5n-3)/2`$. The only optimal set is $`K_4`$ plus $`(n-3)/2`$ lines of 4 or 5 points. Here $`K_4`$ is the matroid of the six vectors above, which is also that of the edges of a complete graph on 4 vertices.
* The minimum is $`\mathrm{conj}(n,m)`$ for all other $`m>n`$. For $`m\ge3n-1`$ the 1998 configuration is the only optimal one. For $`(5n-1)/2\le m\le3n-2`$ there are always others.

**All simple matroids.** For even rank nothing changes. For odd rank the seven-point Fano plane, which is not a set of real vectors, does better in two more ranges. The minimum is $`\mathrm{conj}-3`$ for $`(5n-1)/2\le m\le3n-2`$ and $`\mathrm{conj}-2`$ for $`3n-1\le m\le(7n-7)/2`$. Elsewhere it is the same as for real vectors.

**The first values.** Round brackets give the 1998 configuration where it is not optimal. Square brackets give the minimum over all simple matroids where it is smaller.

| rank | sizes | least number of circuits, in order |
|---|---|---|
| 3 | 4 to 12 | 1, 3, 7 (8), 17 [14], 31, 51, 78, 113, 157 |
| 4 | 5 to 13 | 1, 2, 5, 8, 14, 20, 30, 40, 55 |
| 5 | 6 to 14 | 1, 2, 4, 7, 11 (12), 17 (18), 27 [24], 37 [34], 51 [49] |
| 6 | 7 to 15 | 1, 2, 3, 6, 9, 12, 18, 24, 30 |

| rank | range where the 1998 configuration is not optimal, real vectors | further range, all simple matroids |
|---|---|---|
| 3 | 6 | 7 |
| 4 | none | none |
| 5 | 10 to 11 | 12 to 14 |
| 6 | none | none |

## Which form of the conjecture is true?

* **For sufficiently large sets it is true.** This is Conjecture 4.27 in I. Szalkai's 2014 dissertation. "Sufficiently large" can be taken as $`m\ge2n`$ for even $`n`$ and $`m\ge3n-1`$ for odd $`n`$.
* **For every size it is not.** The versions printed in 1998, 2011 and 2013 have no condition on the size. They miss the short range above for every odd $`n\ge3`$.
* **The authors knew the first exception.** In 2011 B. Szalkai and I. Szalkai excluded six vectors from the theorem for rank 3 and thanked P. Sellers for pointing out the error.
* **Uniqueness** can also fail for small sets, for example for 10 vectors of rank 6. The 1998 paper itself draws several optimal sets for four and for seven vectors in rank 3.

Problem 2 of the 2013 survey asks which matroids without loops and parallel elements have the fewest circuits and the fewest bases. We give the least number of circuits for every size, and the optimal matroids for $`m\ge2n`$. We say nothing about bases.

## Why it works

Pick a line of the matroid with $`k`$ points and contract it. This lowers the rank by 2. Circuits of the smaller matroid lift to circuits of the original one, and the line adds circuits of its own. If contraction creates no parallel points, the inequality follows by induction. If it does, several points lie in a common plane with the line. Then there are many extra circuits, and one has to show that they pay for the loss. Choosing a shortest line with at least three points makes this work.

For odd rank the induction ends in rank 3, so everything depends on the planes. Only two of them beat the 1998 arrangement: $`K_4`$ with 6 points and the Fano plane with 7. This is where the exceptions come from. Details are in [proof.md](proof.md).

## Credit

* **The question, the configuration and rank 3** are due to C. Laflamme and I. Szalkai, [*Electron. J. Combin.* 5 (1998), #R40](https://doi.org/10.37236/1378).
* **Rank 4 with $`m\ge24`$** and the exclusion of six vectors in rank 3, with credit to P. Sellers, are in B. Szalkai and I. Szalkai, [*J. Math. Chem.* 49 (2011), 1071–1085](https://doi.org/10.1007/s10910-010-9798-8).
* **The matroid question and the bound $`m-n`$**, our inequality for $`q=2`$, are due to Gy. Dósa, I. Szalkai and C. Laflamme (*PU.M.A.* 15, 2004). They also solved the case with parallel elements.
* **What we add**, as far as a limited search shows: the inequality for $`q\ge3`$, the minimum for all remaining ranks and sizes, the exact range of exceptions and the optimal sets there.

We found no earlier proof. One related paper, by Alahmadi and others (2015), could not be read, and an overlap with the inequality cannot be excluded. See [PRIOR_WORK.md](PRIOR_WORK.md).

**Who did what.** An AI agent (Claude) wrote the proof. An AI referee (Claude) read every line in a separate session and searched 86 pairs of rank and size exhaustively. A second AI reader on our other machine did the same with its own programs. It reported agreement for all 1094 simple matroids with at most 8 points and for 47 pairs of rank and size. Those programs are not included here. A separate AI audit looked for prior work.

## Limits

* The list of all optimal sets covers $`m\ge2n`$ only.
* Real vectors and all simple matroids are settled. Finite fields are not: long lines do not fit there, and the minimum can be larger.
* The count includes reactions that never happen in a flask, and vectors that are no real molecules. We make no claim about actual chemistry.

## Running the checks

From this folder, run `bash verify.sh`. It needs only Python 3 and no network, and takes under a minute. `bash verify.sh full` also runs the longer searches, needs up to 3 GB of memory and takes about eight minutes. Its last step needs `g++` and is skipped, with a message, if that is missing.

| Command | What it checks |
|---|---|
| `python3 checks/worked_example.py` | The seven reactions above, and eight for the 1998 arrangement. With `altered` one species is changed, and the claim must be rejected. |
| `python3 checks/values.py` | The two tables. With `altered` the exception for the Fano plane is left out, and this must be rejected. |
| `python3 checks/counterexamples_ranks.py` | The six smallest exceptions for real vectors, by ranks of all subsets, four Fano examples, and the bounds on random vectors. |
| `python3 checks/counterexamples_relations.py` | The same six exceptions by a separate program that uses linear relations. |
| `python3 checks/small_matroids.py 7` | The minimum over all simple matroids with at most 7 points. Use 8 for all 1094 with at most 8 points. |
| `python3 checks/inequalities.py` | The inequalities between integers in the proof, in finite ranges. |
| `python3 checks/all_minimisers.py` | The optimal sets in ranks 3, 4 and 5 for up to 12 points. Use 14 for the full range. |
| `bash verify.sh` | All of the above and the referee's three Python programs. |
| `bash verify.sh full` | In addition 8 points, 14 points, and the referee's search over 86 pairs of rank and size. |

The programs in `audit-opus/programs/` are the referee's own. We added final comparisons and a guard against `python3 -O` to the three Python files. The search `enum2.cpp` is unchanged, and `enum_output.txt` is its output.
