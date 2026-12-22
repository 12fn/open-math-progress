# Additions: small examples and sharper statements

> **Checking status (22 December 2026): written by one AI and checked by another, no human review.** The three AI referees (Anthropic Claude) found these statements while refereeing the main proofs. A separate Claude session then went through every argument by hand and tested the statements with programs written from scratch. All statements below survived. Nothing on this page is in Lean, and our searches for earlier work did not look for these statements in particular. Results marked *by computer* have no proof on paper.

The words "word", "minor", "rank", "presentation", "lift" and "locally great" are explained on [the main page](README.md). Each part names its conventions.

## Intervals

This part uses the conventions of Jeffs's 2021 dissertation. The empty word is in every code and counts as a word.

### How minors are listed

Write $`T(C)`$ for the family of nonempty proper trunks of $`C`$. Let $`f:C\to D`$ be a surjective morphism. Pulling back gives an injective map from $`T(D)`$ into $`T(C)`$, and its image $`S`$ is closed under nonempty intersections. Two words $`x,y`$ of $`C`$ have the same image under $`f`$ exactly when they lie in the same members of $`S`$, because the trunks of $`D`$ tell its words apart. So $`D`$ is recovered from $`S`$: merge the words that lie in the same members of $`S`$, and send the words in no member to $`\varnothing`$. Conversely every subfamily $`S`$ of $`T(C)`$ that is closed under nonempty intersections gives a minor in this way, and its rank is $`|S|`$. Different families can give isomorphic minors. So all minors of $`C`$ are found by running through the closed subfamilies and removing isomorphic copies.

The program `checks/small_intervals.cpp` uses this. It stores a code as a pair $`(M,W)`$. Here $`M`$ consists of $`\varnothing`$ and the members of $`T(C)`$, ordered by inclusion, and $`W`$ is the set of smallest trunks of the nonempty words. A pair is a code exactly when different elements of $`M`$ lie above different subsets of $`W`$, that is, when the sets $`\{w\in W: w\subseteq s\}`$ for $`s\in M`$ are all different. The program `checks/small_examples.py` works with families of sets instead, and shares no code with it.

### The lowest rank and the fewest words

1. **By rank, by computer.** Up to isomorphism there are 1, 1, 2, 6, 21, 91, 479, 2990, 21695 codes of ranks 0 to 8. They span 1,163,982 intervals. Every interval whose top has rank at most 7 is unimodal. Exactly 33 intervals with a top of rank 8 are not.
2. **An example of rank 8, by computer.** The interval from {∅, 1, 2, 3, 123} to {∅, 2, 3, 4, 124, 125, 345} has counts 1, 2, 1, 2, 1 at ranks 4 to 8.
3. **By number of words, by computer.** If the top of an interval has at most five words, the interval is unimodal. There are 281 such codes and 15,143 such intervals. So the six words of the example on the main page are the fewest possible for a top. The tops of the 33 intervals in item 1 have at least seven words. Hence 9 is the lowest rank possible for a top with six words, and the example attains it.

### All minors of one code

One might hope that intervals starting at the very bottom of the poset, which consist of all minors of one code, are better behaved. They are not.

**Statement.** The code {∅, 13, 23, 123, 46, 56, 456} has 1, 1, 2, 3, 4, 3, 4, 2, 1 minors at ranks 0 to 8, up to isomorphism.

**Proof.** The code consists of two copies of $`Q=\{\varnothing,13,23,123\}`$ on separate neurons. The nonempty proper trunks of $`Q`$ are

```math
m=\{123\},\qquad a=\{13,123\},\qquad b=\{23,123\},\qquad c=\{13,23,123\}.
```

Since $`a\cap b=m`$ is the only intersection of two of them that is not one of the two, a subfamily is closed exactly when it contains $`m`$ whenever it contains $`a`$ and $`b`$. Exchanging $`a`$ and $`b`$ is a symmetry. We first list the minors of one copy.

| Rank | Closed subfamilies, one for each minor | Number |
|---|---|---:|
| 0 | the empty family | 1 |
| 1 | {m} | 1 |
| 2 | {m, a} | 1 |
| 3 | {m, a, b} and {m, a, c} | 2 |
| 4 | {m, a, b, c} | 1 |

Any single trunk gives the code with two words. Any two trunks of $`Q`$ are nested, except $`a,b`$, so all closed pairs give a chain of three words. Of the closed triples, $`\{m,a,c\}`$ and $`\{m,b,c\}`$ are chains and $`\{m,a,b\}`$ is not, and $`\{a,b,c\}`$ is not closed.

A closed subfamily of the two copies is a pair of closed subfamilies, one from each copy, because trunks from different copies do not meet. Inside one copy any two trunks meet, since all contain the word 123. So the two parts of a minor can be recognized: they are the classes of trunks linked by overlaps. A minor is therefore the same as an unordered pair of minors of $`Q`$. With $`p(t)=1+t+t^2+2t^3+t^4`$ the number of unordered pairs by total rank is given by

```math
\tfrac12\bigl(p(t)^2+p(t^2)\bigr)=1+t+2t^2+3t^3+4t^4+3t^5+4t^6+2t^7+t^8. \qquad\square
```

A program confirms the count.

## Lifts in the dissertation's conventions

Part B of the main page shows that every intersection-complete code has a presentation through which every presentation has at least one lift. That uses the 2020 paper's conventions. Here we use those of the 2021 dissertation: every code contains ∅, and proper trunks pull back to proper trunks. An output neuron of a morphism is then either never present or tests a **nonempty** set. Call a presentation *weakly terminal* if every presentation of the same code has at least one lift through it.

For a presentation $`g`$ of an intersection-complete code $`C`$ let $`A_x`$ be the smallest face whose image contains the word $`x`$. For a vertex $`i`$ of the source let $`p_i=\{x:i\in A_x\}`$. As shown in [§3 of the main proof](universal-presentations.md#3-existence-with-uniqueness-removed), $`p_i`$ is a *pattern*: for every word $`c`$, removing $`p_i`$ from $`\downarrow c`$, the set of words contained in $`c`$, leaves a set $`\downarrow d`$ for some word $`d`$. Patterns are upward closed. In the present conventions $`A_\varnothing=\varnothing`$, so no $`p_i`$ contains $`\varnothing`$.

### A code without a weakly terminal presentation

**Statement.** The code $`C=\{\varnothing,1,2,3,4,5,123,145\}`$ has no weakly terminal presentation.

**Proof.** Let $`\Delta`$ be two triangles $`pqr`$ and $`pqs`$ with the common edge $`pq`$. Let $`g`$ be the presentation in which the outputs 1, 2, 3, 4, 5 test $`pq,pr,qr,ps,qs`$. Let $`g'`$ be the same with the tests of 4 and 5 exchanged. Suppose $`f`$ is weakly terminal, with smallest faces $`B_x`$ and patterns $`p_v`$ for its vertices $`v`$.

Take a lift $`h`$ with $`fh=g`$, and let $`s_v`$ be the set tested by the output $`v`$ of $`h`$. Then the smallest faces of $`g`$ are $`A_x=\bigcup_{v\in B_x}s_v`$. Every $`v`$ in some $`B_x`$ has $`s_v`$ nonempty. Choose $`i\in s_v`$. Then $`x\in p_v`$ implies $`i\in A_x`$. So each nonempty $`p_v`$ lies inside some pattern $`p_i`$ of $`g`$, and in the same way inside some pattern of $`g'`$.

The word 1 is not contained in the word 2, so $`B_1\not\subseteq B_2`$, and some $`v`$ has $`1\in p_v`$ and $`2\notin p_v`$. As $`p_v`$ is upward closed, it contains 123 and 145. Remove $`p_v`$ from $`\downarrow123=\{\varnothing,1,2,3,123\}`$. What is left contains 2 and not 123, so it must be $`\downarrow2`$, and hence $`3\in p_v`$. Remove $`p_v`$ from $`\downarrow145`$. What is left has at most one of 4 and 5, so $`p_v`$ contains 4 or 5.

The patterns of $`g`$ are

```math
p_p=\{1,2,4,123,145\},\quad p_q=\{1,3,5,123,145\},\quad p_r=\{2,3,123\},\quad p_s=\{4,5,145\}.
```

Only $`p_q`$ contains both 1 and 3, so $`4\notin p_v`$. For $`g'`$ the only such pattern is $`\{1,3,4,123,145\}`$, so $`5\notin p_v`$. This is a contradiction. $`\square`$

### An exact criterion

Let $`P^*`$ be the set of nonempty patterns of $`C`$ that do not contain $`\varnothing`$. A subfamily of $`P^*`$ *separates* if for all words $`x\not\subseteq y`$ some member contains $`x`$ and not $`y`$. Call $`q\in P^*`$ *universal* if the family $`\{p\in P^*:q\not\subseteq p\}`$ does not separate. In other words, every separating family has a member that contains $`q`$.

**Statement.** An intersection-complete code has a weakly terminal presentation in the dissertation's conventions if and only if every member of $`P^*`$ is a union of universal patterns.

**Proof.** *Only if.* For every separating $`G\subseteq P^*`$ the construction in §3 of the main proof, carried out with $`G`$ in place of $`P`$, gives a presentation whose patterns are exactly the members of $`G`$. It satisfies the present conventions because no member of $`G`$ contains $`\varnothing`$ and separation gives every nonempty word a nonempty smallest face. Let $`f`$ be weakly terminal with patterns $`p_v`$. As in the last proof, each nonempty $`p_v`$ lies inside a member of every separating $`G`$, so it is universal. Now take $`G=P^*`$, a member $`p\in P^*`$ and a word $`x\in p`$. Since $`A_x=\bigcup_{v\in B_x}s_v`$ contains $`p`$ as a vertex, there is $`v`$ with $`x\in p_v`$ and $`p\in s_v`$, and then $`p_v\subseteq p`$. So $`p`$ is a union of universal patterns.

*If.* Let $`Q`$ be the set of universal patterns. The whole family $`P^*`$ separates, since for $`y\in C`$ the set $`C\setminus\downarrow y`$ is a pattern without $`\varnothing`$. Each of its members is a union of members of $`Q`$, so $`Q`$ separates too. Build the presentation $`F_Q:K_Q\to C`$ as in §3 with $`Q`$ in place of $`P`$. Let $`g`$ be any presentation with patterns $`p_i`$, and put

```math
H(t)=\{q\in Q:\{i:q\subseteq p_i\}\subseteq t\}.
```

The nonempty patterns among the $`p_i`$ separate, because $`x\subseteq y`$ holds exactly when $`A_x\subseteq A_y`$. As $`q`$ is universal, some $`p_i`$ contains it, so the tested set is nonempty, as these conventions demand. Each $`p_i`$ is a union of members of $`Q`$. So the sets $`\{i:q\subseteq p_i\}`$ for $`q\in Q`$ with $`x\in q`$ have the union $`\{i:x\in p_i\}=A_x`$. Hence all $`q\in Q`$ with $`x\in q`$ lie in $`H(t)`$ exactly when $`A_x\subseteq t`$. This says that $`F_Q(H(t))=g(t)`$. $`\square`$

### The fewest words, by computer

We applied the criterion to all intersection-complete codes with at most eight words, counting ∅. Up to isomorphism these are the finite meet-semilattices.

| Words | Codes | Without a weakly terminal presentation |
|---:|---:|---:|
| 1 | 1 | 0 |
| 2 | 1 | 0 |
| 3 | 2 | 0 |
| 4 | 5 | 0 |
| 5 | 15 | 0 |
| 6 | 53 | 0 |
| 7 | 222 | 0 |
| 8 | 1078 | 2 |

The two exceptions are the code above and {∅, 1, 2, 3, 4, 15, 2346, 1257}. So eight is the fewest number of words. This count relies on the criterion. As a further test, the program `checks/strict_lifts.py` compares it with literal lifts for all presentations by complexes with at most four vertices.

## Deleting a neuron

The statements in this part hold in both conventions, in the form given.

### A smaller example

**Statement.** The code with the 51 words

```text
1 2 3 4 5 6 7 8 12 13 14 15 16 19 23 24 25 27 28 34 35 36 37 38 45 46
48 56 67 68 78 124 129 134 135 136 156 179 189 235 237 238 245 348 367
456 468 678 1279 1289 1789
```

is locally great, and deleting neuron 9 gives the same 49-word code as on the main page, which is not. Adding a marker neuron to every word and then the empty word gives an example with 52 and 50 words. All four codes are reduced.

**Why.** The 51 words are exactly the faces of the complex $`K`$ of the main page whose link is not collapsible. Every other face has a collapsible link, so it does no harm if it is missing. For the same reason this is the locally great code with the fewest words among those with complex $`K`$. We do not say that it has the fewest words among all examples. The program `checks/small_deletions.py` decides every link exactly and checks the four codes.

### The number of neurons is the smallest possible

**Statement.** A code that is locally good and not locally great has at least 8 neurons, and at least 9 if it contains the empty word. So if deleting one neuron from a locally great code gives a code that is not locally great, the first code has at least 9 neurons, and at least 10 if it contains the empty word. The examples attain all four numbers.

**Proof.** Bhaskar Bagchi and Basudeb Datta proved that every complex with at most 7 vertices whose homology modulo 2 is that of a point is collapsible ([*Combinatorial triangulations of homology spheres*](https://doi.org/10.1016/j.disc.2005.06.026), *Discrete Mathematics* 305 (2005), 1–17, [arXiv:math/0506536](https://arxiv.org/abs/math/0506536)). We read this in the abstract of the arXiv version of 2012. The journal published a [corrigendum](https://doi.org/10.1016/j.disc.2014.11.010) in 2015, which we could not read. Let the code be locally good and not locally great. Some missing face has a link that is contractible and not collapsible, so this link has at least 8 vertices. If the empty word is in the code, the missing face is not empty, and its neurons are not in the link. This gives one more neuron. A locally great code is locally good, and so are its minors. Hence the bound applies to the code after the deletion. $`\square`$

This says nothing about other morphisms, where the first code could have fewer neurons than the second.

### Infinitely many codes for which the choice matters

**Statement.** Let $`\Delta`$ be a contractible complex that is not collapsible. Then $`\Delta\setminus\{\varnothing\}`$ is a reduced code that is not locally great, and it is isomorphic to a locally great code.

**Proof.** The only missing face is $`\varnothing`$ with link $`\Delta`$, so the code is locally good and not locally great. By [the theorem on classes](deletion.md#classes-with-at-least-one-locally-great-code) it is isomorphic to a locally great code. It is reduced: every neuron occurs alone as a word, and $`\Delta`$ has at least two vertices, so no trunk can be described without its own neuron. $`\square`$

There are infinitely many such complexes, for example dunce hats joined one after another at single vertices. By Jeffs's Proposition 5.8 each of these codes is also minimally non-convex. This means that the code has no realization by convex open sets, but everything strictly below it does. In the dissertation's conventions use the version with a marker neuron and the empty word (Theorem 4.4.3 there).
