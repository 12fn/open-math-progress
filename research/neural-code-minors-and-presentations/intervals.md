# Intervals of neural codes under minors: proofs

This is the proof behind the first part of [the main page](README.md). It uses the conventions of Jeffs's 2021 dissertation throughout. The other two parts have their own files, [universal-presentations.md](universal-presentations.md) and [deletion.md](deletion.md), and partly use other definitions.

## The question and the answer

R. Amzi Jeffs, [*Morphisms, Minors, and Minimal Obstructions to Convexity of Neural Codes*](https://www.math.cmu.edu/~amzij/pdf/Amzi_Jeffs_Thesis.pdf#page=177), University of Washington, 2021, printed p. 163, Question 7.2.10, asks ("PCode" is written here without the subscript)

> Are intervals in PCode unimodal? That is, do the number of codes of each rank in an interval of PCode always form a unimodal sequence?

**No.** There is a closed interval with ranks 5 through 9 and respective sizes

```math
1,\quad 2,\quad 1,\quad 2,\quad 1.
```

We first prove this entirely by hand. The last section gives a separate construction with as many peaks as one likes.

## Encoding the interval

We use the dissertation's conventions (§1.3, Definitions 1.3.3, 3.1.1 and 4.1.1, and Corollary 4.5.13). A code is a finite family of subsets of a finite neuron set, including the empty word. A designation of neurons $`\sigma`$ defines the trunk of words containing $`\sigma`$. The whole code also counts as a trunk, but not as a proper one. We work with the family $`T(C)`$ of **distinct nonempty proper trunks**. These are the nonempty supports of nonempty designations. They omit the empty word. The empty trunk may be adjoined throughout, since it pulls back to itself and contributes nothing to rank. In particular, on surjections the test on $`T(C)`$ captures the entire proper-trunk condition.

A morphism pulls proper trunks back to proper trunks. Isomorphisms have morphism inverses. In the order on isomorphism classes, $`D\le C`$ means there is a surjective morphism $`C\to D`$, and the rank of $`C`$ is $`|T(C)|`$.

Write $`X`$ for the set of nonempty words, treated as row labels. The family $`T(C)`$ covers $`X`$ and separates its rows, by looking at single neurons. It is closed under intersections whenever the result is nonempty, since one takes the union of designations. Conversely, suppose $`S`$ is a family of nonempty subsets of $`X`$ with these three properties. Make a neuron for each $`s\in S`$, a word

```math
w_x=\{s\in S:x\in s\}
```

for each $`x\in X`$, and the empty word. Coverage and separation give distinct nonempty $`w_x`$. Single neurons give all members of $`S`$, and every nonempty proper trunk is an intersection of one or more such supports. Thus this code, denoted $`C(S)`$, has exactly the specified family.

Every morphism sends the empty word to the empty word. Otherwise a neuron in its image gives a proper trunk whose inverse image contains the empty word. In a bijection fixing the empty word the morphism test is precisely inclusion of the pulled-back family in the source family. For isomorphism it is equality, by applying the test in both directions. In particular relabeling by the rows above recovers the original code up to isomorphism, even if its neurons included repeated or redundant columns.

**Equal word counts.** Let $`B,U`$ be such families on the same finite $`X`$, with $`B\subseteq U`$. For any member $`D`$ of the interval from $`C(B)`$ to $`C(U)`$, take surjective morphisms

```math
C(U)\longrightarrow D\longrightarrow C(B).
```

Both maps are bijections on words since the endpoint sizes agree. Pull back $`T(D)`$ along the first map. The resulting family $`S`$ satisfies

```math
pB\subseteq S\subseteq U
```

for some row permutation $`p`$, by pulling back along the composite. Conversely every such family closed under nonempty intersections gives an interval member. The lower copy guarantees coverage and separation, and the inclusions give the two surjections by matching rows. Two families represent the same member exactly when a row permutation carries one onto the other. More generally the class of $`S`$ is below the class of $`S'`$ exactly when some permutation carries $`S`$ into $`S'`$. This follows from the same bijection test. It is important here to allow *all* row permutations.

## A six-word example

Use row labels $`a,b,c,d,e`$, with respective binary weights $`1,2,4,8,16`$. Juxtaposition names a set of rows. Use

```math
B=\{b,ab,d,be,bce\},\qquad
 U=B\cup\{a,c,ac,acd\}.
```

Thus the lower masks in these labels are $`2,3,8,18,22`$, and the upper masks are $`1,2,3,4,5,8,13,18,22`$. The file `checks/intervals/certificate.json` stores the lower family with other row labels, as the masks $`1,2,6,10,26`$. They become $`B`$ by mapping the five rows in order to $`d,b,a,e,c`$.

In $`B`$ the five rows occur respectively in

```math
\{ab\},\quad \{b,ab,be,bce\},\quad \{bce\},\quad \{d\},\quad \{be,bce\}.
```

They are distinct and nonempty. Within $`B`$ the only nonempty intersection of incomparable members is $`b`$. Adding any singleton preserves closure. The sets $`ac\subset acd`$ meet $`ab`$ in $`a`$ and $`bce`$ in $`c`$. Their intersections with the other members of $`B`$ are empty or singletons already in $`B`$. These observations verify both endpoints and give all closure constraints.

**Unique placement.** Suppose $`pB\subseteq U`$. The triple $`p(bce)`$ contains the pair $`p(be)`$, and the singleton $`p(d)`$ is outside both that triple and the pair $`p(ab)`$.

* If the triple is $`acd`$, its only available internal pair is $`ac`$. The second pair must meet this pair at $`p(b)`$ and extend outside the triple. Only $`ab`$ does so. This leaves $`e`$ for $`p(d)`$, yet $`e`$ is unavailable as a singleton.
* If the triple is $`bce`$, its only available internal pair is $`be`$, and again the only possible second pair is $`ab`$. Their common row fixes $`b`$, so the pairs fix $`a,e`$, the triple fixes $`c`$, and the remaining row fixes $`d`$.

These are all triples in $`U`$. Thus $`p`$ is the identity. Every interval member now has a representative between $`B`$ and $`U`$ by literal inclusion. Every permutation carrying one such representative into another also carries $`B`$ into $`U`$, so it too is the identity. The interval order is inclusion and no representatives merge.

**Counting.** Either of $`ac,acd`$ forces both $`a,c`$ by the intersections above. Once both singletons are present either larger set can be chosen independently. The table lists all possibilities.

| Rank | Sets added to $`B`$, one choice per entry | Count |
|---|---|---:|
| 5 | $`\varnothing`$ | 1 |
| 6 | $`\{a\}`$ or $`\{c\}`$ | 2 |
| 7 | $`\{a,c\}`$ | 1 |
| 8 | $`\{a,c,ac\}`$ or $`\{a,c,acd\}`$ | 2 |
| 9 | $`\{a,c,ac,acd\}`$ | 1 |

A peak at or after rank 7 contradicts the decrease from 6 to 7. A peak at or before rank 7 contradicts the increase from 7 to 8. This proves the negative answer even for weak unimodality. $`\square`$

## As many peaks as one likes

Here is a general construction. It avoids having to search for each example. This part is not in Lean.

**Lemma.** Let $`A\subseteq Z`$ be intersection-closed families of subsets of a finite set $`V`$, both containing $`\varnothing`$. The inclusion poset of intersection-closed families between them occurs as a whole interval of PCode, with relative rank $`|S|-|A|`$ at $`S`$.

**Proof.** Adjoin three new rows $`K`$ to $`V`$. Number the rows of $`V\cup K`$ from 1 to $`m`$. For row $`i`$ introduce $`i+1`$ private new rows and form a pair of $`i`$ with each of them. Let $`G`$ consist of all these pairs together with all singletons on the enlarged row set. For each intermediate family $`S`$ set

```math
\widehat S=G\cup\{K\cup s:s\in S\}.
```

All rows are covered and separated. Intersections involving a singleton or pair are empty, a singleton, or the pair itself. Intersections of the enlarged sets correspond exactly to intersections in $`S`$, including the empty intersection result encoded by $`K`$. Thus closure under nonempty intersections is equivalent to the required closure of $`S`$.

The two-element members of both endpoints are exactly the same set of pairs. Any permutation taking $`\widehat A`$ into $`\widehat Z`$ permutes this set of pairs onto itself, by finiteness. In the resulting graph the private rows have degree one and the original numbered rows have distinct degrees greater than one. The permutation therefore fixes every numbered row, preserves $`G`$, and fixes each enlarged set individually. By the equal-word argument every interval member is represented between the displayed families, and any comparison between these representatives reduces to inclusion. Every intermediate family consists of $`G`$ and a selection of enlarged sets, giving precisely the desired poset. The rank formula follows by counting the added sets. $`\square`$

**Theorem.** Let $`P`$ be a finite poset with least element $`0`$ and a greatest lower bound $`x\wedge y`$ for each pair. The lattice of order ideals (downward-closed subsets, including the empty one) of $`P\setminus\{0\}`$ occurs as a PCode interval, with relative rank equal to ideal size.

**Proof.** On $`V=P\cup\{*\}`$ with a fresh point $`*`$, write $`D_x=\{y:y\le x\}`$ and $`F_x=D_x\cup\{*\}`$. Take

```math
A=\{\varnothing,D_0\}\cup\{F_x:x\in P\},\qquad
 Z=A\cup\{D_x:x\in P\}.
```

Two tagged sets intersect in $`F_{x\wedge y}`$. Intersecting two principal ideals or one with a tagged set gives $`D_{x\wedge y}`$. This proves endpoint closure. The optional sets are distinct and correspond to $`x\ne0`$. Choosing $`D_x`$ forces $`D_y=D_x\cap F_y`$ for every $`y\le x`$. Conversely downward closure suffices by the same intersection formulas. Apply the lemma. $`\square`$

**Corollary.** For every $`k\ge1`$ some interval has rank sequence equal to $`k`$ consecutive copies of the block $`(1,2,1)`$. For $`k\ge2`$ such an interval is not unimodal.

**Proof.** Above a least element take $`k`$ layers of two incomparable elements each, with a singleton layer between each successive pair of two-element layers. Every element of an earlier layer lies below every element of a later one. Comparable elements have the smaller as meet. Two incomparable elements have the preceding singleton as meet, using the least element for the first pair. Apply the theorem. After removing the least element, ideal sizes $`3j,3j+1,3j+2`$ for $`0\le j<k`$ consist of the first $`j`$ complete pair-and-singleton blocks followed by zero, one or two members of the next pair. This is forced by the layer order and gives respectively one, two and one choices. These sizes exhaust zero through $`3k-1`$, proving the assertion. $`\square`$

The six-word example has a single rank between its peaks. In the general construction two ranks lie between consecutive peaks.

The first block, $`(1,2,1)`$, is not new: it is visible in Figure 4.4 of the dissertation (printed p. 77), in the interval from $`\{1,\varnothing\}`$ to $`\{12,1,3,\varnothing\}`$.
