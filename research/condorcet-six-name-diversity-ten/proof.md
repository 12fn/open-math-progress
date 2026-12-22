# Six-name diversity on ten alternatives

Let $X$ be a finite set of names and $L(X)$ its strict rankings, written best first. For $D\subseteq L(X)$ let $D|_S$ be the **set** of rankings obtained by deleting all names outside $S$. A Condorcet domain (CD) has transitive strict majority on every odd list of voters from $D$, allowing repetitions. Write
```math
m_6(D)=\min_{S\subseteq X,\ |S|=6}\#(D|_S),\qquad
M_6(n)=\max_{\substack{|X|=n\\D\text{ a CD on }X}}m_6(D).
```
This is the minimum used for $(6,s)$-abundance in [Karpov, Markström, Riis and Zhou, Definition 1](https://arxiv.org/abs/2401.11912).

**Theorem.** $M_6(10)=39$. Up to relabeling, exactly one inclusion-maximal CD on ten names attains 39. It has 1,100 orders. Every CD attaining 39 on ten names has exactly four orders on each triple and has a unique inclusion-maximal CD extension on the same names. Moreover $M_6(n)\le38$ for $n\ge11$.

The equality alone follows from Sections 1–2 below and the [refereed nine-name bound](base/proof.md). Sections 3–4 give a direct ten-name upper proof and the classification. Section 5 deduces the cutoff.

## 1. Majority and the six choices

On a triple the two cyclic classes of orders are
```math
\{abc,bca,cab\},\qquad\{acb,cba,bac\}.
```
A CD must miss at least one word in each class. Three voters realizing a whole class would cause a strict cycle. Conversely, the majority tournament of an odd profile, if intransitive, has a directed triangle. If the triangle is $a>b>c>a$, the two strict majorities for its first two edges intersect, giving a voter with $abc$. The next two pairs of consecutive edges give $bca$ and $cab$. The reverse triangle gives the other class. This proves sufficiency as well.

For positive abundance we may pick an order in the domain and label the names $0,1,\ldots$ in that order. For each $`a<b<c`$ the word $abc$ occurs. Choose one missing word from each cyclic class. Their pair is one of the following rows. Positions are counted within the triple, with 1 best.

| Digit | Forbidden position | Excluded words |
|---:|---|---|
| 0 | $a$ second | $bac,cab$ |
| 1 | $a$ third | $bca,cba$ |
| 2 | $b$ first | $bac,bca$ |
| 3 | $b$ third | $acb,cab$ |
| 4 | $c$ first | $cab,cba$ |
| 5 | $c$ second | $acb,bca$ |

Call the simultaneous choice $f$. Write $B_S(f)$ for all orders of $S$ satisfying the rules on triples in $S$, and $B(f)=B_X(f)$. Then
```math
D\subseteq B(f),\qquad D|_S\subseteq B(f)|_S\subseteq B_S(f).
```
Every $B(f)$ is a CD by the triple criterion. The last inclusion may be strict.

Encode $f$ by visiting the largest triple entry $c$ in increasing order, then $`b<c`$ in increasing order, then $`a<b`$ in increasing order. Thus the word starts with the rules on $012,013,023,123,014,\ldots$. Deleting names preserves the induced triple order and the roles $a,b,c$.

## 2. The witness and the short optimality proof

On $`X=\{0,\ldots,9\}`$ take $F$ to be the following word, also in [rules.txt](cert/rules.txt).

```text
112212233312233333331113334434443411113334434443414444441113334444444414444114444112144444444144411114111114111211412222
```

Take $W=B(F)$. The [full list](cert/orders.txt) is also checkable without this description. A [smaller sublist](cert/core.txt) gives another witness $C$. The following finite checks give the projection counts, with columns indexed by the exact number of distinct orders on a six-set.

| CD | Size | 39 | 40 | 41 | 42 | 43 | 44 | 45 |
|---|---:|---:|---:|---:|---:|---:|---:|---:|
| $W$ | 1,100 | 32 | 18 | 24 | 99 | 24 | 12 | 1 |
| $C$ | 140 | 91 | 57 | 40 | 13 | 9 | 0 | 0 |

[check_lower.py](check_lower.py) checks that each list has the stated number of distinct permutations and that $C\subset W$. For any triple or six-set it sorts the selected names by their positions in each ranking and inserts the resulting words into a set. It checks both forbidden cycles on all 120 triples and exactly four words per triple. It checks the displayed counts over all $\binom{10}6=210$ choices. Separately [verify.cpp](verify.cpp) enumerates all $10!$ words in lexicographic order and compares the list passing $F$ line by line with the supplied $W$. Thus $m_6(W)=m_6(C)=39$.

Restriction to any nine names preserves the triple criterion. Every six-set inside the nine has exactly the same projection as before restriction. Therefore any ten-name CD with minimum at least 40 would contradict $M_6(9)=39$. This already proves the requested value. The remainder provides a self-contained search reaching the same bound and proving the stronger statements.

## 3. Certified ten-name upper bound

Define the local relation
```math
R_n = \{ f:\ \#B_S(f)\ge39\ \text{for every six-set }S\},
```
using all six digits of §1 on each of the $\binom n3$ triples. These are labeled assignments. A single normalized domain might a priori allow many choices of $f$.

**Finite lemma 1.** There are 175,160 rows in $R_6$ and 13,704 in $R_{10}$. Every row in $R_{10}$ has minimum local score $`\min_S\#B_S(f)=39`$.

Here is the exhaustive replay in [enumerate.cpp](enumerate.cpp).

1. List all $6!$ permutations of the rank vector on six labels, with 0 best. For a triple and a distinguished label $x$, its zero-based position is the number of other triple entries with smaller rank than $x$. A rule specifies a role and a forbidden position different from that role's identity position. Traversing role and forbidden position in increasing order, skipping equal indices, gives digits 0 through 5. Record the allowed permutations as a 720-bit mask $A_{td}$ for each triple $t$ and digit $d$.
2. At each partial assignment, the live mask $P$ is the intersection of the chosen masks. It starts full. A pending triple has children $P_d=P\cap A_{td}$. Reject a child with fewer than 39 bits, since subsequent intersections cannot restore any bit. The program chooses a pending triple minimizing $\sum_d\max(0,|P_d|-38)$. If zero, all children for that triple fail. Otherwise visit every viable digit. The pending mask loses exactly that triple for the recursive call. A stale character in a pending position has no effect and the position is overwritten before a leaf. Inductively the leaves are exactly $R_6$, with score equal to the final population count. The program sorts the scored words and checks them against the [base certificate](base/cert/six.txt).
3. Insert these words into a prefix tree with the score at depth 20. For a node store the six-bit set of outgoing digits and their destination nodes. Start a pointer at the root for every six-set of ten labels. Traverse the 120 global triples in the encoding order. Each triple lies in $\binom73=35$ six-sets. Intersect the available-digit masks of their 35 pointers. Try precisely these common digits, advancing just those pointers. The program reads all destinations from the saved parent pointers and restores those pointers on return. An early exit on an empty intersection takes place before changing any pointer.
4. By induction each pointer reads precisely the prefix assigned on its six-set. The triple ordering observation of §1 gives the local word order. Every omitted digit has no completion on at least one six-set. Conversely every assignment in $R_{10}$ survives all transitions. A depth-120 leaf puts every pointer at depth 20. The checker takes the minimum of the 210 scores, requires it to equal 39, and emits the word.

The emitted list must agree byte for byte with [systems.txt](cert/systems.txt). Thus the finite lemma is checked by reconstruction, without trusting the list to be complete. If $D$ were $(6,40)$-abundant, its $f$ from §1 would be in this list with minimum local score at least 40. This is impossible.

### Second replay

The `cross` mode of [check.sh](check.sh) runs [the base checker](base/check_upper.cpp) unchanged. This independently rebuilds the six-point relation from forbidden three-letter words and verifies all the base counts through nine. It also supplies an independent check of the premise used in §2.

For a second construction of $R_{10}$, the script uses the functions of [base/search.cpp](base/search.cpp) with [a new driver](join_main.cpp). For $n>6$, membership in $R_n$ is equivalent to membership of every one-name deletion in $R_{n-1}$, since every six-set occurs in some deletion. Fix the deletion of the new greatest name. In each other deletion the rules on the remaining old names are now the initial segment of its word. An index of the preceding relation gives the possible suffixes after that prefix. On a triple involving the new name, advance only the deletions that contain this triple, requiring the digit to be available for all of them. This visits exactly the consistent extensions by the same prefix invariant as above, now on deletions. The counts from six through ten are
```math
175160,\quad 1220538,\quad 4216401,\quad 40016,\quad 13704.
```
The sorted final list agrees byte for byte. All intermediate relations of this second construction stay in memory.

## 4. Resolving the local relaxation

**Finite lemma 2.** Each of the 13,704 words has one of the following certificates.

* For 1,100 words, a permutation carries the rules to $F$.
* For 12,604 words, a six-set $S$ and a name $z\notin S$ satisfy
```math
\#\big(B_{S\cup\{z\}}(f)|_S\big)=38.
```

The file [extensions.txt](cert/extensions.txt) has one line per line of [systems.txt](cert/systems.txt), in order. Here is the full verification procedure, implemented in [verify.cpp](verify.cpp).

* A plus sign is followed by a permutation $p$ of the ten labels. It maps label $i$ in this row to the $i$-th symbol of $p$ (indexed from zero) in $F$. For every triple, transport the distinguished name along this bijection and leave its forbidden position unchanged. The checker compares both fields to the rule of $F$ on the image triple. Internally a triple is keyed by the sum of the three distinct powers of two of its names.
* A minus sign is followed by the six labels of $S$ and then $z$. The checker requires seven distinct labels and examines all $7!$ permutations from sorted order by lexicographic succession. It filters by every rule on these names. For each rule $x$ forbidden at position $j$ among $x,y,z'$, the rejected case is $1+[y\text{ before }x]+[z'\text{ before }x]=j$. Delete $z$ from each passing word and form the set of distinct results. The checker requires exactly 38.
* The two files must end together, with the indicated counts. The checker also verifies that $F$ forbids first place on 60 triples and third on 60, and checks $W$ as described in §2.

For example, the first word in [systems.txt](cert/systems.txt) has certificate `-0123894`. The six names $012389$ allow 40 orders by themselves. Two of them, $830192$ and $830129$, cannot accommodate 4. In both, $8$ is before $3$ before $0$. The rule on $048$ forbids $8$ first, forcing $4$ before $8$. But that puts $3$ last on $348$, also forbidden. The seven-name test confirms that the other 38 orders all extend to this seven-set.

For a $(6,39)$-abundant $D$ with compatible $f$, one has $`D|_S\subseteq B_{S\cup\{z\}}(f)|_S`$ in each minus case. This excludes that case. In a plus case $B(f)$ is exactly a relabeling of $W$, so the case is genuine. It follows that **every** simultaneous rule choice for an optimum has 60 first-place bans and 60 last-place bans and realizes a full domain isomorphic to $W$.

### Uniqueness and triple projections

Suppose an optimum lacked a third word on a triple, in addition to the two chosen exclusions. Keep fixed the excluded word of the opposite cyclic class and replace the other exclusion with this third missing word. This gives another permissible choice in the table of §1. The two rules exclude a common word, so they must forbid **different positions**. Indeed, two different names cannot occupy the same position in the common word, and the same name and position would give identical exclusions. Changing just this rule therefore alters the counts by forbidden position, contradicting finite lemma 2. Since no CD can have more than four orders on a triple, there are exactly four.

Consequently the missing pair on each triple is unique. Every CD containing the optimum has to miss the same two words there by the triple test. Such an extension is contained in $`B(f)`$, which is itself a CD containing the optimum. Thus this is the unique largest extension even with labels fixed. In particular there is just one maximal optimum up to relabeling, $`W`$. This proves a maximum size of 1,100 **among $(6,39)$-abundant CDs on ten names**.

### How the certificates were found

[classify.py](classify.py) constructs $B(f)$ for the first remaining word by successively inserting each new greatest label in every slot and checking the newly applicable rules. Every valid ranking is generated once by uniqueness of deletion and insertion. Relabel a ranking $p\in B(f)$ to the identity and transport all bans, obtaining another normalized word. This yields exactly the normalized relabelings of $f$, because any relabeling that admits the identity takes some ranking of $B(f)$ to it. The program checks that each resulting group contains the representative and is entirely among the remaining words, removes the group and continues. It uses no reversal equivalence. The [full census](logs/classes.txt) is summarized here.

| Normalized words in one class | Orders in $B(f)$ | Actual $m_6(B(f))$ | Number of classes |
|---:|---:|---:|---:|
| 548 | 1,096 | 38 | 5 |
| 1,096 | 1,096 | 38 | 9 |
| 1,100 | 1,100 | 39 | 1 |

For the losing representatives, $S=012389$ works with $z=4$ or $7$. Transporting the obstruction along each relabeling gives the minus lines. The plus lines use the inverse of each relabeling from $F$. Finite lemma 2 needs only the resulting certificates and their direct verifier. Neither a correct symmetry reduction nor this census is needed to establish the uniqueness claim.

[regenerate.py](regenerate.py) also finds the first system in list order whose actual minimum reaches 39. To form the small witness it greedily picks a ranking contributing a new projection on as many still-deficient six-sets as possible, breaking ties by list order. After reaching the threshold it tries deleting each selected ranking once, keeping a deletion exactly when the threshold survives. The only purpose is to reduce the work of verifying existence.

## 5. The cutoff at eleven

Suppose an eleven-name CD had minimum at least 39. Normalize once and choose its triple rules once. Each ten-name deletion would be $(6,39)$-abundant and would admit the inherited rules. The rank order of the remaining labels still gives an identity ranking. Thus exactly 60 triples per deletion forbid first place. If there are $q$ such triples globally, counting pairs consisting of such a triple and a deletion retaining it gives
```math
(11-3)q=11\cdot60=660.
```
The left side is divisible by 8 and the right side is not. This excludes 39 on eleven names and hence by restriction on every larger set. Conversely $W$ supplies threshold 39 on each ground-set size from six to ten by restriction.

## 6. Formal scope and reproducibility

Run `bash check.sh` from this directory to reproduce the two finite lemmas and the two witnesses, including the regeneration comparisons. Use `bash check.sh all` to add the second upper replay and Lean. The [main log](logs/replay.txt) records the combined run.

The new Lean proofs use the [base conventions](base/lean/faithfulness.md). Ranks are functions on natural names, smaller values better. Validity is injectivity on the ground set. Projection equality means equality of comparison matrices. Richness means existence of 39 entries with pairwise distinct such matrices. The majority property quantifies over lists of arbitrary odd length with repetitions.

[encode.py](lean/encode.py) packs each ranking's zero-based positions into four-bit digits, label 0 in the low digit. For each six-set it supplies 39 indices from the small domain ordered by the binary encodings of their projected comparison matrices. [Ten.lean](lean/Ten.lean) proves validity, absence of cyclic triples and these strictly increasing projection tests for the small witness by kernel reduction. [Blocks.lean](lean/Blocks.lean) combines the computations in blocks of 15 six-sets with the exact list required by the base [lower theorem](base/lean/Lower.lean). The full domain starts with the small witness and appends the remaining rankings. The kernel checks validity and the triple test on the full domain as well, splitting the latter by the first name. Abundance passes by inclusion. No correctness premise on the data generator is needed for either existence theorem.

The formal conclusions `exactTen` and `fromNine` take respectively `EmptyTable 10 40` and `EmptyTable 9 40` as explicit premises. By the [base finite reduction](base/lean/Finite.lean) these assert precisely that every normalized rule choice has a six-set admitting fewer than 40 permutations. Section 3 supplies both statements externally. The finite exhaustive search, the exact histograms, the classification and the eleven-name argument are outside the kernel. No condition on maximality of projected domains is used.

