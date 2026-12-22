# Two symbol lengths can be strictly suboptimal

> Checked by two AI referees, see [audit-opus/AUDIT.md](audit-opus/AUDIT.md) for the first report. No human review. An HHT is a Hamming–Huffman tree.

## Theorem

Let $`h\ge7`$ be **any integer**, $`M=2^{h-1}`$, and $`N=M+h`$. Give each of the $`N`$ symbols probability $`1/N`$. Write $`L`$ for the sum of the symbol lengths, so the expected length is $`L/N`$.

1. The minimum $`L`$ with at most two distinct symbol lengths is $`hN+4h`$.
2. There is an HHT with symbol counts $`(M-h,1,2h-1)`$ at levels $`(h,h+1,h+2)`$ and $`L=hN+4h-1`$.

Thus every unrestricted optimum uses at least three symbol lengths. An optimum exists because the feasible totals form a nonempty set of natural numbers. The exact unrestricted minimum and the least alphabet size with a separation are the subject of [refinements.md](refinements.md), which has a weaker status.

## Codes and trees

Use the definitions in [Lin, Oliveira, Pinto, Sampaio Jr. and Szwarcfiter, §§2 and 5](https://www.numdam.org/item/10.1051/ro/2022066.pdf#page=3). For binary strings $`x,y`$ let $`D(x,y)`$ count differences in the first $`\min(|x|,|y|)`$ places. The exact feasibility condition for a finite nonempty set of symbol strings is

```math
 D(x,y)\ge 2\quad\text{for distinct }x,y.
```

Indeed, contract any sibling pairs of error leaves as in the paper. This preserves symbol strings. In a strict HHT, if $`|x|\le|y|`$, the prefix of $`y`$ at level $`|x|`$ cannot be $`x`$ or a one-bit neighbor of $`x`$. The former violates the leaf condition or distinctness, and the latter node would have to be an error leaf. Conversely, form the trie of the symbol strings and add any missing child of each internal node as an error leaf. The inequality ensures prefix freedom. Every existing node at distance one from a symbol at the same depth must be among those added error leaves, since it cannot be a prefix of a symbol. Every other node lies on a path to a symbol. This is a strict HHT. With more than one symbol the empty string is impossible.

The added leaves are labelled as error leaves even when no symbol at their own level is at distance one, as in the paper's Figure 2(b). The 2020 poster words its definition differently: it asks that all one-bit changes of each codeword be leaves themselves. Taken literally, this would force distance at least three between codewords of different lengths. It would exclude the poster's own Figure 1(b), its stated cost 3.8 for five symbols, and its two-level algorithm. We therefore use the 2022 definition throughout.

## Constructions

At length $`h`$ take the odd-weight words except for the set $`U`$ of $`h`$ unit vectors. There are $`M-h`$ such short words, since flipping the first bit interchanges the parity classes. Let $`z=0^h`$. All short words differ from one another and from each unit vector in at least two places, and from $`z`$ in at least three.

For the two-length code add $`v00,v11`$ for each $`v\in U`$. Words under a common prefix differ in two places, and distinct unit vectors already differ in two. This gives $`2h`$ long symbols and total $`hN+4h`$.

For the three-length code pick $`u\in U`$ and replace $`u00,u11`$ by $`u0,z10`$. The word $`u0`$ differs in at least two of its first $`h`$ places from all retained words. Against $`z10`$ it differs once within those places and once at the next bit. The word $`z10`$ differs from each retained long word once in the prefix and once in the suffix. Thus feasibility is preserved, and exactly one bit is saved. Complementing the first $`h`$ bits gives the all-ones center, with even short words when $`h`$ is odd.

## A counting lemma

In the binary cube of dimension $`n`$, the union of radius-one **closed** balls about $`m\ge1`$ distinct vertices has size at least

```math
 f(n,m)=nm+1-\binom m2.
```

Here is a direct induction on $`n`$. For $`n=0`$ there is just one vertex. Split the cube on one coordinate. If all centers are on one side, their balls cover at least $`f(n-1,m)`$ vertices there, and their copies across the split cover $`m`$ more. If the sides have $`p,q\ge1`$ centers respectively, count just the balls inside each side. The lower bound is sufficient because

```math
 f(n-1,p)+f(n-1,q)-f(n,p+q)=(p-1)(q-1)\ge0.
```

We need no exact isoperimetric formula.

## Counting the usable prefixes

Suppose the symbol depths are $`s`$ and $`s+d`$, with $`s,d\ge1`$, and the counts are $`a,b`$, where $`a+b=N`$. Pair the words of length $`s`$ as $`0x,1x`$, indexed by the rows $`x\in Q_{s-1}`$. At most one short word lies in each row. Its entire row is forbidden for prefixes of long words. Write

```math
 k=2^{s-1}-a
```

for the number of rows without a short word. Call a row double if **both** its words occur as prefixes, of length $`s`$, of long words. Let $`r`$ be the number of double rows. Then

```math
 0\le r\le k,\qquad b\le (k+r)2^{d-1}. \qquad(1)
```

Indeed there are at most $`k+r`$ used prefixes and, under each, at most one long word for each choice of the next $`d-1`$ bits, since the final bit alone cannot distinguish symbols.

A double row forces its whole closed ball to be free of short words. If a neighboring row contained a short word, the used prefix with the same first bit would be at distance one from it. Thus for any $`1\le m\le r`$ the counting lemma gives

```math
 k\ge (s-1)m+1-\binom m2. \qquad(2)
```

These inequalities are necessary regardless of the parities of the competing code.

## Lower bound for all depths

We have $`M\ge7h`$ by induction from $`h=7`$, since $`M`$ doubles at each step. One depth $`l`$ can hold at most $`2^{l-1}`$ words by pairing. Hence a one-depth code costs at least $`(h+1)N\ge hN+4h`$, as does any code with $`s>h`$.

**Case $`s=h`$.** Now $`b=h+k`$. We need $`db\ge4h`$.

* For $`d=1`$, (1) gives $`r\ge h`$. Apply (2) with $`m=h`$ to get $`k\ge1+h(h-1)/2\ge3h`$, as required.
* For $`d\ge2`$ and $`k\ge h`$, we already have $`b\ge2h`$.
* For $`d\ge2`$ and $`k<h`$, (2) with $`m=1`$ rules out even one double row. Thus $`h+k\le 2^{d-1}k`$. This excludes $`d=2`$. For $`d=3`$ it gives $`3k\ge h`$, hence $`3b\ge4h`$. For $`d\ge4`$, use $`b\ge h`$.

**Case $`s=h-j`$ for $`j\ge1`$.** We have $`a\le M/2^j`$ and $`b\le 2^d k`$ by (1). If $`d\le j`$ this would give $`a+b\le a+2^j k=M-(2^j-1)a\le M`$, impossible. Write $`d=j+t`$ with $`t\ge1`$. The excess over $`hN`$ is $`tN-(j+t)a`$.

* If $`t=1`$, then $`N-a\le2^{j+1}(M/2^j-a)`$, so $`(2^{j+1}-1)a\le M-h`$. Since $`3(j+1)\le2(2^{j+1}-1)`$, the excess is at least $`N-2(M-h)/3=(M+5h)/3\ge4h`$.
* If $`t\ge2`$, the excess is at least $`2N-(j+2)a\ge 2N-3M/2=M/2+2h\ge4h`$, using $`2(j+2)\le3\cdot 2^j`$.

Both elementary inequalities in $`j`$ hold with equality at one, and the right sides increase by at least the increment on the left at each step. This completes the lower bound.

For $`h=7`$ the two profiles have counts $`(57,0,14)`$ and $`(57,1,13)`$, with totals $`525`$ and $`524`$. The difference of $`1/71`$ in expected length compares the two-length optimum to this specific witness. The loss against an unrestricted optimum is **at least** that much.
