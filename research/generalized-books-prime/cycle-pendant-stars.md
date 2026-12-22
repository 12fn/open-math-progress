# Remark: cycle pendant stars

This is a remark, not a separate result. It is a corollary of a theorem of Robertson and Small from 2009, and almost all cases follow from older work in more than one way. We write it down because we found the full statement nowhere in one place.

**The graphs.** Take a cycle with n ≥ 3 vertices. Join each cycle vertex to the centre of its own star with m ≥ 0 leaves. This *cycle pendant star* has n(m + 2) vertices. A graph with N vertices is *prime* if the numbers 1, …, N can be put on its vertices so that neighbours have no common factor.

**Statement.** Every cycle pendant star is prime.

**The source.** Diefenderfer, Ernst, Hastings, Heath, Prawzinsky, Preston, Rushall, White and Whittemore, [Involve 9 (2016), 667–688](https://doi.org/10.2140/involve.2016.9.667), prove this for 0 ≤ m ≤ 8 (Theorem 2.1, p. 670). They credit m = 0, 1, 2 to Seoud and Youssef. On p. 676 they write:

> Consistent with Seoud and Youssef’s conjecture, we expect that all cycle pendant stars are prime.

[Slides of the same group](https://speakerdeck.com/dcernst/prime-vertex-labelings-of-graphs?slide=24) from December 2014 state the case m = 9 as well, and the general statement as a conjecture.

## An example

n = 3 and m = 4, with the labels 1 to 18:

| Cycle vertex | Star centre | Leaves of this star |
|---:|---:|---|
| 7 | 3 | 4, 10, 14, 16 |
| 9 | 1 | 6, 12, 15, 18 |
| 11 | 5 | 2, 8, 13, 17 |

The numbers 7, 9, 11 are pairwise coprime. In each row the centre is coprime to all other numbers of that row.

## Proof

**The theorem used.** Leanne Robertson and Ben Small, [*On Newman's conjecture and prime trees*](https://math.colgate.edu/~integers/j10/j10.pdf#page=3), Integers 9 (2009), 117–128, Theorem 3, p. 119:

> Let n be a positive integer, $`O=\{1+2t\mid 0\le t\le n-1\}`$ be the set of the first n positive odd integers, and $`S=\{a+tb\mid 0\le t\le n-1\}`$. Then there is a coprime mapping $`h:O\to S`$ if and only if every common odd prime divisor of a and b is greater than 2n − 1.

A *coprime mapping* is a bijection for which each number is coprime to its image. The word *odd* matters: S may consist of even numbers. The theorem rests on the theorem of Pomerance and Selfridge (Mathematika 27 (1980), 69–83), which proved a conjecture of D. J. Newman.

**Small m.** For m = 0 put 2i − 1 on the i-th cycle vertex and 2i on its neighbour. For m = 1 put 3i − 2 on the i-th cycle vertex, 3i − 1 on its star centre and 3i on the leaf (i = 1, …, n). Next to each other on the cycle are odd numbers with difference 2, or numbers with difference 3 that are not divisible by 3. The edge that closes the cycle contains the label 1. All other neighbours are consecutive numbers.

**m ≥ 2.** Put the odd numbers $`O=\{1,3,\dots,2n-1\}`$ on the star centres. The other labels come in blocks of n numbers:

| Block | Use | a | b | Common odd primes of a and b |
|---|---|---:|---:|---|
| 2n + 1, 2n + 3, …, 4n − 1 | cycle | 2n + 1 | 2 | none |
| 2, 4, …, 2n | leaves | 2 | 2 | none |
| 2n + 2, 2n + 4, …, 4n | leaves | 2n + 2 | 2 | none |
| jn + 1, …, (j + 1)n for 4 ≤ j ≤ m + 1 | leaves | jn + 1 | 1 | none |

Together with O these blocks contain each number from 1 to (m + 2)n once, and there are 2 + (m − 2) = m blocks of leaves.

*Cycle.* Number the cycle block $`y_1<y_2<\dots<y_n`$. Go around the cycle in the order $`y_1,y_3,y_5,\dots`$ through all odd places and then back through the even places, …, $`y_4,y_2`$. Neighbours differ by 4 inside the two runs, and by 2 at the turn and at the closing edge. Two odd numbers with difference 2 or 4 are coprime.

*Centres.* By the theorem there is a coprime mapping from O to the cycle block. It says which centre belongs to which cycle vertex.

*Leaves.* For each block of leaves there is a coprime mapping from O to that block. It gives each centre one leaf from the block. These mappings do not depend on each other.

So all n + n + nm edges join coprime labels. ∎

The proof uses nothing about the cycle except one fact: its vertices can carry 2n + 1, 2n + 3, …, 4n − 1 with coprime neighbours. The same holds for any other graph on n vertices with this property, if m ≥ 2.

## How much was known

**1. This is the scheme of Robertson and Small.** In their proof that banana trees are prime (Theorem 9, pp. 125–126) they put the same kinds of blocks on the centres, on the next level and on two layers of leaves, and Lemma 10 adds more leaves. What is added here is only the order around the cycle. That zigzag order is also known. Zhang and Li use it for cycles in [arXiv:2612.00979](https://arxiv.org/abs/2612.00979), proof of Corollary 6.6.

**2. Their labeling of palm trees already covers nearly all cases.** A *palm tree* is the same graph with a path instead of the cycle. So a cycle pendant star is a palm tree with one more edge. In Theorem 4 (p. 120) they put 1, …, n on the star centres, n + 1, …, 2n on the path in this order, and match every block of n consecutive numbers to the centres by the theorem of Pomerance and Selfridge. In place of the second block one can put the block jn + 1, …, (j + 1)n on the path, for any j from 1 to m + 1. Then only the closing edge has to be checked. Its ends are jn + 1 and (j + 1)n, and

```math
\gcd(jn+1,(j+1)n)=\gcd(jn+1,\,j+1)=\gcd(n-1,\,j+1).
```

The first step holds because jn + 1 is coprime to n, the second because jn + 1 = (j + 1)n − (n − 1). So the graph is prime as soon as one of the numbers 2, …, m + 2 is coprime to n − 1. This gives

- **every even n and every m,** with their labeling unchanged (j = 1);
- every odd n if m + 2 is at least the smallest prime q that does not divide n − 1.

If m ≥ 9 and this fails, then q ≥ 13, so n − 1 is divisible by 2·3·5·7·11 = 2310. The first pairs left out are n = 2311 with m = 9 and m = 10. For m ≤ 8 there is Theorem 2.1 of the source paper.

**3. All large cases follow from Haxell, Pikhurko and Taraz.** Theorem 4 of [*Primality of trees*](https://doi.org/10.4310/JOC.2011.v2.n4.a1) (2011, p. 484) says that for all large N the smallest number of edges of a connected graph with N vertices that is not prime is 2⌈N/2⌉ + 1. A cycle pendant star has as many edges as vertices, which is fewer. So all of them with n(m + 2) large enough are prime, and so is every large connected graph with exactly one cycle. They give the proof as a sketch and no bound.

By point 3 only finitely many pairs (n, m) were left, and by point 2 those with m ≥ 9 all have n ≡ 1 modulo 2310. So the proof above adds only these leftover cases, and one short argument for all n and m. We claim no more.

**What it does not say.** It does not decide the conjecture of Seoud and Youssef for all graphs with one cycle, and it does not decide whether the authors' own block method works up to m = 15 (p. 687 of the source).

## Checking status

Hand proof from the cited theorem. The construction for m ≥ 2 was written by one AI agent (OpenAI's GPT-6.3 Astra) and checked by one separate AI referee (Anthropic's Claude), who found no error and supplied the labelings for m = 0 and 1. The points 2 and 3 of the last section were deduced by the prior-work audit (Claude) and checked again for this page (Claude). A second AI referee (Claude) then checked them and the text, with its own program. No Lean, no peer review. GitHub was only searched, not read. We did not check the proof of Pomerance and Selfridge or the sketch of Haxell, Pikhurko and Taraz.

Programs: [verify.py](verify.py) and [audit/stars.py](audit/stars.py) build 189 and 892 complete labelings with the construction above, and [palm.py](palm.py) builds 461 with the palm-tree labeling.
