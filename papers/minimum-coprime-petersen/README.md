# Minimum coprime labelings of generalized Petersen graphs

## In short

Take a network of points joined by links. Write a different positive whole number on every point, such that **joined points never share a factor** greater than 1. How small can the largest number be?

![Two networks with their numbers](figure.svg)

**The left network** has 6 points: two triangles, joined corner to corner. The numbers 1 to 6 are not enough. Two even numbers share the factor 2, so they cannot be joined, and each triangle has room for only one of them. So at most two of the six numbers are even, at least four are odd, and the fourth odd number is 7. The picture shows that 7 is enough. The program [check/example.py](check/example.py) confirms this by trying all possibilities.

The networks here are the **generalized Petersen graphs** GP(n, s). Put n points on an outer ring and join neighbours. Put n points on an inner ring and join points that are s steps apart. Then join each outer point to its inner partner. On the left is GP(3, 1), on the right GP(9, 3).

In 2021 John Asplund and N. Bradley Fox conjectured formulas for the smallest possible largest number in several such families.

- **Settled here by hand:** their Conjecture 12, for the networks GP(3k, k). The smallest largest number is 7k if k is odd and 7k + 1 if k is even. That it cannot be smaller was known. New, as far as we found, are numberings that reach this for every k. They come from one table with 30 rows, and you can check it with pencil and paper.
- **Settled here with a computer-checked certificate:** their Conjecture 8 for GP(n, 1) and Conjecture 11 for GP(n, 3), for every odd n. **Much of this was known.** Conjecture 8 was already reported for all odd n below 2.468 billion. For very large n both can be derived from work of Haxell, Pikhurko and Taraz on prime labelings. We close the gap with an explicit argument that covers every n.
- **Also:** the steps 5 and 7, and a part of their Conjecture 15 on stacked prisms.
- **Status:** Conjecture 12 is proved by hand. The other results are computer-assisted. One AI referee checked the proof notes, with separate programs, and found no mathematical error. The paper in this repository was written after that. A second AI referee read it, again with separate programs, and found no error in the theorems or in their proofs. Nothing is checked in Lean, nothing is peer reviewed, and no human expert has reviewed it.

## What is proved

Write $`\mathrm{pr}(G)`$ for the smallest possible largest number.

**1. Conjecture 12, by hand.** For every k ≥ 2,

```math
\mathrm{pr}(GP(3k,k))=\begin{cases}7k & k\text{ odd}\\ 7k+1 & k\text{ even}\end{cases}
```

**2. Conjectures 8 and 11, and even n.** For s = 1 and all n ≥ 3, and for s = 3 and all n ≥ 7,

```math
\mathrm{pr}(GP(n,s))=\begin{cases}2n & n\text{ even}\\ 2n+s & n\text{ odd}\end{cases}
```

By exchanging the two rings this also gives GP(3k−1, k) and GP(3k+1, k) for all k ≥ 3: the value is 2n for odd k and 2n + 3 for even k.

**3. The steps 5 and 7.** The same formula holds for s = 5, n ≥ 11 and for s = 7, n ≥ 15, with two exceptions: 35 for GP(15, 7) and 39 for GP(17, 7).

**4. Stacked prisms.** Stack h rings of w points and join equal places in neighbouring rings. Conjecture 15 says that the smallest largest number is $`(w+1)h-1`$ for every odd w. This holds for w = 7, 9, 11 and all h, and for h = 2 and all odd w. Asplund and Fox had w = 3 and w = 5.

## Why it is true

**Not smaller.** Even numbers cannot be joined. So count how many points can be chosen with no two of them joined. All other points need odd numbers, and this forces a large odd number.

**GP(3k, k).** Cut the network into k columns of six points and give column t six of the numbers 7t + 1 to 7t + 7 in a suitable order. (If k is even, the last column also uses 7t + 8.) All joined numbers, except on three links, then differ by at most 10. A common factor of two numbers divides their difference, so only the primes 2, 3, 5 and 7 can cause trouble. These repeat after 2·3·5·7 = 210 = 7·30, that is, after 30 columns. So 30 columns are enough to check, and the three remaining links lead to the numbers 1, 2 and 3.

**GP(n, s) with a fixed odd s.** A repeating table cannot work here, and the paper shows why. We fix only the even numbers by a pattern with period 210. The pattern takes care of the primes up to 7. The odd numbers are then placed by a matching: for each kind of place, a list of numbers has to be assigned to the same number of places without a common prime factor of 11 or more. If there are at least 512 of them, an elementary counting argument shows that this is possible. For fewer, a program finds the assignment in every case.

## Guide

| Path | Contents |
|---|---|
| [paper/paper.pdf](paper/paper.pdf) | The draft paper, 15 pages. **Start here.** Section 2 is the complete proof of Conjecture 12, with the table |
| [check/columns.txt](check/columns.txt), [check/conjecture12.py](check/conjecture12.py) | The 30 rows, and the check of result 1 |
| [check/strides.py](check/strides.py), `check/stride1.json`, `stride3.json`, `stride5.json`, `stride7.json` | The certificates for results 2 and 3, and the program that checks them |
| [check/lemma.py](check/lemma.py) | The inequalities in the matching lemma, with exact fractions |
| [check/independence.py](check/independence.py), [check/labelings.py](check/labelings.py) | Lower bounds for small n at the steps 5 and 7. The two exceptional numberings, read from the paper |
| [check/stacked.py](check/stacked.py), `check/seven.txt`, `nine.txt`, `eleven.txt` | The certificates for result 4, and the program that checks them |
| [check/direct.py](check/direct.py), [check/example.py](check/example.py) | Whole networks tested link by link. The small examples |
| [check/referee/](check/referee/) | The AI referee's own programs. Only comments, file names and the choice of cases were adapted |
| [check/search/](check/search/) | The searches that found the certificates. The proofs do not need them |

**What you have to trust.** For Conjecture 12, no program. For results 2 and 3, the hand proofs in the paper and the short program `strides.py`, which only computes greatest common divisors and compares whole numbers, together with `lemma.py` and, for result 3, `independence.py`. For result 4, a short argument in the paper and `stacked.py`. How the certificates were found does not matter.

## Check it yourself

```sh
sh check/run.sh         # about 10 seconds on one core, should end with ALL CHECKS PASS
sh check/run.sh all     # also the long tests and the searches, about 5 minutes
cd paper && tectonic -X compile paper.tex
```

This needs Python 3.10 or later and a C++17 compiler, and no packages. The script compares the output with the saved `.log` files.

## Credit and prior work

- **The conjectures:** J. Asplund and N. B. Fox, "Minimum coprime labelings of generalized Petersen and prism graphs", [Journal of Integer Sequences 24 (2021), Article 21.3.5](https://cs.uwaterloo.ca/journals/JIS/VOL24/Fox/fox11.html), [arXiv:1908.06051](https://arxiv.org/abs/1908.06051). They also have the lower bounds, all of GP(n, 2) and with it GP(6, 2), GP(7, 3), GP(11, 5) and GP(15, 7), many cases of Conjecture 8, and the stacked prisms with w = 3 and 5.
- **Conjecture 8 for n below 2.468·10⁹:** reported by Asplund and Fox, who combine their Theorem 7 with a computation of S. A. Schluchter, J. Z. Schroeder, K. Cokus, R. Ellingson, H. Harris, E. Rarity and T. Wilson, [Involve 10 (2017), 109–124](https://msp.org/involve/2017/10-1/p08.xhtml). The same computation gives GP(n, 1) for all even n up to this bound.
- **Large n:** P. Haxell, O. Pikhurko and A. Taraz, "Primality of trees", Journal of Combinatorics 2 (2011), 481–500. Their Theorem 2 and Corollary 3 give the value 2n for every fixed odd s and all sufficiently large even n. For large odd n the bound 2n + s can be derived from their Lemmas 6 and 7. We found this derivation in our audit of prior work and found nobody who states it. The paper has an outline. No usable starting point for "large" comes out of it.
- **Independence numbers, which give the lower bounds:** J. Fox, R. Gera and P. Stănică (Ars Combinatoria 103, 2012) and N. Besharati, J. B. Ebrahimi and A. Azadi ([arXiv:1008.2583](https://arxiv.org/abs/1008.2583)) for GP(3k, k). L.-C. Xu, Y.-S. Yang, Z.-Q. Xia and J.-X. Tian ([ISORA 2009](https://www.aporc.org/LNOR/10/ISORA2009F06.pdf)) for the steps 3 and 5.
- **Even n:** K. M. M. Haque, X. Lin, Y. Yang and P. Zhao for the steps 1 and 3, with all even n ≤ 100 at step 3. S. A. Schluchter and T. W. Wilson report all odd steps for even n ≤ 9000. A theorem of J. Z. Schroeder from 2019 on all cubic bipartite graphs would contain all even n. Its [correction of 2022](https://doi.org/10.1007/s00373-022-02555-2) restricts it to graphs with 2n points for 4 ≤ n ≤ 32, and the question for generalized Petersen graphs is open again.
- **A listing to be aware of:** a [thesis of 2022](https://repository.unej.ac.id/xmlui/handle/123456789/105971) (Table 2.2) lists the formula of Conjecture 8 as a result of the preprint by Asplund and Fox. The preprint states it as a conjecture.
- **Stacked prisms, both of 20 December 2026:** Q. Chen, K. D. Cole Jr., Y. Li, C. V. Mackey Jr., M. A. Reed and V. A. Weber, [arXiv:2612.33488](https://arxiv.org/abs/2612.33488), with [certificates](https://doi.org/10.5281/zenodo.25431820), use the first wh odd numbers, so the largest is 2wh − 1. R. Rinehart, [aiXiv 2612.07850](https://aixiv.online/pdf/2612.07850), has the upper bound 2wh − w − 1. Neither gives the value (w+1)h − 1.
- **Earlier conjectures of Asplund and Fox,** on coronas of complete graphs and on joins of paths, were settled by Catherine Lee, [Journal of Integer Sequences 23 (2020), Article 20.11.4](https://cs.uwaterloo.ca/journals/JIS/VOL23/Lee/lee7.pdf). We add nothing to them.

**What the searches found.** We searched on 22 December 2026, during the work and in a separate audit by another AI session. The searches covered arXiv, aiXiv, DataCite, Zenodo, zbMATH Open, OEIS, MathOverflow, Gallian's survey of graph labelings, lists of citing works, pages of the authors, and public lists and repositories of open problems and AI-assisted results. We found no public proof or claim that covers Conjecture 8, 11 or 12 completely, and none for the stacked prisms with w = 7, 9 or 11 at all heights.

**The searches have limits.** One citation service refused the list of citing works, and another list is known to differ from it. The search in source code was incomplete, and some sites did not admit automated queries. Work that is not indexed, or that uses other terms, can be missed. That we found nothing does not prove priority. If you know of earlier work, please open an issue.

## What is still open

- Conjecture 15 for odd w ≥ 13 and h ≥ 3. Limited searches for a table with w = 13 found none. This says nothing about the conjecture.
- Stacked prisms with an even number w of points per ring.
- Even n and all odd steps s at once. Our certificates are for s = 1, 3, 5, 7.
- A Lean formalisation. Conjecture 12 looks like a good start.

## Use of AI

The proofs, programs and text were written by AI systems (Anthropic's Claude models and OpenAI's GPT-6.3 Astra) under the direction of Finnegan Norris.

## Cite

See [CITATION.cff](CITATION.cff). Please also cite Asplund and Fox for the conjectures and the lower bounds.

## Licence

Code, certificates, figure and logs: Apache 2.0 ([LICENSE](LICENSE)). Paper: CC BY 4.0 ([LICENSE-paper](LICENSE-paper)).
