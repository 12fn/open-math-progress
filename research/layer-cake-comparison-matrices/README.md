# How contradictory can a table of comparisons be? The layer-cake matrices of even order

**In short.** You can choose among several options by comparing them two by two. The comparisons may contradict each other. A usual measure of the contradiction uses the largest eigenvalue of the table, its *Perron root*. V. Čerňanová and W. W. Koczkodaj (2017) studied a very contradictory pattern, the *layer-cake matrix*. For an odd number of options its Perron root is a simple formula. For an even number they had rough bounds and numerical values. From these they formed a hypothesis: the root grows with the size of the entries and with the number of options, and it lies between two explicit bounds.

**The hypothesis is true**, for every even number n ≥ 4 of options and every entry x > 1. Both bounds are strict. The proof is elementary. Much of it is close to known results: for even n the same pattern is known as the *Brualdi–Li matrix* of a tournament. This page is a remark that puts these facts together. What we did not find elsewhere is the upper bound for all x > 1, see [below](#what-is-known-and-what-is-added).

![Left: the layer-cake matrix for n = 6, with x and 1/x on alternating diagonals. Right: for n = 4, 6 and 12 the Perron root lies strictly between the harmonic and the geometric bound, for x from 1 to 100.](picture.svg)

> **Status (24 December 2026):** true. Proved by hand ([PROOF.md](PROOF.md)), and the whole hypothesis is checked in [Lean 4](lean/README.md). One AI session found a proof. Two others checked it, one of them by the different proof given here. A fourth AI session refereed the text and compared the Lean statements with the paper. It also found the link to tournaments. No human expert has checked this page. We found no earlier proof of the whole hypothesis in the places searched, but some papers could not be read, see [prior work](#prior-work).

**The right half of the picture.** Here c = (x + 1/x)/2, and 1 + (n − 1)c is a ceiling for the root. The curves show how far the root is below the ceiling. The unit is the distance of the harmonic bound.

## Comparisons that go in a circle

Compare four options two by two. Each time, say how many times better one is than the other. Here every answer is "twice as good" or "half as good":

| | 1 | 2 | 3 | 4 |
|---|---|---|---|---|
| **1** | 1 | 2 | 1/2 | 2 |
| **2** | 1/2 | 1 | 2 | 1/2 |
| **3** | 2 | 1/2 | 1 | 2 |
| **4** | 1/2 | 2 | 1/2 | 1 |

Row 1 says: option 1 is twice as good as option 2. Row 2 says: option 2 is twice as good as option 3. So option 1 should be four times as good as option 3. But row 1 says that it is only half as good. The answers go in a circle: 1 beats 2, 2 beats 3, and 3 beats 1.

A table without contradictions is called *consistent*. Then a_ij · a_jk = a_ik for all i, j, k.

**The measure.** T. L. Saaty (1977) used the Perron root λ of the table. This is the largest eigenvalue, and it has an eigenvector with positive entries. For n options λ is at least n, and λ = n only for a consistent table. The *consistency index* is

CI = (λ − n)/(n − 1).

**The example by hand.** This is the layer-cake matrix for n = 4 and x = 2. Take the column v = (1.3619, 1.1195, 1.4496, 1). The first row gives

1 · 1.3619 + 2 · 1.1195 + ½ · 1.4496 + 2 · 1 = 6.3257 = 4.6447 · 1.3619.

The other rows give the same factor. So λ = 4.6447 and CI = 0.6447/3 = 0.215.

The bounds of the hypothesis are quick to compute. Without the 1 on the diagonal, the rows have the sums r = 3 and R = 4.5. Their harmonic mean is 2 · 3 · 4.5/7.5 = 3.6, their geometric mean is √13.5 = 3.6742. So

4.6 < **4.6447** < 4.6742.

## Why this matrix

The layer-cake matrix LPC(x, n) has ones on the diagonal. Above it, diagonals with x and with 1/x alternate. Below it are the reciprocals.

- **Odd n:** no table with entries between 1/x and x has a larger Perron root. B. Aupetit and C. Genest (1993) proved the ceiling λ ≤ 1 + (n − 1)(x + 1/x)/2 for such tables. For odd n the layer-cake matrix reaches it. We quote this from the paper of 2017.
- **Even n:** it does not reach the ceiling. We do *not* prove that it has the largest root among all tables of its size. For x = 2 and n = 4 and 6 we compared it with all tables that have only 2 and 1/2 off the diagonal. None has a larger root.

**The same pattern in tournaments.** Write 1 where the table has x, and 0 elsewhere. This records only who beats whom, as in a tournament. For even n it is the *Brualdi–Li matrix*, with the options numbered in another order. R. A. Brualdi and Q. Li conjectured in 1983 that it has the largest Perron root among all tournament matrices of even order. S. W. Drury proved this ([doi 10.1016/j.laa.2011.11.031](https://doi.org/10.1016/j.laa.2011.11.031), and a [page for general readers](https://www.math.mcgill.ca/drury/research/brualdili/)). If we divide our table by x and let x grow, we get this matrix. So Drury's theorem is about the limit x → ∞. It does not say which table has the largest root for a given x.

## What was asked

**Viera Čerňanová and Waldemar W. Koczkodaj**, *Special cases of pairwise comparisons matrices represented by Toeplitz matrices*, arXiv [1703.03669](https://arxiv.org/abs/1703.03669), 2017. Section 5.2 is about even n ≥ 4 and x > 1. Page 12:

> "Hypothesis 6. The Perron root λ_max of a LPC(x, n) matrix with n even is a function increasing in both variables x, n and such that
>
> 1 + H(r, R) ≤ λ_max ≤ 1 + G(r, R), (17)
>
> where r = r(x, n), R = R(x, n) are defined in (13), and H(r, R), G(r, R) are their harmonic and geometric means."

In (13), r = (n/2)(x + 1/x) − x and R = (n/2)(x + 1/x) − 1/x. The introduction says: "An open problem formulated in subsection 5.2 as Hypothesis 6 proposes an estimate of the consistency indicator of layer-cake PC matrices with even order." The authors had a table with 24 roots.

## The answer

Let c = (x + 1/x)/2 and s = (x − 1/x)/2.

**Theorem.** Let n ≥ 4 be even and x > 1.

1. 1 + H(r, R) < λ < 1 + G(r, R).
2. λ is strictly increasing in x and in n.
3. m = λ − 1 + c is the only solution m > c of the equation m(nc − m) = c s · tanh(n artanh(s/m)).

**The idea.** Add two neighbouring rows of the matrix. Almost all entries of the sum are x + 1/x. So two neighbouring entries of the eigenvector are tied by one simple rule. The rule gives the eigenvector:

v_i = 1 + (q − 1)/(1 + q^n) · (−q)^{i−1}, with q = (m + s)/(m − s).

The first and the last row then give the equation for m. The bounds follow from two simple bounds for the function tanh(n artanh ρ).

## What it means for the consistency index

For tables with entries between 1/x and x, the index is at most (x − 1)²/(2x). For x = 2 this is 0.25. For odd n the layer-cake matrix reaches it. For even n it stays a little below. The theorem says by how much. With L = (x² − 1)²/(2x(x² + 1)(n − 1)²),

**L/2 < (x − 1)²/(2x) − CI < L.**

In the example L = 0.05, and the loss is 0.25 − 0.215 = 0.035. So the loss shrinks like 1/n². The paper proves an upper bound for the loss that shrinks like 1/n, in (16).

## What is known and what is added

- **Known for these tables:** the ceiling, the root for odd n, and the bounds 1 + r ≤ λ ≤ 1 + R for even n. All of this is in the paper of 2017 or quoted there.
- **Known for tournaments, the case x → ∞:** the equation for the root (S. Kirkland 1996) and the formula for the eigenvector (J. Burk and M. J. Tsatsomeros 2012). The characteristic polynomial is also known (R. Hemasinha, J. R. Weaver, S. Kirkland and J. L. Stuart 2003). Our equation for every x follows from it in a few lines.
- **Quick consequences of known theorems:** the growth in x, the growth in n, and the lower bound 1 + H. The lower bound follows from a stronger bound for a larger class of matrices, in a paper of P. J. Psarrakos and M. J. Tsatsomeros (2006).
- **Not found elsewhere:** the upper bound 1 + G for all x > 1, and with it the lower half of the estimate for the loss. For large x this bound seems to follow from the paper of 2006 too. We saw this in numbers for x ≥ 4 and n = 4 to 60.

[PROOF.md](PROOF.md), Section 7, has the short arguments. So this is a small remark. It proves Hypothesis 6 in one piece, but only a part of it needed a proof that we could not find.

## Prior work

**Read.** These works on tournament matrices do not mention comparison tables, but they contain much of what is needed here:

- J. Burk, M. J. Tsatsomeros, *On the Brualdi-Li matrix and its Perron eigenspace*, Electron. J. Linear Algebra 23 (2012), 212–230, [doi 10.13001/1081-3810.1516](https://doi.org/10.13001/1081-3810.1516). Proposition 3.4 quotes the equation of Kirkland, Theorem 4.8 has the eigenvector.
- P. J. Psarrakos, M. J. Tsatsomeros, *Bounds for Levinger's function of nonnegative almost skew-symmetric matrices*, Linear Algebra Appl. 416 (2006), 759–772, [authors' copy](http://www.math.ntua.gr/~ppsarr/levfinal.pdf). Theorem 1 (a) gives the lower bound.
- S. Drury, *The Brualdi-Li Conjecture*, [web page](https://www.math.mcgill.ca/drury/research/brualdili/). It quotes the characteristic polynomial.

**The search (23 and 24 December 2026).** We found no earlier proof of the whole hypothesis in these places:

- DataCite: records with the names of the authors, and records on pairwise comparisons with "Perron" or "eigenvalue". On 24 December a search for records that cite the arXiv paper gave none;
- OpenCitations: 13 papers that cite the source. We read only the titles;
- four extended web searches, on the paper, on papers that cite it, and on the largest Perron root of a reciprocal matrix of even order;
- web searches on the Brualdi–Li matrix, bounds for its Perron root, and tournament matrices mixed with their transposes;
- our own list of results, and public lists of recent proofs made with AI.

**Not read.** One of these could contain the even case or a proof:

- B. Aupetit, C. Genest, *On some useful properties of the Perron eigenvalue of a positive reciprocal matrix in the context of the analytic hierarchy process*, European J. Oper. Res. 70 (1993), 263–268, [doi 10.1016/0377-2217(93)90044-N](https://doi.org/10.1016/0377-2217%2893%2990044-N). We know the ceiling only from quotations. We found no open copy. Search engines show parts of the abstract; it speaks of an upper bound for the index when the entries are bounded.
- C. Genest, F. Lapointe, S. W. Drury, *On a proposal of Jensen for the analysis of ordinal pairwise preferences using Saaty's eigenvector scaling method*, J. Math. Psychology 37 (1993), 575–610, [doi 10.1006/jmps.1993.1035](https://doi.org/10.1006/jmps.1993.1035). By its title it is about tables that only record which option is preferred, so it is close to our subject.
- S. Kirkland, *A note on the sequence of Brualdi-Li matrices*, Linear Algebra Appl. 248 (1996), 233–240, and R. Hemasinha, J. R. Weaver, S. Kirkland, J. L. Stuart, *Properties of the Brualdi-Li tournament matrix*, Linear Algebra Appl. 361 (2003), 63–73. We know their results only from the works above. We also did not read S. Kirkland, *An upper bound on the Perron value of an almost regular tournament matrix*, Linear Algebra Appl. 361 (2003), 7–22. By its title it could contain the upper bound in the case x → ∞.
- The journal version of the source, with J. Szybowski: *Inconsistency of special cases of pairwise comparisons matrices*, Int. J. Approx. Reasoning 95 (2018), 36, [doi 10.1016/j.ijar.2018.01.004](https://doi.org/10.1016/j.ijar.2018.01.004). We do not know whether the hypothesis is still in it.
- N. Bebiano, R. Fernandes, S. Furtado, *Reciprocal matrices: properties and approximation by a transitive matrix*, Comput. Appl. Math. 39 (2020), [doi 10.1007/s40314-020-1075-2](https://doi.org/10.1007/s40314-020-1075-2). We saw only a summary. It is about the possible ranks, and about another matrix, with x at all places above the diagonal.
- S. Shiraishi, T. Obata, *Calculating Maximum Eigenvalues in Pairwise Comparison Matrices for the Analytic Hierarchy Process*, Oper. Res. Forum 6 (2025), 10, [doi 10.1007/s43069-024-00412-x](https://doi.org/10.1007/s43069-024-00412-x). A search result says that it quotes the case of odd n from Aupetit and Genest. We saw only extracts.

Crossref, zbMATH and GitHub could not be searched on 24 December.

## Checking

One AI session found a proof, with sums over cotangents. The session that directs the work read it line by line and tested 77 cases with its own program (n = 4 to 24, 40 digits). A third session proved every statement again. It found the shorter proof given here and wrote the Lean file, the programs and this page. A fourth session refereed the page. It checked every step by hand, compared the Lean statements with the paper, and tested 190 cases with its own program (n = 4 to 40, x from 1.000001 to 100 million, 50 digits).

```sh
sh check.sh        # a few seconds, needs Python 3.9
```

[check.py](check.py) uses exact fractions. It checks the row identities and the eigenvector, and encloses the Perron root between rational numbers in 104 cases. The hypothesis holds in all of them, and the 24 roots in the table of the paper are confirmed ([check.out](check.out)). Nine planted errors must be caught. These cases are tests, not a proof. [picture.py](picture.py) draws the picture. The [Lean file](lean/README.md) has its own check.

## Use of AI

The proof, the Lean file, the programs, the picture, the search, the referee report and the text of this page were made by Claude models (Anthropic). The work was directed by Finnegan Norris. Please cite Čerňanová and Koczkodaj for the hypothesis, and the works on tournament matrices for the results named above.
