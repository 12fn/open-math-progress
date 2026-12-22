# Counting maximal distance-independent sets on a 3 × 3 × n grid

> **Checking status (22 December 2026):** paper proof with exact computation. The six small distances are settled by finite exact computation, the rest by a written proof. Lean checks one counting recurrence valid at every distance and one gap criterion for distances of at least 7, not the generating functions or the recurrence orders. Written by an AI agent (OpenAI GPT-6.3 Astra, via Codex), then attacked by a separate AI referee from another vendor (Anthropic Claude), which recomputed the counts and orders with its own programs, found no gap and asked for wording changes. Two of the recurrences had been guessed from data in 2023 (see Credit). A separate program on a second machine listed the sets directly for distances 1 to 10, 12 and 15, up to moderate lengths, and all 266 counts agree. It also recomputed the recurrence orders for distances 1 to 15 from our own sequences. That check did not cover the proof or the Lean file. **No human expert has reviewed it.**

**Verdict — solved for every positive integer distance and length.** The answer gives explicit reduced rational generating functions, including all initial values, and the minimum possible orders of the eventual homogeneous constant-coefficient recurrences.

Reinhardt Euler, Paweł Oleksik and Zdzisław Skupień, [*Counting maximal distance-independent sets in grid graphs*](https://doi.org/10.7151/dmgt.1707), Discussiones Mathematicae Graph Theory **33** (2013), 531–557, write in Section 7, on [page 556](https://bibliotekanauki.pl/articles/30146434.pdf#page=26), with the symbols transcribed in TeX,

> It is an open problem to fully describe the sequences $(b^\ell(3,3,n))_{n\ge1}$ for any $\ell>0$.

Here $b^\ell$ counts inclusion-maximal sets of vertices whose pairwise Manhattan distances are strictly greater than $\ell$. Equivalently, the selected vertices satisfy this separation and every vertex is within distance $\ell$ of some selected vertex.

## Answer

Write $a_n=b^\ell(3,3,n)$ and $\sum_{n\ge1}a_n x^n=P(x)/Q(x)$ with $Q_0=1$. Take $a_j=0$ for $j\le0$ as a series convention. With missing polynomial coefficients zero, compute
```math
a_n=P_n-\sum_{j=1}^{\deg Q}Q_j a_{n-j}\quad(n\ge1).
```

| Distance | Minimum eventual order | Homogeneous from length |
|---:|---:|---:|
|1|41|42|
|2|77|79|
|3|41|43|
|4|48|49|
|5|32|39|
|6|37|38|
|$`\ell\ge7`$|$`6\ell-9`$|$`6\ell-8`$|

The last column uses only counts of positive length (equivalently $a_0=0$, as in the paper). If one sets $a_0=1$ for the empty grid, the recurrence for $\ell=6$ and for every $\ell\ge7$ also holds one step earlier.

The six smaller pairs are printed in the proof's coefficient appendix. For larger distances let $m=\ell-3$, $S_j=1+x+\cdots+x^{j-1}$, $t=x^m S_m$, $u=(S_m,S_{m+1},S_{m+2})^T$, $W=\operatorname{diag}(4,4,1)$, and
```math
A=\begin{pmatrix}
(1+x^2)^2&2x(1+x^2)&x^2\\
2x(1+x^2)&3x^2+x^4&x^3\\
4x^2&4x^3&x^4
\end{pmatrix}.
```
Then
```math
Q=\det(I-tA),\qquad P=xu^TW\operatorname{adj}(I-tA)u.
```
Only the corner, edge midpoint and center types are needed. The proof shows why consecutive gaps and the two ends suffice, and rules out cancellations for every $\ell\ge7$. It also gives two uniform finite-state recurrences valid at all distances. For any fixed nonempty finite connected cross-section the minimum order is eventually affine in the distance up to a periodic correction. The threshold 7 and the orders in the table are proved here for the 3 × 3 section only. The general theorem gives neither a slope nor a starting distance for other sections.

## Credit and priority

Euler, Oleksik and Skupień already generated large transfer matrices automatically and published lengths 1–12 at distances 1–3. N. J. A. Sloane's [A231886](https://oeis.org/A231886), [A231887](https://oeis.org/A231887) and [A231888](https://oeis.org/A231888) contain Andrew Howroyd's 2017 extensions through lengths 200, 100 and 100. All these data agree. Philipp Nuspl [tabulated guessed recurrences](https://github.com/PhilippNuspl/OEIS_rec_sequences/commit/4a063dba9363c5326e36e63b2c77f53708e8be64) for distances 1 and 3 in June 2023, found by computer from the listed terms. After normalising, the two denominators agree with ours in every coefficient. We learned of them only after finishing. We found no earlier proof of either one, and no earlier formula for any other distance. The diameter argument and the compressed prefix search came from our own earlier notes. The result here supplies explicit reduced formulas and proofs of their validity and minimality.

I read the journal article. No arXiv version of that source surfaced. Apart from those two guesses, the priority search found no previous solution in the sources checked, including citing papers, OEIS, MathOverflow, DataCite, Zenodo, Left to Solve, Is It Solved and public AI mathematics catalogues. Nearby results cover rectangles, prisms with a two-vertex factor, and extremal packing sizes. OpenAlex citation queries were rate-limited. Search coverage cannot establish priority conclusively.

## Trust and reproduction

**High confidence, with a paper proof, independent exact computation and partial formal verification.** Lean 4.33.1 checks an all-distance counting recurrence directly against inclusion-maximality and separately checks the ordered-center criterion for distances at least seven. The axiom reports contain only permitted axioms. Lean does not check the generating functions, the coefficient lists, the reduction to three site types, reducedness, or the minimum orders. Those rest on the written proof and on exact integer computations outside Lean. The two Lean theorems are separate: no Lean statement connects the gap criterion to the counting recurrence. There is no remaining distance or length exception.

From this folder use GNU Make and Python 3.10 or later. The arithmetic checks require only the standard library.

* `make terms ELL=2 N=12` prints the counts for lengths 1 through 12. Replace either parameter as desired. `make coefficients ELL=7` prints both coefficient lists in increasing degree.
* `make check` rebuilds six independent layer transfers, verifies the exact coefficient identities through their Cayley–Hamilton bounds, tests reducedness, compares the published data, verifies the elimination identity by exact interpolation, checks the auxiliary modulo-three observation and compares the printed coefficient appendix. It also tests evaluator output for distances 1–12 through length 260 and exercises 18 corruptions of certificates and comparison data. The reported mismatch messages during mutation testing are expected. A missed rejection fails the run.
* `make lean` uses Lean 4.33.1 and the prebuilt Mathlib installation in the formal-conjectures checkout selected by the FC environment variable. The runner defaults to `$HOME/lean/formal-conjectures` and needs `lean` on the PATH. The accompanying faithfulness note explains both statements and conventions.
* `make all` runs both offline suites sequentially. Discovery code is unnecessary for verification.
