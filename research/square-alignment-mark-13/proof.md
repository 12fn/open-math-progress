# The unrestricted optimum at order 13

Let \(X=\{0,\ldots,12\}^2\) and extend \(x:X\to\{0,1\}\) by zero. With the convention of [Michel, equation (1)](https://arxiv.org/abs/1609.04530) and [the base proof](base/proof.md), put
\[
 A_h=\sum_{u\in X}x_u x_{u+h},\qquad
 p=A_0=\sum_{u\in X}x_u,\qquad
 D_h=p-A_h,\qquad Q(x)=\min_{h\in\mathbb Z^2\setminus\{0\}}D_h.
\]

**Theorem.** \(\max_x Q(x)=58\). This remains true if the minimum is restricted to nonzero shifts of Manhattan length at most four.

## The witness

Read [13.grid](certificates/13.grid) one row at a time.

```text
1111101111111
1001010101001
1100111001101
1011000110011
1010101010110
1100110100101
0111001011001
1001011001101
1010100110011
1110010100110
1001110010101
1101001011001
1110111101111
```

For a direct check, put the locations of the ones into a set \(P\). Count every ordered pair \((u,v)\in P^2\) in bin \(v-u\). The pairs in bin \(h\) are in bijection with the nonzero summands of \(A_h\), by projection to the first point. Bin zero has size 100. Reversing the pair gives \(A_h=A_{-h}\). The following maxima exclude the origin and range over both signs of the column displacement.

| Absolute row shift | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10 | 11 | 12 |
|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| Maximum overlap | 42 | 42 | 42 | 42 | 42 | 42 | 31 | 27 | 25 | 20 | 18 | 12 | 10 |

See [the full table](certificates/overlap.txt), with both axes indexed from −12 through 12. In the text file coordinates increase downwards and to the right. There are 36 signed shifts attaining 42, including \((0,1)\). A shift with either coordinate of magnitude at least 13 has overlap zero by disjoint support. Thus \(Q=100-42=58\), also with the shorter shift range. [verify.py](verify.py) computes the entire table by both ordered differences and direct translation.

[Witness.lean](Witness.lean) uses the finite definitions and bit-counting lemmas from [the base formalization](base/lean/Marks.lean) and proves the new score by kernel evaluation. The predicate `square` checks the row count and that each numeral fits 13 bits. `corr_eq` equates the direct product sum and the aligned row intersections. The 25 line maxima are proved separately, then combined and transferred to the direct definition. `Marks.check58` includes the exact score. `Marks.integer_shifts` additionally gives peak 100, an upper bound of 42 at **every** nonzero integer translation and equality at a unit shift. It uses Mathlib finite sums and proves vanishing outside the search box. Bit zero is on the right, which negates the horizontal shift relative to the text file. The set of tested shifts is invariant under this reflection. The Python checker matches the binary numerals to the file.

## The upper bound from the supplied result

The [base quadratic bound](base/proof.md#proof-of-the-upper-bounds) applies to every mark, regardless of weight or symmetry. Its [order-13 certificate](base/certificates/13.bound) gives
\[
 Q(x)\le\frac{5818380861446636}{99999999762426}<59.
\]
The one-command check replays both exact matrix tests in the base directory, using conservative Schur complements and a diagonally dominant residual respectively. Since \(Q\) is integral this finishes the original problem.

## An independent upper bound using just 20 directions

Here is a second proof of the upper bound, obtained during the search. It uses only elementary integer operations on small strips. It also proves the assertion about the shorter shift range.

Choose the representatives
\[
 H=\{(a,b):1\le |a|+|b|\le4,\ a>0\text{ or }(a=0,\ b>0)\}.
\]
These cover the short shifts up to simultaneous negation. Sorting the absolute coordinates in decreasing order gives the class. Attach a positive integer \(v_h\) to each direction as follows.

| Class | Directions in \(H\) | \(v_h\) per direction |
|---|---:|---:|
| 1,0 | 2 | 4,662,500 |
| 1,1 | 2 | 2,262,500 |
| 2,0 | 2 | 2,400,000 |
| 2,1 | 4 | 743,750 |
| 3,0 | 2 | 1,068,750 |
| 4,0 | 2 | 450,000 |
| 3,1 | 4 | 68,750 |
| 2,2 | 2 | 31,250 |

Set \(W=4\sum_{h\in H}v_h=100000000\) and \(F(x)=\sum_{h\in H}4v_hD_h\). We have
\[
 W\min_{h\in H}D_h\le F(x).
\]

### Certificate identity

Index pixels by \(13r+c\), put \(y_i=2x_i-1\), and take \(y_{169}=1\). A strip consists of three consecutive full columns or three consecutive full rows. Use all 22 strips, allowing overlaps. The [certificate](certificates/strips) assigns a quadratic to each strip \(s\),
\[
 P_s=\sum_{(i,j,v)\text{ in }s}v y_i y_j.
\]
The first file line gives the number of shift classes. After the class rows, each strip starts with three integers, a type (0 for columns and 1 for rows), a starting coordinate from 0 to 10 and a count. That many rows of \(i,j,v\) follow, with \(169\ge i>j\ge0\). A term involves only pixels in the strip and possibly the constant.

The exact identity is
\[
 F(x)=4840862500+\sum_s P_s(x).
\]
To verify it, the expected 0/1 polynomial has no constant, linear coefficient \(W\) at each pixel, and pair coefficient \(-4v_h\) at each unordered pair separated by \(\pm h\) with \(h\in H\), zero at all other pairs. Each such pair is counted in exactly one orientation. Expand each certificate term using \(y_i y_j=4x_ix_j-2x_i-2x_j+1\) for two pixels, or \(y_{169}y_j=2x_j-1\) for a single pixel. [independent.py](independent.py) checks the coefficients, including the constant, using unbounded integers.

### Maximizing a strip

Order the 39 pixels of a strip by visiting its thirteen cross sections in succession, taking the three pixels of each in increasing order. Every two-pixel term spans at most twelve steps in that ordering, which the checker verifies. Charge a term when its last pixel is visited. Keep a table indexed by the last twelve bits of the prefix, with the newest bit least significant and unused slots initially zero. Its value is the maximum charge collected so far for that state. Initially only the empty prefix, of value zero, is allowed.

For previous state \(k\), let \(c\) be the linear coefficient at the new pixel in spin coordinates plus the sum of each incident earlier coefficient times the corresponding earlier spin read from \(k\). A choice \(e\in\{0,1\}\) adds \((2e-1)c\) and leads to state \((2k+e)\bmod 4096\). Take the larger reward whenever transitions meet. This preserves the stated invariant by induction because no charge still to come needs an older bit. The largest final entry is \(M_s=\max P_s\). The initialization sentinel \(-10^{30}\) is below all feasible partial charges since each strip has at most 800 terms of magnitude at most \(10^8\).

Adding the 22 maxima printed in [checks.log](checks.log) gives \(977404004\). Each global mark induces one assignment to every strip, so
\[
 F(x)\le4840862500+977404004=5818266504<59W.
\]
Consequently some short direction has distance at most 58. Together with the witness, this proves both assertions.

### Scope of the formal verification

[Bounds.lean](Bounds.lean) proves the general upper-bound rule for a finite family of binary transition systems and the search pruning rule. The systems may ignore any step by taking the identity transition with zero charge. `Strips.upper58` specializes the arithmetic to the displayed totals, conditional on the decomposition and the independent maxima. `Strips.no_omission` proves that the budget recursion retains any word passing the weighted tests. The concrete polynomial identity and maxima are checked in Python. Neither universal upper computation is fully formalized in Lean. The numerical optimization and search described in [search/README.md](search/README.md) play no role in verification.
