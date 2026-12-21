# Auxiliary exact volume check

The all-size result is independent of these files. For a separate check of transcription and normalization, the computation here uses the **undivided** triangles and a different lifting. These cases all lie in the source's experimental range.

## Format and independent algorithms

`cells.json` maps each decimal size to a list of cells. A cell contains one two-element array per equation. Its entries are zero-based term indices in strictly increasing order. The rows are in the order of (11), pivot first. Within rows the terms are

* $1,a_1,a_1 w_1^3,\ldots,a_n w_n^3$ and similarly for $b$,
* $1,a_i^2 w_i^2,b_i^2 w_i^2$ for increasing $i$,
* $1,a_1,a_i$ for increasing $i>1$, then $1,b_1,b_i$.

`generate.py` builds the supports in three coordinate blocks, processes rows backwards, and substitutes a pivot variable at each recursion. It tracks the coefficients of formal heights, comparing by the first nonzero coefficient, and prunes a branch once an already determined slack has the wrong sign.

`check.py` is independent, uses only the Python standard library, and imports nothing from the generator. It reconstructs exponents by counting variable occurrences in monomials with interleaved coordinates. It enumerates the entire Cartesian product of edge choices, in forward order. It assigns decreasing integer powers of $B=10^{12}$ to the terms, from $B^{m-1}$ to $1$ for $m$ total terms. Each occurrence has its own height, including constants. For every nonsingular edge system it solves for the slope by fraction-free Bareiss elimination and back substitution scaled by the absolute determinant. The last column of the system stores height differences, moved to the other side in back substitution. Row swaps only change determinant sign. It checks all lower-face inequalities with integers, compares the complete set with the certificate, and sums the absolute determinants. No approximation, modular reduction, or reliance on the order of the certificate is involved.

## Completeness of the integer lifting

For $d=3n$ consider any one pair per row, possibly augmented by a second pair from one row sharing the first endpoint and using a third term. The vectors of formal height differences are independent because each comparison has a distinct second endpoint unused by any other comparison. If the exponent differences are dependent, take $r$ independent rows and an additional dependent row. There is an integer relation using these rows with coefficients bounded by $r!3^r$ in absolute value. Indeed restrict to $r$ columns giving a nonzero minor and take signed maximal minors of the resulting $(r+1)\times r$ matrix. The relation holds on all columns by rank, and each entry has magnitude at most 3. This includes $r=0$ by the empty determinant convention.

Applying the relation to the heights gives a nonzero formal vector whose coefficients have magnitude at most $2d!3^d$. The factor 2 allows a shared endpoint. The checker verifies $B>2d!3^d+1$. Thus the leading nonzero power dominates all smaller ones by a geometric series. The height combination cannot vanish. This proves that singular pair systems have no solution and that no feasible system can have an extra tie. It also explains agreement with the generator's ordered formal heights. The counting rule of [proof.md](../proof.md) now applies. This completeness argument works for the checked sizes. No sufficiency of this fixed base for unbounded $n$ is asserted.

## Commands

From the workspace root, verify the stored certificate and test rejection of four corruptions with

```bash
systemd-run --user --scope -q -p MemoryMax=6G taskset -c 0-3 python3 -B checks/check.py
systemd-run --user --scope -q -p MemoryMax=6G taskset -c 0-3 python3 -B checks/mutate.py
```

The mutation script passes altered JSON in memory through the same checker. It requires the expected failure reason for deleting, duplicating, changing and inserting cells. To regenerate the certificate, overwriting only the generated JSON, run

```bash
systemd-run --user --scope -q -p MemoryMax=6G taskset -c 0-3 python3 -B checks/generate.py
```

Then verify again. A separate JSON file can also be passed to `check.py` as its only argument.

| $n$ | verified cells | normalized mixed volume |
|---:|---:|---:|
| 1 | 2 | 12 |
| 2 | 5 | 80 |
| 3 | 9 | 344 |

The number of cells depends on the lifting. Only the weighted sum is being compared to the theorem.
