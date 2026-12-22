# Exact integer verification on a finite grid

The grid is a separate cross-check. The all-size proof has no finite exceptions or computational premises.

Run `python3 check.py` on the included grid, `python3 mutate.py` for negative tests, or `python3 generate.py` to regenerate the grid before checking. These programs use only the Python standard library. The generator overwrites grid.jsonl. The checker accepts a filename as an optional argument. It imports nothing from the generator.

Each JSON line is [k,p,z,trials], in increasing k then p, with k from {5,6,9,12,20,31} and p from 1 to 99. Use zero-based indices, c = floor((k−1)/2) and r = p/100. The vector z is a central witness. The array trials contains one full vector w for each s = 0,…,c−1. The other noncentral positions are their reversals. There are 99(2+2+4+5+9+15) = 3,663 comparisons.

The generator iterates the integer-scaled central difference covariance with rescaling and rounding and supplies reflected trial vectors. Neither iteration accuracy nor the reflected construction is trusted by the checker. It builds the scaled original covariance C = 100^(k−1) R from the diagonal outward, with each successive multiplication by p/100 exact since the previous entry still contains a factor 100. It checks lengths, grid order, integer types and zero sums. It requires all free coordinates of z to be strictly positive. With a = Cz it computes

```math
U=\max_{i\ne c}\frac{a_i-a_c}{z_i}.
```

Let G be the scaled central difference covariance. Its entries are nonnegative by the AR(1) inequality in §4 of the proof. If x is z with its anchor removed, then (Gx)ᵢ = aᵢ−a_c. Thus the similar matrix diag(x)⁻¹ G diag(x) has nonnegative entries and row sums at most U. Every eigenvalue has absolute value at most U by applying the eigenvalue equation at an entry of maximal absolute value. This certifies the central upper bound.

For each trial the checker requires positive free squared norm and tests

```math
w^T Cw > U\sum_{i\ne s} w_i^2
```

by integer cross multiplication. Equation (3) then gives the required strict lower bound, with identical scaling on both sides. The checker uses explicit exceptions even when Python assertions are disabled.

The mutation suite changes a block sum, substitutes a weak but balanced lower witness, spoils the upper witness while preserving balance and free positivity, deletes the first row, and truncates the last row. It demands rejection for the expected reason in each case.
