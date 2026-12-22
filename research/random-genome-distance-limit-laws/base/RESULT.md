# Signed circular genome distances for every fixed break size

**Proved for every $`n\ge1,\ k\ge2`$.** One uniform algorithm computes the full table $`H_k^h(n,d)`$ in $`n^{O(k)}`$ bit operations for fixed $`k`$. Rows range over $`1\le h\le n`$ and columns over $`0\le d<n`$. A move rematches at most $`k`$ edges and intermediate chromosome counts are unrestricted. The [paper proof](proof.md) also gives the full joint histogram of chromosome count and breakpoint half-length residues for any fixed modulus.

The key step is to weight a closed chromosome by $`u`$ during matching contraction. This adds $`u(\partial_x+\partial_y+\partial_z)`$ to the [supplied three-variable operator](base/proof.md). The same table now tracks every chromosome count. The marked sum over cycle types factors into three univariate series. Periodicity of residue marks lets us form their products by shifts and additions. A dynamic program on counts of residues gives the exact distance, using the published multi-break duality, proved here for the specified moves.

With $`N=n+1,\ q=k-1`$, one indexed-memory upper bound for $`k<n`$ is
```math
O\!\left((N^4+qN^{q+3}+q4^q N^q)N^2\log^2 N\right)
```
bit operations. Integers have $`O(n\log N)`$ bits including intermediate signed values. The proof allows sequential access as well within $`n^{O(k)}`$. For $`k\ge n`$ the chromosome marginal and the unique reference suffice. The exponent depends on $`k`$, so large moduli can be expensive.

## Run

Use the project directory, Python 3 with the standard library, and the existing Mathlib installation for the Lean check.

```sh
systemd-run --user --scope -q -p MemoryMax=8G taskset -c 0-3 python3 -B distances.py 20 7
systemd-run --user --scope -q -p MemoryMax=8G taskset -c 0-3 python3 -B distances.py 12 5 --residues
systemd-run --user --scope -q -p MemoryMax=8G taskset -c 0-3 python3 -B verify.py
systemd-run --user --scope -q -p MemoryMax=8G taskset -c 0-3 python3 -B audit.py
export FC="$HOME/lean/formal-conjectures"
systemd-run --user --scope -q -p MemoryMax=8G taskset -c 0-3 sh lean/run.sh
```

[distances.py](distances.py) prints $`n,k,h`$ followed by counts from distance zero. With `--residues` it prints $`n,k`$, a comma-separated residue vector in order $`0,\ldots,k-2`$, then the counts for $`h=1,\ldots,n`$. Only vectors with positive total are listed.

## Verification

* [Lean 4.33.1 with Mathlib](lean/README.md) checked the chromosome-weighted algebra, table recurrence, factorial normalization and a second aggregation by whole cycles. The final theorem `joint_count` assumes the initial condition, weighted contraction and double count proved in §1. The matching interpretation, distance theorem, periodic factors and bit analysis are paper proofs. Lean does not certify the Python executables.
* [verify.py](verify.py) passed breadth-first search through $`n=7`$ on all matchings, including 135,135 at seven. The independent insertion recurrence and exhaustive submultiset packing matched every table through $`n=20`$ for $`2\le k\le n+1`$. The checks include exact divisions, total mass, chromosome marginals, full residue histograms at selected sizes and regressions against the supplied one-chromosome data through 64.
* [rows.tsv](certificates/rows.tsv) contains 1,216 rows across 64 tables. It covers $`n=8,12,16,20`$ for $`k=2,\ldots,n+1`$, $`n=32`$ for $`k=2,\ldots,6`$ and $`n=64`$ for $`k=2,3,4`$. [audit.py](audit.py) verified all 31,744 cells with direct monomial sums and a separate implementation of the whole-cycle recurrence (15). The two implementations share the underlying mathematical identities. `verify.py --emit` reproduces the TSV on standard output.

## Research status

The theorem uses no conjecture. [Proof §9](proof.md) records the normalization pitfalls and the limitation of full partition enumeration. [CONJECTURES.md](CONJECTURES.md) distinguishes the proved consequences from test evidence. The [prior-work search](PRIOR_WORK.md) found the enumeration and distance duality in the literature and no previous joint bit bound. OpenAlex rate-limited its citing list, so this is a limited search with no claim of priority.

