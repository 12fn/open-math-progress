# Applying the graph test

Run from this directory.

```sh
python3 -B decide.py witness.json
python3 -B check.py witness.json witness.cert.json
python3 -B test_exact.py
```

[decide.py](decide.py) implements the fixed-law graph tests for independent rates. The JSON input has keys as in [witness.json](witness.json). Number the enzyme states from 1 through $`n`$, put the possible starting states in **support**, and list triples $`[i,j,a]`$ in **edges**. The head 0 means product release, and $`a=0,1`$ means constant or proportional to $`x`$. Parallel edges are allowed. The program discards unreachable states, ignores ordinary self events and rejects reachable traps. The witness uses the order $`S,B,C,D`$.

The certificate consists of the surviving state list, closed class counts in label order, three integer coefficient lists in increasing powers of $`x`$, two exponent lists in $`t=1/x`$, and decisions. The polynomials are $`\det M`$, $`\rho F{\bf1}`$ and $`\rho F^2{\bf1}`$ with unit constants, $`F=\operatorname{adj}M`$ and $`\rho`$ the **unnormalized** indicator of the support. Hence a forest is counted once per witnessing starting state. The decision uses only the resulting supports. If the determinant has multiple degrees the exponent lists are null. Otherwise they give exactly the raw moment powers, even for a Laurent mean. **robust_mean** permits zero coefficients, **both_positive** requires a robust mean with both coefficients positive, and **joint** requires both the robust affine mean and Eq. 23, permitting degeneracies. To test higher degrees after a single tree degree is confirmed, compare the returned exponent lists to $`[0,p]`$ and $`[0,2p]`$. The additional stationary and thermodynamic procedures in the paper are not options in this program.

[check.py](check.py) takes a trusted graph input and the proposed JSON result. It imports no decision code. It recomputes reachability by fixed point, checks the two nullities by exact rational rank and computes the determinant and all signed minors by integer fraction-free elimination. The minor recurrence replaces each trailing entry by the pivot times that entry minus the two cross entries, divided by the preceding pivot (initially 1). Exactness follows by taking the determinant of a two-by-two Schur complement of the preceding invertible pivot block. Equivalently, the determinant of the array of four one-row, one-column enlargements is the old determinant times the two-row, two-column enlargement. Row swaps among the remaining rows preserve the argument and are tracked by sign. A missing pivot column gives determinant zero.

Instead of small-point interpolation, the checker evaluates at the integer radix $`(1+n+m_e)^{2n+4}`$ for $`m_e`$ input edges and reads off digits. No carries are possible. Each tree coefficient is at most $`(1+m_e)^n`$, and each cofactor coefficient sum at most $`(1+m_e)^{n-1}`$ by the forest formulas. Even the two-forest sum is at most $`n^3(1+m_e)^{2n}`$ at one, strictly below the radix. The checker compares the entire decoded document. The fixture tests include changing each individual returned entry of the witness and requiring rejection.

## Small graph comparison

[test_exact.py](test_exact.py) with the `--small` flag runs all $`3^{n^2}`$ graphs for each $`n=1,2,3`$. Each ordered pair from a transient state to another state or to release has one of three choices (absent, constant, label one). There are no ordinary self edges or parallel edges in this comparison. The start is state 1. Every document is checked independently by [check.py](check.py), including cross-checking rejected traps by zero determinant. The table reports graph counts. Full requires finite turnover and all states reachable, and the last four columns use that subset only.

| $`n`$ | Inputs | Finite | Full | Robust mean | Joint | Robust $`A,B>0`$ | Joint $`A,B>0`$ |
|---:|---:|---:|---:|---:|---:|---:|---:|
| 1 | 3 | 2 | 2 | 2 | 2 | 0 | 0 |
| 2 | 81 | 62 | 44 | 24 | 24 | 12 | 12 |
| 3 | 19683 | 17050 | 13216 | 1988 | 1976 | 1536 | 1524 |

The comparison tests implementations. No step of the general proof relies on the table.

## Other checks

* [minimum.py](minimum.py) allows both kinds of arrow at once and tries every size of restart support. The [minimum-size proof](../minimum.md) explains why the enumeration is exhaustive.
* [branches.py](branches.py) needs SymPy. It differentiates the release transform to verify both symbolic means, both cubic coefficients and both unit-rate formulas.
* Run the [referee programs](../audit-opus/) from their own folder. The independent tree enumeration in `enum_own.py` also provides functions for the other scripts. The small-graph proof in `minimal_own.py` and the additional tests of stationary release and internal detailed balance in `ext_own.py` need only Python 3. The comparison in `cross_own.py` uses SymPy and the parameter calculations in `range_own.py` use mpmath. These longer referee programs are separate from `verify.sh`.
