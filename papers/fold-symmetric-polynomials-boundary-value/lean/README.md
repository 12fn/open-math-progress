# The Lean proof

[FoldSymmetric.lean](FoldSymmetric.lean) proves in Lean 4 with Mathlib the value of the polynomials at e^{iπ/T}, its limit and the next term. The definitions and statements are at the top of the file, the theorems at the end.

No `sorry`, no `native_decide`. Axioms: `propext`, `Classical.choice`, `Quot.sound`.

Notation: M = TN + 2, F is the polynomial of the paper, and |F| stands for |F(e^{iπ/T})|. All statements hold for all T, N ≥ 1 unless noted.

| Theorem | Statement |
|---|---|
| `boundaryValue` | F(e^{iπ/T}) = e^{iπ/T} S_N with the closed product S_N, for N odd and N even (Theorem 1(a)) |
| `boundaryNorm` | \|F\| = S_N > 0 |
| `limit` | For every T ≥ 1: \|F\| → 4^(−1/T) as N → ∞ |
| `aboveLimit` | \|F\| > 4^(−1/T) |
| `exactSmallT` | T = 1, 2: \|F\| = 4^(−1/T) / cos²(π/M) |
| `lowerBound` | N ≥ 3: \|F\| ≥ 4^(−1/T) / cos²(π/M) |
| `upperBound` | \|F\| ≤ 4^(−1/T) / cos²(π/M) · e^(4/N²) |
| `nextTerm` | For every T ≥ 1: M² (4^(1/T) \|F\| − 1) → π² (T+1)(T+2)/(6T) |

## A shorter way to the limit

The closed product is proved as in the paper. The limit is proved in another way, without the integral formula and without the Gamma function. Up to simple factors, S_N is a product of sines that makes sense for every real number m = M/T between N and N + 2. For m = N, N + 1 and N + 2 it can be calculated exactly, and the logarithms of these three values lie on a straight line. In between, the logarithm differs from this line by a term with the third derivative, which is of the order 1/N².

## Not in the file

* The integral formula, the explicit bounds of Theorem 1(c) and the series of Theorem 1(e).
* That S_N decreases strictly in N.
* The asymptotics of the coefficients (Theorem 2).
* The lower bound for the covering radius in Section 6.
* That F is univalent or extremal. The paper does not prove this either.
* The Lean statement of Google DeepMind was not compared. We know only its description.

## Check it yourself

```sh
FC=/path/to/project ./check.sh
```

`FC` is a Lean 4.33.1 project with a built Mathlib. The check takes about 10 seconds and ends with `LEAN CHECK PASSED`.
