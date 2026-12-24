# The Lean proof

[BinomialDivergence.lean](BinomialDivergence.lean) proves in Lean 4 with Mathlib two statements of the paper:

- **Theorem 1**, that is, Conjecture 3.4 of P. Harremoës and F. Matúš, for all n ≥ 2 and 0 < p < 1;
- **Theorem 2 (ii) for k = 3 and λ = 1/10:** Conjecture 17 of P. Harremoës, O. Johnson and I. Kontoyiannis fails there.

No `sorry`, no `native_decide`. Axioms: `propext`, `Classical.choice`, `Quot.sound`.

## The statements

Whoever wants to know what is proved has to read only these definitions.

| Definition | Meaning |
|---|---|
| `binWeight n p x` | The binomial weight: n choose x, times p^x (1 − p)^(n − x) |
| `K n p x` | The normalised second Kravchuk polynomial, formula (3) of the paper |
| `IsProb s P` | `P` is a probability vector on the finite set `s` |
| `mean s P f` | The sum of P(x) f(x) over `s` |
| `divergence s P Q` | The sum of P(x) log(P(x)/Q(x)) over `s`, natural logarithm. A term with P(x) = 0 is 0 |
| `poissonWeight lam x`, `charlier k lam x` | The Poisson weight, and the normalised Charlier polynomial of order k, formula (4) of the paper |
| `PoissonConjecture k lam` | Conjecture 17 for one k and one λ, for random variables with finitely many values. This is weaker than the conjecture, so its negation says more |

| Theorem | Statement |
|---|---|
| `binomial_divergence` | For n ≥ 2, 0 < p < 1 and every probability vector P on {0, …, n} with mean of K at most 0: the divergence of P from the binomial law is at least half the square of this mean |
| `kravchuk_normalised` | Under the binomial law, K is orthogonal to 1 and to x, and K² has mean 1. So `K` is the right polynomial |
| `poisson_conjecture_false` | `PoissonConjecture 3 (1/10)` is false. The counterexample is the constant X = 2 |

## The proof

It follows Sections 2 and 3 of the paper. Two things are different.

- The lemma (`exp_moment`) is proved for finitely many values and for l² ≤ 2, which is all that is needed here. The paper has l² ≤ 3 and general laws.
- The tangent is taken at l and not at (1 − a)/m. So the estimate holds for each value of K separately (`pointwise`), and one sums over all values.

## Not in the file

The Poisson bound of order 2, Conjecture 17 for other k and λ, the Gamma laws (also the computer-assisted part), the negative binomial laws, the criterion by skewness and kurtosis, and the remarks that the constants are best possible.

## Check it yourself

```sh
FC=/path/to/project ./check.sh
```

`FC` is a Lean 4.33.1 project with a built Mathlib. The check takes less than a minute and ends with `LEAN CHECK PASSED`.
