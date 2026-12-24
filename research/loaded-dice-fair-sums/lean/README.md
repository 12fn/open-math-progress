# The Lean proof

[LoadedDice.lean](LoadedDice.lean) proves in Lean 4 with Mathlib **the complete theorem of the page**, all three parts, for every number of dice r ≥ 2 and every number of sides k. It also proves the examples with two and with three dice with twelve sides.

No `sorry`, no `native_decide`. Axioms: `propext`, `Classical.choice`, `Quot.sound`.

## The definitions

Whoever wants to know what is proved has to read these four definitions and the statements below. Everything else in the file is proof.

| In Lean | Meaning |
|---|---|
| `IsDie p` | `p : Fin k → ℝ` is a die with k sides: all `p i ≥ 0`, and their sum is 1. Lean counts from 0, so `p i` is the probability of the side i + 1 |
| `fair k` | The fair die: every side has the probability 1/k. A die `p` is *loaded* if `p ≠ fair k` |
| `sumLaw p s` | The probability that r independent dice `p 0`, …, `p (r-1)` have the sum s. It is written out: over all outcomes ω, that is, one side for each die, with the sum s, add the products of the probabilities |
| `BehavesLikeFair p` | All r members of `p` are dice, and for every s their `sumLaw` is the same as for r fair dice |

## The theorems

Let r ≥ 2, and let k be any natural number.

| Theorem | Statement |
|---|---|
| `all_loaded_iff` | **Part 1.** There are r dice that behave like fair dice, all of them loaded, if and only if k ≥ 12, or k = 10 and r is even |
| `some_loaded_iff` | **Part 2.** The same with at least one loaded die: if and only if k = 10 or k ≥ 12 |
| `all_loaded_positive_iff` | **Part 3.** All dice loaded and all probabilities positive: if and only if k ≥ 13, or k = 12 and r is even |
| `some_loaded_positive_iff` | **Part 3, the sentence in brackets.** At least one die loaded and all probabilities positive: if and only if k ≥ 12 |
| `all_fair` | If k ≤ 9 or k = 11, and r dice behave like fair dice, then every one of them is fair. Here r is arbitrary |
| `twoDice_spec` | The two dice with twelve sides, in 8ths and in 18ths, are loaded and behave like two fair dice |
| `threeDice_spec` | The three dice with twelve sides, in 6ths, 18ths and 16ths, are loaded and behave like three fair dice |

`sumLaw_eq_coeff` is the link to polynomials: the sum law consists of the coefficients of the product of the polynomials p₁ + p₂x + … + p_k x^(k−1).

## Where the proof differs from the page

* **The quotient C/q_j is written down** (`cof`, `q_mul_cof`). Its coefficients d_t are defined by the formula of Lemma 1, and q_j · (C/q_j) = C is checked coefficient by coefficient. So the existence for k ≥ 12 needs no factorisation of C.
* **Lemma 1 is one statement for i < j and i > j** (`swap_loaded`). The condition cos²(iθ) ≤ cos(jθ) holds automatically for i > j.
* **Lemma 2 is algebra** (`cos_facts`). With c = cos 2θ we have cos 4θ − cos² 3θ = (1 − c)(4c² − 3)/2, so the first inequality says cos 2θ ≥ cos 30°. The second inequality is a polynomial inequality in 1 − cos θ. The function y cot y is not used.
* **The exponents** (`exponents`) come from unique factorisation in ℝ[x]. For even k, the degree of each die is odd, so each die has at least one factor 1 + x, and hence exactly one, as on the page.
* **Lemma 3 without complex numbers** (`not_sq_dvd`). The sum Σ a_t s_t sin(2 s_t θ) is a linear function of the polynomial, and it vanishes on all multiples of q₁². The degree need not be exactly k − 1.
* **The tables for k = 7, …, 11** use rational bounds for cos(π/k), which come from bounds for π, and the relations η_2j = η_j² − 2 and η_1 + … + η_n = −1 (odd k). For k = 10 and k = 12 the values are exact. The coefficient a_3 comes from q_j P = q_i C (`third_coeff`).
* **Part 3 for k = 10** uses only that the die with the exponents 1, 1, 2, 0 has the coefficient 0 at x.

## Not in the file

* The two dice with ten sides with their probabilities as in the table of the page. The file has the two polynomials with φ (in `loaded_ten`) and the existence that follows.
* The remarks in Section 6 of PROOF.md, and the statement that the first inequality of Lemma 2 is an equality for k = 12.
* The definition of the sum law is the explicit sum, not a law of random variables in the sense of measure theory.

## Check it yourself

```sh
FC=/path/to/project ./check.sh
```

`FC` is a Lean 4.33.1 project with a built Mathlib. The check takes less than a minute and ends with `LEAN CHECK PASSED`.
