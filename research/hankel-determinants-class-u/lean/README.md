# The Lean proof

[HankelClassU.lean](HankelClassU.lean) proves in Lean 4 with Mathlib the conjecture of the [page](../README.md) (Theorem 2) and Theorem 1. The definitions are at the top of the file, before any proof.

Source of the conjecture: M. Obradović, N. Tuneski, *Two types of the second Hankel determinant for the class U and the general class S*, Acta Comment. Univ. Tartu. Math. 27 (2023), 59–67, arXiv 2212.06771, Conjecture 1.

## What is proved

No `sorry`. Axioms: `propext`, `Classical.choice`, `Quot.sound`.
Notation: f(z) = z + a₂z² + … is analytic in the disk |z| < 1, and a_n is `taylorCoeff f n`, the n-th derivative of f at 0 divided by n!.

| Theorem | Statement |
|---|---|
| `obradovicTuneskiHankelConjecture` | If f is in U and a₂ = 0, then the modulus of H₂(n) is at most 1 for every n ≥ 3. |
| `norm_hankel_le_one` | The same for every n ≥ 1, with a_n a_{n+2} − a_{n+1}² written out. |
| `extremal_one_sharp` | z/(1 − z²) is in U, has a₂ = 0, and H₂(n) has modulus 1 for every n ≥ 1. |
| `norm_hankel_le_of_re` | If Re f(z)/z > 1/2, then the modulus of a_n a_{n+2} − a_{n+1}² is at most 1 − \|a₂\|², for every n ≥ 1. |
| `norm_hankel_eq_one_iff` | Let f be in U, a₂ = 0, and n ≥ 1. The modulus is 1 if and only if f(z) = z/(1 − cz²) in the disk for some c with \|c\| = 1. |
| `isClassU_iff_weak` | The clause "f has no zero except 0" in the definition of U follows from the rest. |
| `IsClassU.tendsto_quotient` | (z/f(z))²f′(z) tends to 1 for z → 0. |

## The definition of U in the file

* At z = 0 the expression (z/f(z))²f′(z) is 0/0. Its limit is 1, so the condition holds there. Lean's convention 0/0 = 0 would give a wrong value, so the file asks for the inequality only for z ≠ 0.
* At a zero z ≠ 0 of f the expression has a pole. The file asks that there are no such zeros. By `isClassU_iff_weak` this is not an extra assumption.

## Differences from the source

* The names follow the description of Google DeepMind's formal version. Only this description was available, not the Lean files. The definitions were not compared.

## Differences from the proof on the page

* The theorem of Herglotz is proved in the file, in the form that is needed (`exists_measure`): from Cauchy's formula on smaller circles and the compactness of the space of probability measures on the circle.
* In the case of equality a point with positive mass is found directly, without the support of the measure (`exists_atom_of_eq`).

## What is not proved

* The bound for Hankel determinants of every order (Theorem 3 of the page).
* Part 2 of the page: the bound for |a₃a₅ − a₄²| without the condition a₂ = 0, and what follows from it ([proof by hand](../whole-class-n3.md)).
* The remarks of the page. In particular nothing is said about functions in U with a₂ ≠ 0, and nothing about whether the result is new.

## How to check it

The file was compiled with Lean 4.33.1 and Mathlib v4.33.1 (commit `0df444a360eaa60ab8c11dca51a86af692955474`):

```sh
export FC=/path/to/project   # a Lean 4.33.1 project with a built Mathlib in .lake/packages
./check.sh                   # about 10 seconds, should end with LEAN CHECK PASSED
```

The Lean proof was written by a Claude model (Anthropic). Two other sessions compiled it again and read its statements.
