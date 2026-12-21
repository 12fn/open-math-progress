# Claim inventory

## Proved for the general target

| Claim | Evidence |
|---|---|
| All-sheet length $Q[d^2+E^2-\sum_i(e_i-1)^2+\sum_i e_i(l_i+h_i)]$ including every special fiber | [Fiberwise count, §§1–3](proof.md) and [flatness and scaling](continuation.md) |
| The two restricted degree lists are independently uniform and there are four nonempty smooth irreducible patterns | [Coefficient argument and explicit fields](proof.md) |
| Each rise by one in either uniform restricted degree adds $QE$ at fixed $d$ | Direct subtraction in the theorem, with the local explanation in [§2.2](proof.md) |
| The family is finite locally free over each stratum | [Valuative criterion and regular sequences, §1](continuation.md) |
| Generic simplicity on each stratum, even for generic constant shifts with all other inputs fixed | [§4](proof.md) |
| The four types of limits in the mass scaling exhaust the paths, with $p_i Q/q_i$ for each simple off-grid restriction root under the stated generic conditions | [§§2–4](continuation.md), with the count summarized in [README.md](README.md) |
| For any field satisfying the three conditions in the scaling proof, every prescribed nonzero mass vector has at most finitely many bad common nonzero scalings | Small-parameter simplicity and the closed discriminant image in [§4](continuation.md) |
| Removing only the leading-form condition still gives finiteness | Complete-curve argument in [§5](proof.md) |

## Proved or certified for auxiliary cases

* For the two-site elimination with $F(x,x)-G(x,x)=\lambda x^d$ in the shifted test coordinates, the removed order is $q_0 q_1(d+2)$ under the conditions in [the calculation](checks/README.md). The local proof explains all 14 certificate orders.
* Exact characteristic-zero certificates give lengths $24,31,31,38$ at degree one and $44,51,51,58$ at degree two for the four pairs of restrictions with exponents $3/2,2$. They give 154 at degree three for $3/2,5/2$ and 261 at degree four for $3/2,4/3$. [The tests](checks/README.md) also certify length 58 with vanishing field values, with a repeated restriction root, and with a double solution in separate examples.

## Refuted strengthenings

* Keeping the degree formula across a common zero of the leading forms fails. The one-site proportional field gives $2p$ in place of $4p$ in [§5](proof.md), and the common-factor two-site test gives 36 in place of 38. The preliminary 14 versus 18 report in [TARGET.md](TARGET.md) is supplied numerical evidence only. These new counterexamples are independent of it.
* Generic simplicity by varying masses at **every** fixed field fails. The one-site Jordan example has $2p$ distinct points, each double for all masses, in [§5](proof.md).
* Allowing zero restrictions without any replacement condition can give a curve, as in the centered one-site example of [§5](proof.md).

## Conjectural status

No conjecture remains in the stated success rule. No general length law is asserted for lower restricted degrees or shared leading zeros. The physical real maximum is a separate question.
