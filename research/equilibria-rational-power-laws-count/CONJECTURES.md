# Claim inventory

## Proved for every allowed exponent list

* **Length and finiteness.** The complex scheme has length $Q[1+(\sum_i e_i)^2-\sum_i(e_i-1)^2]$ for every parameter with $\Delta\ne0$. [Intersection proof, §§1–4](proof.md) and [scaling proof](continuation.md). Finiteness of the explicit polynomial quotient with inverse variables is also [checked in Lean](lean/Finite.lean).
* **Boundary patterns.** Each normalized root curve has $Q/q_i$ points of index $q_i$ over site $i$, and $Q/\ell$ points of index $\ell=\operatorname{lcm}_i q_i$ at infinity. For $d_i=p_i-q_i$, the distinct-site local lengths are $d_i d_j$. The infinity lengths in both orientations at site $i$ are $\ell e_i d_i$. There are no other boundary intersections. [Proof, §§1–3](proof.md), including $q_i=1$. [Lean](lean/Charts.lean) checks the local algebra starting from the displayed chart representatives.
* **Specialization.** The full family over $\Delta\ne0$ is finite locally free. Its rank is the length above. [Scaling proof, §1](continuation.md).
* **Simplicity.** All solutions are simple for generic complex parameters, for generic masses at every fixed admissible configuration and off a finite exceptional set on every common nonzero scaling line. [Translation](proof.md) and [scaling](continuation.md).
* **Continuation counts.** The origin gives $Q$ branches, each site gives $(2p_i-q_i)Q/q_i$, and each ordered pair $i\ne j$ gives $p_i p_j Q/(q_i q_j)$ at $(a_i,b_j)$. These are exhaustive at sufficiently small nonzero scaling. With real centers, positive masses and small positive scaling precisely $n+1$ are real on the positive-root sheet. [Scaling proof, §§2–3](continuation.md).
* **Specializations of the formula.** One site gives $2p_1$. A common reduced exponent $p/q$ gives $q^n[1+n^2(p/q)^2-n(p/q-1)^2]$, including the [supplied Newtonian formula](base/README.md). Direct substitution in (3).

## Proved with the extra two-site determinant hypothesis

For two sites with $a_1b_2-a_2b_1\ne0$ the resultant in [the certificate notes](checks/README.md) has degree $(2p_1+q_1)(2p_2+q_2)-2q_1q_2$ and order $2p_1p_2$ at zero. These two patterns were observed in the certificates and proved there by planar intersection. The determinant hypothesis is confined to this elimination.

## Disproved and unclaimed

**Universal simplicity is false.** The rational data in [the double-point check](checks/README.md) give exponents $3/2,4/3$, a solution of local length two and total length 52. The witness is certified by tangent rank and resultant order.

No empirical conjecture is needed for the target. No sharp real maximum for unrestricted masses, classification of all multiple fibers, or formula outside $\Delta\ne0$ is claimed.
