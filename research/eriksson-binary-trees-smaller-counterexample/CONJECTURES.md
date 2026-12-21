# Status of patterns

| Statement | Status and evidence |
|---|---|
| Every binary tree has a toric ideal generated in degree at most two, or even a quadratic Gröbner basis after column identification. | **Disproved** for both statements. [Paper proof](proof.md), [Lean](lean/Result.lean) and [independent Python check](check.py) on the 19-vertex tree. |
| Some fixed larger degree bound suffices for all full binary trees. | **Disproved.** The family in [proof.md](proof.md) gives arbitrarily large lower bounds, also proved by `Eriksson.everyDegree`. |
| For each d ≥ 3 there is a full binary tree with an indispensable binomial of degree d after column identification. | **Proved.** The [two-monomial fiber](lean/Fiber.lean) consists of coprime monomials. The final paragraph of [proof.md](proof.md) gives the deduction. |
| All combs admit quadratic Gröbner bases after identification. | **Open here.** The [base result](base/README.md) supplies evidence at nine vertices. Both negative constructions have branching among the internal vertices. |

No claim is made that 19 is the smallest possible size or that d is an upper bound on the generating degrees of the corresponding family member.
