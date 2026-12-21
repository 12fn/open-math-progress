# DONE

The [success rule](TARGET.md) is met for every $k\ge1$.

* [Proof](proof.md) §§2–3 show $V/P$ is bounded below by the finite-count infimum.
* Sections 4–6 supply the opposite inequality, a compact minimum with the requested number of components and finite approximants.
* Section 7 proves a terminating rational enclosure and a witness length bound for every $k$ and tolerance. [formula.py](formula.py) implements it.
* [Lean](lean/README.md) verifies the key mixture inequalities. Section 8 provides an additional independently checked interval at four slots.

The general proof needs no conjecture about Poisson optimizers and no numerical certificate at any particular $k$. Its scope is weighted Bernoulli lists. External review would be valuable, particularly for the vertex and compression arguments. No full Lean formalization or priority claim is made.
