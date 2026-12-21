# Patterns and evidence

No conjectural premise or unproved numerical extrapolation is used.

* **Proved for all m.** Both the plain finite optimum and the residual-volume optimum increase weakly to the same limit. The latter is at least the former at the same horizon. See [Sections 4–6](proof.md). The effective rates proved here are upper bounds on the gaps. Sharpness is open here.
* **Certified finite comparisons.** In [examples.json](examples.json), the two objectives agree at m = 2 and horizon 6, both 4/3. At m = 3 and horizon 7 they differ, with 4/3 for the plain optimum and 7/5 for the residual-volume optimum. The residual-volume optimum at m = 5 and horizon 6 is 155/107, strictly below the [supplied exact infinite optimum](base/README.md) of 73/50. These are checks of the distinction between the objectives.
* **Open beyond the target.** The proof gives arbitrarily accurate eventually periodic words and existence of an exact infinite minimizer. It leaves open whether one can compute an exactly optimal word uniformly in m or always realize the exact optimum with an eventually periodic word. Neither implication follows from the approximation bounds.
