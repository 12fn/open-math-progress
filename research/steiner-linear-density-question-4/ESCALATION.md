# DONE

The [success rule](TARGET.md) is met by the [exact series and construction](proof.md). At every precision the same finite pair test bounds the limsup from above and produces orders at every sufficiently large admissible size within $2/m$ of that upper bound. Letting $m=2^r$ grow proves convergence and gives an explicit signed digit series with error at most $2^{-r}$. The numerical interval alone would not imply this conclusion.

The stronger numerical consequence $`0.29439<\alpha<0.29448`$ is independently certified. The proof is on paper with an external design theorem. Lean verifies two finite lemmas. A simpler closed form and practical thresholds for the construction remain open here.

