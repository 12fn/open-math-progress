# Open questions

None of this is used in the [proof](proof.md). Notation as in the [README](README.md).

## 1. How likely is an exception if there is one point more than dimensions?

For $`N=d+1`$ both the matrices with a real factor and those without have positive measure. Choose a natural random model, for example $`G=V^TSV`$ with random coefficients in a bounded region. How large is the share of exceptions? We have no result. The answer depends on the model.

## 2. Nearly real factors

Every $`G`$ has a real factor with $`d+1`$ rows. If $`N>d+1`$ and $`G`$ comes from measurements with noise, one wants a real factor with $`d`$ rows whose Gram matrix is close to $`G`$. How close can one get, in terms of the distance from $`G`$ to the matrices with a real factor? This is a question about practice, and we did not study it.

## Tempting statements that are false

* *A typical $`G`$ has a real factor in every sense of "typical".* The exceptions form a nonempty relatively open set.
* *A factor that is not real shows that there is no real factor.* $`(1+t^2)^2`$ has the factors $`1+t^2`$ and $`(1+it)^2`$.
* *The codimension is $`N-d`$.* `checks/strata.py --altered` rejects this for one point more than dimensions.
