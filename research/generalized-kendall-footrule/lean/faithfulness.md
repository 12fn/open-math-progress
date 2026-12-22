# What the Lean kernel checks for printed prefixes

The reference is [Kumar and Vassilvitskii, WWW 2010, pp. 573–574](https://archives.iw3c2.org/www2010/proceedings/www/p571.pdf#page=3). The specialization is to unit item weights, identity position coordinates and fixed labels in the inverse.

* Item $`i`$ on paper is $`i-1`$ in `Fin n`. This preserves order and parity agreement. `items n` uses `List.finRange` to enumerate the indices once each. The permutation takes an item to its rank. `twice` proves both inverse identities for the six-item permutation.
* `Table` uses natural numbers. `MetricLaws` checks separation, zero diagonal, symmetry and all triangle inequalities. `dist` uses parity, and `star` separates the first of five items from the rest.
* The proceedings §3.2 sums increments strictly before the index, with a separate first coordinate. `coordinates` checks the six positions. For either size a first increment of 2 followed by ones gives $`p_i=i`$ by summation. Thus all nonfixed difference quotients are 1, and fixed points have factor 1 by convention. The proof on paper specializes (11) and (12) before formalization.
* `kendall` sums (11) with the guard $`i<j`$ and $`s(i)>s(j)`$. `signed` computes the second inclusive prefix of (12) minus the first in the integers. `raw` sums the magnitudes. `doubleFoot` adds the two values with the same table and the actual inverse. This is twice (10). The inclusion of the integers in the reals preserves the comparisons.
* `values` verifies the six differences, 711 and both 614s. `reversal` gives a metric and permutation with $`2K>2F`$. For the five-item rotation `opposite` verifies the metric, both Kendall costs 104 and 404, both prefix totals 208 and 808, and $`2F>6K`$.

The source translation, transport of data, other position conventions, infinite families, general bounds, reductions, finite certificates and all directed slot results are outside Lean. Run `bash lean/check.sh` with Lean 4.33.1 and built Mathlib dependencies in the checkout indicated by `FC`. The file uses `decide +kernel` and prints the axiom dependencies.
