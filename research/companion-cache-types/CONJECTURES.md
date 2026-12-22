# Open questions

## Fewer types than the lower proof needs

With mandatory insertion and fixed slots, what is the exact deterministic ratio when between two and $`n`$ types can overflow their dedicated slots? Even at $`n=2`$ with capacities $`(2,1)`$, what happens for four pages of the first type and two of the second? What happens if the number of pages of each type is unlimited?

A tempting rule is to take one less than the size of the largest **minimally infeasible** set. Such a set cannot fit, but removing any single page makes it fit. If it contains $`a_i`$ pages of each type, the minimum number of shared slots needed is

```math
\sum_i\max(0,a_i-k_i).
```

For minimal infeasibility this sum must be $`n+1`$, and every represented type must have positive excess. This gives the value $`L+1`$ for the largest such size in [the unequal-capacity theorem](proof.md#5-extension-to-unequal-capacities-and-more-types). The theorem then gives ratio $`L`$.

With fewer than $`n+1`$ types the criterion can already fail for a fixed page set. A referee computation at $`n=2`$, dedicated capacities $`(2,1)`$ and three pages of each type found that always asking for the missing page forces less than 5. The [separate proof](two-types.md) gives $`89/18`$ even allowing hits in the input. Every five-page subset fits. The obstruction size alone therefore misses a constraint imposed by physical placement.

## More than two levels

Suppose each type is a leaf of a tree. Each node owns slots, and a page may use a slot anywhere from its leaf to the root. When does the largest minimal obstruction give the exact ratio? Is there a placement and marking rule with a sharp bound for deeper trees? These are directions for investigation. We have no general formula for them.
