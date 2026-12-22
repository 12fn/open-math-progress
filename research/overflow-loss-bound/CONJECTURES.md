# Open questions

None of this is used in the [proof](proof.md). "Ratio" means true blocking divided by the IESA estimate, at full availability.

## 1. Two groups under overload

For two groups of $`N\ge2`$ servers, does the ratio increase strictly with the load $`\rho`$ on $`[1,\infty)`$, and stay below 1?

* **Proved:** it is below 1 at $`\rho=1`$, and for $`(\rho-1)\sqrt N`$ large enough, with a bound that does not depend on $`N`$ ([refinements.md](refinements.md), C). That bound is not explicit.
* **Evidence:** no exception in the 792 cases of [crosscheck.py](checks/crosscheck.py), which use safe rounding, nor in the referee's 14,260 cases at 60 digits, with loads up to 1000. The increase was compared only between the loads in these samples.
* For $`N=1`$ the ratio for two groups is 1 at every load (Wong and others, 2013). This is why $`N\ge2`$ is assumed.

## 2. Three or more groups under overload

For $`G\ge3`$ and $`N\ge2`$, does the ratio stay above 1 at every load $`\rho\ge1`$?

* **Proved:** at $`\rho=1`$, for three groups of two servers at every overload (§12 of the proof), for each fixed size and load once $`G`$ is large (§14), and for each fixed $`G`$ once $`(\rho-1)\sqrt N`$ is large ([refinements.md](refinements.md), C).
* **Evidence:** the same samples as in question 1.

## 3. Are single servers always the worst case?

Fix the total number $`M=GN`$ of servers at critical load. For every $`M\ge3`$, is the ratio largest only for groups of one server?

* **Proved:** yes for all sufficiently large $`M`$, with no explicit bound ([refinements.md](refinements.md), B).
* **Evidence:** true in floating point for every $`M`$ from 3 to 3000, checked by the referee and again by the page builder. The largest value was always ahead by a relative margin of at least $`5\cdot10^{-4}`$.
* For $`M=2`$ both ways of splitting give exactly 1.

This is about critical load only.

## 4. Partial availability

What can be said if a request may try only $`k<G`$ groups? Nothing on this page applies. The exact blocking probability then depends on how the busy servers are spread over the groups, and it is no longer given by the Erlang B formula. Thesis Conjectures 4.4 and 4.5, see [PRIOR_WORK.md](PRIOR_WORK.md), concern this case too.

## Tempting statements that are false

* *The estimate is never too high at critical load.* For two groups of two servers the ratio is exactly $`1544/1545`$.
* *The ratio grows with the number of groups from one group on.* The same example is a drop from 1.
* *The bound also holds below capacity.* At every fixed load $`\rho<1`$ the ratio is unbounded, already for groups of two.
* *Under overload the ratio keeps growing with the number of groups.* For groups of two at any fixed $`\rho>1`$ it is above 1 at three groups and tends to 1.
