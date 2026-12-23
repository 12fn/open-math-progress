# Open questions

None of this is used in the [proof](proof.md).

## 1. No power limit

What happens if $`P_{\max}`$ is so large that no user reaches it? The supporting argument in the paper is about this case. Our construction needs the limit: it makes slots of length $`D_i`$ the shortest possible, whatever the energy. Without a limit, more energy always helps, and the correction is no longer a sum of delays. **We have no result for this case.**

## 2. Rates from physics

In the paper the harvesting rates $`C_i`$ and the signal qualities $`k_i`$ both depend on how good the radio channel of user $`i`$ is. Here all $`k_i`$ are 1, and the $`C_i`$ are free. In part 2 of the theorem, and in the last sentence of part 1, all $`C_i`$ are equal. Is the problem still strongly NP-hard for orders if all $`C_i`$ are equal? Our proof gives only ordinary NP-hardness there.

## 3. Approximation

There is no fully polynomial-time approximation scheme unless P = NP. We say nothing about weaker guarantees, such as a schedule at most one percent longer than the best one, found in polynomial time.

## Tempting statements that are false

* *The printed problem and the best order always have the same length.* For the three users in the [README](README.md) the values are 3 and about 3.5155.
* *Our theorem contradicts the polynomial algorithm for on-off transmission.* In that model a user cannot trade power for time.
