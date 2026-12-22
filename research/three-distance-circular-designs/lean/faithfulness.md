# What the kernel checks

Use Lean 4.33.1. Only Std is needed. Run `sh lean/run.sh` from the project directory. This recompiles the definitions, compares a fresh translation of the input certificates with the checked-in examples, then kernel-checks the examples. The script uses one worker. The axiom reports for the word existence proofs list only `propext` and `Quot.sound`. The additional closed computations use no axioms.

## Circular words

In namespace Circle, `Balanced n false s` is the §3 idempotent Eulerian condition of [Aldred et al.](https://users.cecs.anu.edu.au/~bdm/papers/CircularDesigns.pdf#page=4), with the third lag required by the final paragraph of §5. The quantified positions are precisely the natural numbers less than n(n−1). The word is a function on natural numbers and its values at larger inputs have no significance. Every used value lies in 0,…,n−1. The endpoint index is (i+d) mod length, for **each** d from 1 through 3. For each ordered pair a,b with a different from b there is a hit and any hit equals the supplied index. These required pairs exhaust the available positions. The actual test also explicitly disallows loops. With `true`, the length is n² and the pair quantifier includes equal letters.

`digit` reads fixed-width slots starting at the least significant end of a natural number. Six bits encode each word position. Eleven bits encode a proposed inverse map from a pair a,b at index an+b to the starting position. The two passes of `test` check both inverse identities. `sound` proves the bounded universal check by induction. `certify` constructs the required hit from the inverse and uses the other identity for uniqueness. In Examples each closed lag test is proved by `decide +kernel`, then the three tests give the explicit existence theorem. The kernel sees the complete words and inverses as numerals. The Python translator is outside the logical proof and is unnecessary once the numerals are available.

## Inputs to the multiplication lemma

`agreement` checks equality of the two equivalence relations on the 15 positions of the specified windows. This is the exact relabelling condition.

`permTest` checks a two-sided inverse using ten-bit slots. `tourTest` verifies a bijective enumeration of all states beginning at zero and the cyclic successor equation everywhere. `form` implements digitwise field arithmetic for the scalar slopes 0,1,2 only. `projection` packs the two outputs as a base-q pair. Each of the six projections per permutation has a kernel-checked two-sided inverse. The sign tests record the first two images, compute the opposite digitwise and check its distinctness from them. The separate Python verifier also computes the opposite digitwise.

These auxiliary theorems are equalities of closed tests. The mathematical interpretation of the tests and the general multiplication lemma, including the state cycle and slope argument, are proved in the accompanying paper. No claim of a kernel proof of the infinite theorem is made.
