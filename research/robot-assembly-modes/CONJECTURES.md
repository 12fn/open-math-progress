# Open question and patterns

Notation is that of [README.md](README.md).

## Open

**Does $`s`$ tell all assembly modes apart in the regular design?** The pins form a regular $`n`$-gon, all legs are equal and all hinged platform sides are equal. By [Theorem 3](symmetry.md) there are $`2^{n+1}-2(n+1)`$ modes for generic length ratios.

**Conjecture, finite evidence only:** for every $`n\ge5`$ and generic length ratios, no two of these modes have the same $`s=D(X_1-C_2)`$.

| $`n`$ | Modes | Different values of $`s`$ | Evidence |
|---:|---:|---:|---|
| 3 | 8 | 8 | proved |
| 4 | 22 | 12 | proved, so separation fails |
| 5 | 52 | 52 | proved |
| 6 | 114 | 114 | proved |
| 7 | 240 | 240 | proved |
| 8 | 494 | 494 | proved |
| 9 | 1004 | 1004 | proved |
| 10 | 2026 | 2026 | proved |
| 11 | 4072 | 4072 | proved |

The proofs for $`n=3`$ to $`11`$ combine an exact computation modulo a prime with a [specialization argument](symmetry.md#4-the-exceptional-projection-of-the-symmetric-square). For $`n=9`$, $`10`$ and $`11`$ the computation is [regular_pins.cpp](regular_pins.cpp). The square fails partly because opposite corners of its platform can coincide. The argument for generic lengths does not carry over, because here all sides share one length.

## Not studied

* How many real modes a typical design has. Theorem 4 only says which numbers occur.
* Which modes a robot can move between without passing a singular position.
* The regular hinged design with real lengths: how many of the $`2^{n+1}-2(n+1)`$ modes can be real?

## Settled

| Pattern | Status |
|---|---|
| Degree $`2^{n+1}-4`$ for generic designs, conjectured by Marchi et al. | Proved for all $`n\ge3`$, [Theorem 1](proof.md) |
| The same degree for every design | False. Pins on one line and the regular square have fewer values of $`s`$ |
| All modes real | Possible for every $`n\ge3`$, [Theorem 2](proof.md#5-sharp-real-maximum-for-every-n) |
| Every even number of real modes up to the maximum | Occurs for every $`n\ge3`$, [Theorem 4](real-counts.md) |
| Pinned graphs with one bar to a pin at each vertex | Product rule proved, [extensions](extensions.md#3-a-product-rule-for-arbitrary-pinned-graphs-with-one-spoke-at-each-site) |
| Pins that coincide | Count for every pattern, [with a weaker checking status](audit-opus/EXTENSION.md) |
