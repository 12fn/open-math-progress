# Open questions and patterns

Everything here is about the score of the [README](README.md): squares of the scores add to 1, the sum runs over both parts, the network is connected, and the root lies in the part of size $`m`$ unless we say otherwise.

## Settled on this page

| Pattern | What is proved |
|---|---|
| A chain through the root side with one common neighbour at each step, and only leaves besides | Theorem 1 for every fixed $`m\ge2`$ and all sufficiently large $`n`$. Theorem 3 for $`m=2`$ and every $`n`$. [Theorem E](extension-three-rows.md) for $`m=3`$ and every $`n\ge7`$. |
| Successive degree gaps of orders $`n^{1/2},n^{1/4},n^{1/8},\ldots`$ | Theorem 1, with constants, a rounding rule and uniqueness. |
| When the ratio of the two sizes tends to a positive limit, the root has degree close to $`(2N)^{2/5}`$, and a path of almost the greatest possible length leaves it | Theorem 2. The exact degree is also determined for all large sizes. |
| The eight sizes with $`n\ge m+2`$ at which the balanced tree was seen to win, see the [earlier page](../two-mode-centralization/CONJECTURES.md) | It is the unique winner at all eight (Proposition 4 of [proof.md](proof.md)). The earlier counterexamples cover every other pair in that range. |
| Exactly one winner at small sizes | All 57 pairs of [small.txt](checks/small.txt): $`n`$ up to 32, 12, 6, 4, 3 for $`m=2,3,4,5,6`$. |

## Open

1. **Unique degrees for three vertices on the root side.** For $`m=3`$ and every $`n\ge7`$ each winner is the chain with two different common neighbours ([proof](extension-three-rows.md)). It is unique for $`7\le n\le1200`$ and, by Theorem 1, for all sufficiently large $`n`$. We conjecture that it is unique for every $`n\ge7`$. The range in between is open. Vertex 1, the middle of the chain, may have no leaves. This happens for instance at $`n=12`$. For $`2\le n\le6`$ the winner is not such a chain with the root at its end.
2. **More than three.** From which $`n`$ on is the winner a chain for $`m=4,5,\ldots`$? Theorem 1 gives no usable number.
3. **The far end.** When both sizes grow at a fixed ratio, is the winner always a tree once the total is large enough? Theorem 2 forces a long path and gives a tree whose score is within an exponentially small error of the maximum. This cannot by itself rule out cycles beyond the path, and we claim nothing about that end.
4. **Few vertices on the opposite side.** The numerical patterns for small fixed $`n`$ on [the earlier page](../two-mode-centralization/CONJECTURES.md) keep the evidence stated there, except where Proposition 4 covers them. For $`n=2`$ and even $`m\ge90`$ a graph with a cycle beats the balanced tree. So small tables can mislead.
5. **Between the two theorems.** What does the winner look like when $`m`$ grows, but more slowly than Theorem 2 needs?

The comparisons in [examples.txt](checks/examples.txt) are certified within the lists of the rule. They do not support any particular value of the threshold in Theorem 1.
