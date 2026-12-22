# An improved weight for Archdeacon's conjecture

> **Checking status (22 December 2026):** paper proof, conditional on one recent preprint (see the first section). The finite inequality on five points is checked by a Python program and in Lean. The step from five points to every order is on paper. Written by an AI agent (OpenAI GPT-6.3 Astra, via Codex), then attacked by a separate AI referee from another vendor (Anthropic Claude), which rechecked all 7,776 five-point systems with its own program and found no gap apart from that dependence. On our other machine, a fresh session of the same AI model as the author also found it sound, with the same dependence. It did not check the prior-work search or the claim that the constant is the best this method can give. **No human expert has reviewed it.** This is not a proof of Archdeacon's conjecture, which has weight 1.

## Proved for every order, conditional on one recent preprint

**Everything here depends on Theorem 1 of Schaefer and Štefankovič, [arXiv:2611.21516v1](https://arxiv.org/abs/2611.21516) (16 November 2026).** It is a recent preprint whose authors say they had significant help from ChatGPT, and we have not found it published elsewhere. We read its proof but did not referee it. If that theorem failed, the results on this page would fail too.

For arbitrary cyclic orders at the vertices of $`K_n`$, let $`C`$ and $`U`$ count crossing and unrealizable four-sets. The [main proof](proof.md) establishes, for $`n\ge4`$,
```math
Z(n)\le C+\left(\frac{22107}{8050}-\frac{32970}{8050n}\right)U.
```
Here $`22107/8050=11/4-61/16100`$. The [optimization theorem](OPTIMUM.md) gives a second bound
```math
Z(n)\le C+\left(2.74621001901-\frac{4.09}{n}\right)U.
```
Use the smaller weight at each order. In particular **$`C+2.74621001901\,U\ge Z(n)`$** for every $`n`$, including trivial smaller orders. The best earlier constant we found is 11/4, in Sniper's notes, and we found no earlier constant below it.

**Where earlier work is better.** For $`5\le n\le26`$ a [finite-order formula in Sniper's notes](https://github.com/FlareZ123/sniper/blob/5cb107a97ce1c7d83da31ec465802ae5e8f6e0da/problems/archdeacon-rotation-systems/im-results/colored-cofilling-agent43.md) gives a smaller weight than either bound above. Ours is smaller from $`n=27`$ on. Weight 1, the conjecture itself, is proved for $`n\le10`$ by [Chikkatur and Zeng](https://arxiv.org/abs/2609.11599) and claimed for orders 11 and 12 in Sniper's notes. Sniper's notes also give smaller weights for special classes, for example when the unrealizable four-sets are sparse or share a vertex.

The argument uses [Schaefer and Štefankovič's independent odd crossing theorem](https://arxiv.org/abs/2611.21516) and builds on [Sniper's root correction](https://github.com/FlareZ123/sniper/blob/main/problems/archdeacon-rotation-systems/im-results/oriented-edge-root-agent118.md). The parity reduction, the first of our four rules, five-point flag inequalities and squares that use the minority position all appear in earlier work, mostly in Sniper's notes. What we did not find earlier is a correction rule that depends on the minority position, the four-rule mixture, or its certificate. An odd four-set has one adjusted orientation sign different from the other three. We use the position of this minority sign to decide when to replace a fair random correction by a deterministic one. A mixture of four rules and three sums of squares yield the bound. A distribution on seven local profiles certifies the optimal leading constant **within the specified family of five-set inequalities**.

## Verification

* [Python integer certificate](certify.py) checked all 7,776 labelled systems on five vertices. [Lean 4.33.1](Local.lean) independently verified the rational proof's local inequality after normalizing the first row. The global proof is on paper.
* [Rational intervals](optimize.py) certify the sharper optimization theorem. [CHECKS.md](CHECKS.md) gives the commands and encoding. No numerical solver or order-11 computation is a premise.
* Prior work was searched on 22 December 2026 in the arXiv listings, the papers citing the four main sources, and the public branches, pull requests and notes of Sniper. Private, deleted or unindexed work cannot be excluded.

## Open and failed

The full conjecture with coefficient one remains open. No counterexample is claimed. The ordinary real support method needs three coordinates per odd set, and direct trimming breaks its orthogonality identity in small examples. See [DIAGNOSTICS.md](DIAGNOSTICS.md) and [CONJECTURES.md](CONJECTURES.md).
