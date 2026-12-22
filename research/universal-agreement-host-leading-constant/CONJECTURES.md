# Patterns and evidence

## Proved here

| Statement | Evidence |
|---|---|
| The normalized ratio converges to $1/2$. | Matching constructions in [proof.md, §§2–6](proof.md). |
| The best guaranteed size at order $N$ has logarithm asymptotic to $`\sqrt{\ln N\,\ln\ln N}`$. | Inversion in Appendix B. |
| A simpler host gives the upper constant $`6+4\sqrt2`$. | Appendix A of [proof.md](proof.md). |
| Rooted agreeing transversals after reversing consecutive blocks in smaller-first order have size at most $2+\lceil\log_2 B\rceil$. | §2.1 and [Opponent.lean](lean/Opponent.lean). |
| With strict increasing and decreasing chain lengths bounded by $p,q$, at most $pq$ positions have degree above $p$ on one path. | §3 and [Incidence.lean](lean/Incidence.lean). |
| The ratio is at least $1/2-O(1/\ln\ln k)$ and at most $1/2+O(\ln\ln\ln k/\ln\ln k)$. | Uniform estimates in Appendix B. |

## Open

The proved bounds do not identify the next term. The [referee report](audit-opus/AUDIT.md) sketches a sharper form of §2.2 which gives $`q(k)\ge 1/2+(0.0667+o(1))/\ln\ln k`$, so $`q(k)>1/2`$ for all large $`k`$; a second AI referee derived it again and agrees, but it is not written out in the proof here. The true coefficient and a matching upper bound are open. We make no conjecture about them or about monotonicity. The triangular progression explains the optimal leading cost of the two constructions. No uniqueness of optimal tree shapes is asserted.

## Refuted shortcuts

Unconditional multiplication under substitution and a universal constant loss in converting unrooted to rooted agreements both fail by the counterexamples in [§5 of the earlier proof](../universal-agreement-host-growth/proof.md#5-limits-and-verification). The placement argument keeps disjoint clades, and only rooted inner agreements are grafted.
