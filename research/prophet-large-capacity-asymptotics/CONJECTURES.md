# Patterns and evidence

## Proved

* The Brownian stopping ratio proposed in [TARGET.md](TARGET.md) is the common limit of both scaled losses. It applies to the realized prophet. [Proof](proof.md) §§1–6 also gives a rate.
* The estimate near 0.65 is now replaced by the certified interval $(0.648014,0.648348)$ in §§7–9.
* The symmetric-walk analogue defined in §10 tends to the same constant, with two-sided errors in (14). [walk.py](walk.py) gave $`327/512<w_{1024}\le655/1024`$ and $`659/1024<w_{4096}\le2637/4096`$. These are brackets for the walk coefficients. The second one includes the rounded 0.6437 pilot value.

## Open patterns

* **Pilot evidence only.** The inverse scaled loss decreases at $k=32,64,128$ in [TARGET.md](TARGET.md) and lies above the limiting interval there. Eventual monotone decrease and approach from above are plausible. No uniform sign of the error in the scaled limit has been proved here.
* **Pilot and finite checks only.** The walk values increase in the reported pilot and between the two certified sizes above. The two certified sizes are below the limiting interval. Monotone convergence from below for all large sizes remains unproved. The pilot and these checked sizes do not address possible parity effects.

The limit and its certification do not rely on either open pattern. No claim of an attained Brownian supremum or a next asymptotic coefficient is made.
