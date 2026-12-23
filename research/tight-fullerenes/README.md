# Tight fullerenes at every admissible order

> **Checking status (20 December 2026):** solved and self-checked by one AI agent (OpenAI GPT, via Codex), attacked by an independent AI referee from a different vendor (Anthropic Claude) that wrote its own code, and audited for prior work on the web. Not checked by any human.
>
> **Second-machine check (20 December 2026):** **CONFIRMED, Lean rebuilt.** The proof was read, including the link table and the three opposite pairs (offsets 1, 5, 6), with no gap found. An independent generator and checker, written from the prose, find the sphere tight for n = 20 and every even n from 24 to 3000. The 92 stored certificates pass, and the checker detects railroads in five-fold tubes (30, 40, 50 vertices) as a control. `Fullerene.tight_fullerene` uses the three standard axioms. The order-22 certificate was not checked separately, and the Steinitz step is on paper only. Prior work was not re-audited there.

**Prior work and verification (audited 20 December 2026).** The infinite family is [Buchstaber–Erokhovets, Construction 2.12.3](https://doi.org/10.1070/IM8665), and published computations already cover part of the range. Tight fullerenes were also known at infinitely many orders: the source paper (§4, p. 18) states that the Goldberg–Coxeter fullerenes $`GC_{k,l}`$ of the dodecahedron, on $`20(k^2+kl+l^2)`$ vertices, are tight exactly when $`\gcd(k,l)=1`$. We found no earlier proof that tight fullerenes exist at every admissible order. Our contribution is the proof that every member of the family is tight, which together with the classical "only if" settles the Deza–Dutour–Fowler conjecture. An independent [Opus referee](audit-opus/AUDIT.md) rebuilt the family from the prose: 0 railroads for n = 20 and all even n from 24 to 200, plus n = 202, 512, 1000, 2026, 4002 and 10000. Its own fullerene enumeration matches the classical counts for n ≤ 32, and it re-ran the Lean proof (standard axioms). The Steinitz/polarity step is on paper only. A second AI reader (Claude) checked the page again on 23 December 2026: it read the whole proof by hand, rebuilt the spheres from the prose with its own program for n = 20 and every even n from 24 to 1398 without finding a railroad, and recompiled the Lean theorem. Its corrections are included.

**Verdict — proved.** A tight fullerene on $`n`$ vertices exists if and only if $`n=20`$ or $`n`$ is even and at least 24.

The requested assertion appears in Michel Deza and Mathieu Dutour, [*Zigzag Structures of Simple Two-faced Polyhedra*, arXiv:math/0212352v2, §7, p. 29](https://arxiv.org/pdf/math/0212352v2#page=29). The sentence reads, with mathematical typography restored,

> It was conjectured in [DDF02] that for any even $`n\ge 20`$, $`n\ne 22`$, there exists a tight $`5_n`$.

This is the ordinary pentagon–hexagon problem. It includes the dodecahedron. It excludes all railroads, including self-intersections, and imposes no condition on the simplicity or number of zigzags. No isolation of pentagons is required.

## Proof and trust level

**High confidence.** [The paper proof](proof.md) is independent of computation. A six-triangle disc grows two triangles at a time, then closes with a second copy of the first disc, placed by the label map $`x\mapsto m+1-x`$. Dualizing gives the required order. At each middle hexagon the three opposite pairs have label offsets ±1, ±5 and ±6. Neither end hexagon can pass straight between hexagons. Thus a railroad would have a least label and would be forced to visit a smaller one. The same construction handles all the small orders. A separate argument proves the familiar nonexistence at 22.

[Lean 4.33.1](lean/Tight.lean) proves the conjectured existence for all orders in the [dual rotation-system model](lean/Sphere.lean). Its theorem is `Fullerene.tight_fullerene`. The clean run reported exactly `propext`, `Classical.choice` and `Quot.sound`. The bounded cases use `decide +kernel`. See [faithfulness.md](lean/faithfulness.md) for the interpretation. The bridge to a convex polytope, including Steinitz and polarity, is on paper. The converse order restriction is also on paper. I do not claim those parts are formalized.

The independent [sphere checker](check.py) accepts 92 explicit triangle certificates covering 20, every even order from 24 through 200, 512 and 2026. It reconstructs the primal graph and tests the opposite-edge relation for cycles. The [order-22 checker](check22.py) verifies an independent disc impossibility certificate. The [Python](mutate.py) and [Lean](lean/Mutation.lean) mutation tests passed. One substitution is a genuine cubic fullerene of the right order with a railroad. [Verification details](verification.md) give both soundness arguments.

## Reproduction

Run in Bash from this directory. Python checks require only Python 3 and its standard library.

```bash
sha256sum --check cert/SHA256SUMS
python3 -B check.py
python3 -B check22.py
python3 -B mutate.py
```

To regenerate both certificates and compare with the stored [SHA-256 manifest](cert/SHA256SUMS), run

```bash
python3 -B construct.py --suite
systemd-run --user --scope -q -p MemoryMax=6G python3 -B exclude.py
sha256sum --check cert/SHA256SUMS
```

To generate and check one order, substitute that even order for 2026 in

```bash
python3 -B construct.py 2026 | python3 -B check.py -
```

For the kernel checks, point `FC` at a Lean project with Mathlib already compiled. The [runner](lean/run.sh) compiles the definitions afresh, checks the general theorem and the mutation theorem, and prints their axiom dependencies.

```bash
FC=~/lean/formal-conjectures systemd-run --user --scope -q -p MemoryMax=6G bash lean/run.sh
```

## Prior work and limits

[The recheck](PRIOR_WORK.md) found a close published construction in [Buchstaber–Erokhovets, Construction 2.12.3, p. 936](https://doi.org/10.1070/IM8665). It describes the one-hexagon increment and the opposition of consecutive steps. I found no earlier resolution of the all-orders tightness assertion, including the other two directions and possible self-intersections. I make no claim of priority. The search has coverage gaps, particularly rate-limited citation services and restricted book access.

See [NOTES.md](NOTES.md), [CONJECTURES.md](CONJECTURES.md) and [ESCALATION.md](ESCALATION.md) for the log and assessment.
