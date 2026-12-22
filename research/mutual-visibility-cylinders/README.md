# Conjecture 2.6 is true


**Standalone repository with a draft paper:** [12fn/mutual-visibility-cylinders](https://github.com/12fn/mutual-visibility-cylinders).
Korže and Vesel, [*Mutual-visibility sets in Cartesian products of paths and cycles*, arXiv:2309.15201v1, p. 9](https://arxiv.org/pdf/2309.15201v1#page=9), [Results in Mathematics 79, 116 (2024)](https://link.springer.com/article/10.1007/s00025-024-02139-x), state

> Conjecture 2.6. If $t\ge12$, then $`\mu(P_s\square C_t)=\min\{3s,2t\}`$.

**Verdict — proved.** This holds for every positive path order $s$. The entire requested range $t\ge18$, $3\le s\le t-2$ has a uniform proof without finite exceptions or a search. We also reprove the upper bound, cover the other heights, and certify the already reported circumferences $12$ through $17$.

**Prior work (audited 19 December 2026).** Korže and Vesel already prove the upper bound (Proposition 2.1), the cases s ≤ 2 (with Di Stefano, Lemma 2.8, for s = 1) and s ≥ t − 1 (Theorem 2.4), and report equality for 12 ≤ t ≤ 17. New here: the remaining range t ≥ 18, 3 ≤ s ≤ t − 2, by a uniform proof, and a single Lean theorem covering the whole conjecture. No other claim found. Details in [PRIOR_WORK.md](PRIOR_WORK.md).

The [paper proof](proof.md) describes what a blocked monotone path forces on opposite sides of its rectangle. Two ordered families of triples make these obstructions impossible. At either critical height the only other rows needed are a possible middle row and a possible final singleton. Shorter cylinders take a prefix of full rows and taller ones add empty rows.

**Trust level — kernel-checked with a separate paper proof and independent finite checks.** The final theorem [`Cylinder.Graph.korze_vesel`](lean/Graph.lean) quantifies over marked sets and walks along the actual product edges. It proves both the upper bound and attainment. Lean 4.33.1 reports only `propext`, `Classical.choice`, `Quot.sound`. See the [definition mapping](lean/faithfulness.md) and [build transcript](lean/build.log). The search program and Python checker are outside the Lean proof's trust base. The graph and its walks are defined locally and the equivalence to the unrolled-path criterion is itself proved in Lean.

**Gaps and scope.** No known mathematical gap remains. The six small cases in the full result use explicit certificates with kernel reduction. The proof on the requested range needs none. I found no prior resolution in the [literature and tracker recheck](PRIOR_WORK.md). Some indexes were only partly accessible, so priority is unconfirmed. The upper bound and the previously reported ranges are due to the cited literature. The supplied scout provided a two-family starting point and small-case search code.

## Reproduce

Run from this directory. The Python scripts use only the standard library. They require no network access.

```bash
python3 -B check.py
python3 -B mutation.py
python3 -B crosscheck.py
FC=~/lean/formal-conjectures bash lean/build.sh
```

* [check.py](check.py) is standalone. It checks the six [certificates](certificates.json), all 2,471 route codes and all marked-source distances by breadth-first search. An alternate JSON file may be passed as its first argument.
* [mutation.py](mutation.py) swaps columns across two rows while preserving counts, flips a route step, and clears the mask. Each damaged copy must be rejected. The script rewrites [Reject.lean](lean/Reject.lean) with the negative tests. The build proves the Lean checker returns false on all three.
* [crosscheck.py](crosscheck.py) compares the table in the proof and the generated Lean input with the JSON. It runs the standalone distance check on the [Python constructor](construct.py) at $\lfloor2t/3\rfloor$ and $\lceil2t/3\rceil$ for every $12\le t\le75$. This is a regression test. The proof for arbitrary parameters is in Sections 2–4 and the Lean sources.
* [build.sh](lean/build.sh) recompiles all local Lean modules with the installed toolchain and prebuilt Mathlib packages under `FC`. It uses two threads and CPUs 0 and 1 by default. On machines with a different affinity mask, set `CYL_CPUS` to an allowed pair. The large-range theorem is `Cylinder.remaining` in [Main.lean](lean/Main.lean). [Complete.lean](lean/Complete.lean) combines it with the six `decide +kernel` checks in [Small.lean](lean/Small.lean). [Walk.lean](lean/Walk.lean) and [Graph.lean](lean/Graph.lean) connect that theorem to the graph statement. The three axiom reports should match the build transcript.

To print an optimal layout, run `python3 -B construct.py 13 20`, replacing the arguments with $s,t$. The output lists the marked columns of each row, starting at zero.

To regenerate the small data from the scout search, run `python3 -B generate.py --search` before the four commands above. This rewrites `certificates.json` and `lean/Small.lean`. Without `--search` the script only renders the existing JSON as Lean input. The saved certificates suffice even if a different Python version changes the random search order.

See [NOTES.md](NOTES.md), [CONJECTURES.md](CONJECTURES.md) and [ESCALATION.md](ESCALATION.md) for the work log, unresolved claims and follow-up.
