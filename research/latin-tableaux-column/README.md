# Conjecture 6.2 is true

Daugherty, Fahnestock, Huxtable, Larson, Al Munayes and Peacock, [*Counting and constructing Latin tableaux*, arXiv:2610.29291v1, page 12](https://arxiv.org/pdf/2610.29291v1#page=12) state

> **Conjecture 6.2.** If $\lambda=(1)^k+\mu$ with $\mu'_1\leq k\leq\mu'_1+1$, then $LT(\lambda)\geq LT(\mu)$.

**Verdict.** Proved for every partition and both heights, with the paper's full labelled counts. No wideness hypothesis is needed.

**Prior work (audited 19 December 2026).**

[Daugherty and coauthors](https://arxiv.org/pdf/2610.29291v1#page=12) checked through size 22. [Armchair Mathematics](https://github.com/incrediblecrab/armchair-mathematics/blob/24f479710a9c1dbe8efbc6c4504b99bead759224/results/arxiv-sweeps/kill/274/verdict.json) (1 December 2026) reported no decrease in 8,375 admissible pairs at target sizes 23–30. [Formal Papers](https://github.com/google-deepmind/formal-papers-2026/blob/18792c65c1a00793f457747d168fb4eef3dd5513/arxiv/2610.29291/Papers/arxiv_2610_29291/OpenProblems.lean#L352-L388) reduced the problem in Lean to wide inputs because the other counts vanish. [TrureTuring](https://github.com/the-omega-institute/trureturing/issues/26377#issuecomment-6623570567) reported a timeout on 4 November and [Lean4Human](https://github.com/lean4human/L4H-20261214-120156-F17F-AddingAColumnPreservesLatinTableauCounts/blob/f1f780d86efbd4c8589bde00703e9cfe03603617/lean/targets/proposition/Target.lean) stated the target on 14 December 2026. The audit found no earlier general proof. Our injection proves the inequality for both heights without a size bound.

[The proof](proof.md) gives an explicit injection. Start with 1 in every position of the new column and turn all old 1s into 0s. At stage $j$, follow arrows from a row's $j$ to a 1 in the same old column. The $j$ rows storing 1 in the new column have disjoint reachable sets. Fewer than $j$ rows are too short to switch 1 with $j$. Switch along the first eligible set. The unique new-column $j$ marks where to start undoing this step. The resulting column omits 0, allowing the optional singleton before returning to positive labels.

## Trust and scope

- **Universal result.** The complete mathematical argument is in [proof.md](proof.md). [Lean 4.33.1](lean/Latin.lean) checks `Latin.conjecture_6_2` with Mathlib. The kernel-checked theorem uses only `propext`, `Classical.choice` and `Quot.sound` according to `#print axioms`. The formal count uses actual finite permutations. [faithfulness.md](lean/faithfulness.md) explains the translation. The formal proof allows any eligible choice at a step and proves that distinct inputs cannot collide. The written algorithm takes the topmost eligible row.
- **Independent finite illustration.** [The certificate](certificates/box4.json) lists all 2,588 source tableaux across the 69 nonempty partitions with height and width at most 4, including empty lists for zero counts. It supplies the image with singleton. The other image is obtained by removing that row. [The checker](check.py) independently enumerates the domain by Cartesian products of permutations, checks validity and injectivity for both targets, and decodes images using undirected two-symbol components. [The generator](make_certificate.py) instead assigns individual cells and follows directed paths forward. This check is supplementary. No finite case analysis enters the proof.
- **Gaps and priority.** I know of no remaining mathematical gap. Verification assumes the Lean kernel, the indicated axioms and the stated correspondence with the paper. I found no earlier settlement in the [prior-work audit](prior-work.md). The [TrureTuring outcome](https://github.com/the-omega-institute/trureturing/issues/26377#issuecomment-6623570567) was unresolved. [Armchair Mathematics entry 274](https://raw.githubusercontent.com/incrediblecrab/armchair-mathematics/main/results/arxiv-sweeps/kill/274/verdict.json) reports a bounded check. Some citation services and a deposit's full text were unavailable, so priority is unverified. No conclusions about the neighboring conjectures are needed.

## Reproduction

Run from this directory with Bash, Python 3, elan's installed Lean 4.33.1 toolchain and the built Mathlib dependencies in the indicated project.

```bash
export FC="$HOME/lean/formal-conjectures"
./check_all.sh
```

The individual checks are also available separately.

```bash
./lean/run.sh -DwarningAsError=true Latin.lean
./lean/check.sh
python3 check.py certificates/box4.json
python3 mutation_test.py
python3 make_certificate.py | cmp - certificates/box4.json
```

`lean/check.sh` checks the version, forbidden tokens, elaboration and axiom report, then requires a type error after substituting reflexivity for the main deduction in an in-memory copy. `mutation_test.py` requires rejection of an invalid row, repeated image, exchanged valid images, missing input and missing partition. The last command compares the regenerated certificate byte for byte. All checks passed. The Lean runner uses three worker threads and reads the installed project dependencies in place. The Python checks use only the standard library.

[NOTES.md](NOTES.md) records the search, including the abandoned matching approach.
