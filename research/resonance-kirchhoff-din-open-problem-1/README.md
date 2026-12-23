# Resonance-weighted Kirchhoff index: Din's Open Problem 1 fails at four rings, and starphenes for all arm lengths

> **Checking status (21 December 2026):** found and self-checked by one AI agent (OpenAI GPT, via Codex), then attacked by an independent, deliberately hostile AI referee from a different vendor (Anthropic Claude) with its own exact-rational code, plus a web prior-work audit. **Re-checked on our other machine** (21 December 2026) by a separate AI run with its own code. Its values equal every index in Din's Table 1 and all eight acenes in Table 4 there, which confirms the definition against the paper. It reproduced the exact h = 4 ranking, the h = 5 minimum and the acene ranks through h = 9 (h = 6–9 in floating point, with the two smallest compared exactly), confirmed formula (3) on 34 triples, and rebuilt the Lean. The maximum theorem and the six-state formula were read but not refereed. Not checked by any human.

**What this shows (21 December 2026).** These results concern the resonance-weighted (Pauling-weighted) Kirchhoff index RKf_p of [Qamar Din (MATCH 97 (2027) 561–588)](https://match.pmf.kg.ac.rs/electronic_versions/Match97/n2/match97n2_561-588.pdf#page=25): each edge's conductance is its probability of lying in a uniformly random perfect matching, and the index sums effective resistances over all vertex pairs.
- **Open Problem 1 is false.** It reads: "For every h ≥ 3, the linear acene A_h minimizes the resonance-weighted Kirchhoff index over B_h", where B_h is the family of catacondensed benzenoids with h hexagons. It holds at h = 3, where anthracene's 2243/5 is below phenanthrene's 12057/26. It **fails at h = 4**: the minimum is [4]helicene (benzo[c]phenanthrene) at 39115379/43035, then chrysene at 39225971/43035, then tetracene A_4 at 7547/8, so A_4 ranks only third of five. [5]Helicene is the minimum at h = 5, a branched system is the minimum from h = 6 to 9, and A_h stays mid-ranked throughout. All of this is exact rational computation over every member of B_h for h ≤ 9, where B_h means systems that lie in the hexagonal lattice without overlap (36, 118, 411 and 1489 of them for h = 6 to 9). If overlapping helicenic systems such as [6]helicene are also counted (37, 123, 446 and 1689), the minimiser is unchanged through h = 7 and is a different, still branched, system at h = 8 and 9. A_h then ranks 22nd, 65th, 257th and 1044th for h = 6 to 9.
- **Starphenes, answering Din's question §8(2) for one branched family.** For a central hexagon with three straight acene arms of any lengths a, b and c (zero allowed), RKf_p is given by a finite continuant: a sum of products of 2×2 matrices, computable in linear work. Each pair resistance also has a formula, and that per-pair version is checked in Lean. It is an explicit evaluation, not a closed rational expression.
- **Maximum.** An [eventual maximum theorem](maximum.md) has a paper proof that nobody has refereed: for all sufficiently large h, the balanced starphene is the unique maximiser. Exact checks also find it is the unique maximiser over all of B_h for h = 4–9, and among starphenes up to h = 40.  **Update, 22 December 2026:** a [later page](../kirchhoff-maximum-all-sizes/README.md) proves this for every h ≥ 3. Two separate AI referees have read that proof.

**Prior work.** The audit found no independent counterexample, ranking or starphene formula.

**Verification.** An independent [Opus referee](audit-opus/AUDIT.md) enumerated every catacondensed benzenoid for h ≤ 9 (counts 1, 1, 2, 5, 12, 36, 118, 411, 1489) and computed RKf_p exactly. It matched the starphene formula on 224 triples and the pair formula on 4,661 pairs. The Lean builds with standard axioms. A second AI reader (Claude) checked the page again on 23 December 2026: it read all the proofs by hand and, with its own program, recomputed every system through h = 9 and formula (3) on 38 triples. It read the Lean files but did not rebuild them. Its corrections are included.

**Verdict — DONE.** [Proof, equations (1)–(3)](proof.md) gives a finite sum with three products of two-by-two matrices. It takes linear arithmetic work in the total number of rings. A second formula, (7), gives every individual pair resistance and has been checked for arbitrary lengths in Lean 4.

## Exact question and scope

Qamar Din, [MATCH 97 (2027), 561–588, §8(2), p. 586](https://match.pmf.kg.ac.rs/electronic_versions/Match97/n2/match97n2_561-588.pdf#page=26), asks

> (2) Extend the linear-acene formula in Theorem 13 to other catacondensed chains, especially helicene-type and branched families.

We take the following precise problem. For all positive integers $a,b,c$, attach straight runs of $a,b,c$ additional hexagons on alternate edges of a central hexagon. Compute the sum of effective resistances over all unordered distinct vertex pairs, taking each edge's conductance to be its inclusion probability under the uniform perfect-matching distribution. **Both formulae solve this for all such triples**, even allowing zero-length runs. The source calls the index *resonance-weighted*. The citation here is to the journal paper. No Din arXiv version was located.

For example, $K(1,1,1)=15921/14$ and $K(2,2,2)=2224382712719/278995905$. The proof isolates the three central joins. Each occurs in the same single exceptional matching. Their currents have just one free common shift, which explains the scalar correction coupling the arms.

## Additional results

* [A general finite product](general.md) on a tree of edge-fused hexagons with pairwise disjoint fusions per cell uses six states per shared edge. It allows arbitrary turns and branches, including helicene-type chains interpreted as abstract graphs.
* **Din §7 Open Problem 1 is false.** At $h=4$ the two-turn chain with centers $(0,0),(0,2),(-3,3),(-6,2)$ in [proof.md §4](proof.md) has $`K=39115379/43035<7547/8=K(A_4)`$. A zigzag chain also beats the straight chain. The actual minimizers at general size remain open here.
* [An eventual maximum theorem](maximum.md) (paper proof, not refereed) states that for all sufficiently large $h$ the unique maximizer up to isomorphism over catacondensed benzenoids is the balanced starphene with arms differing by at most one. The maximum is $32h^5/243+O(h^4)$. This proof does not yield an explicit threshold or resolve the maximum for every smaller $h$; the [later page](../kirchhoff-maximum-all-sizes/README.md) does.

## Prior work and trust

[Din, Theorem 13](https://match.pmf.kg.ac.rs/electronic_versions/Match97/n2/match97n2_561-588.pdf#page=19) gives the straight acene result. [Fowler et al., §7(iii)](https://eprints.whiterose.ac.uk/id/eprint/117226/1/AcceptedMs.pdf#page=7) already give the starphene count and key edge frequencies. [Chou, Li and Witek, Eq. (22)](https://match.pmf.kg.ac.rs/electronic_versions/Match68/n1/match68n1_31-64.pdf#page=9) give the total via the ZZ polynomial and cite older work. I found no earlier solution for this resistance sum. There is no claim of certified novelty.

| Claim | Evidence and scope |
|---|---|
| All-length starphene formula | Complete paper proof. Lean proves the pair-sum formula `Star.starphene` from edge-cover constraints and variational resistance. The proof connecting those representations to Din is in [faithfulness.md](lean/faithfulness.md) and [proof.md](proof.md). |
| Compressed formula (3), general tree formula, eventual maximum | Paper proofs. These statements have not been separately formalized. Exact small-case tests exercise both implementations. The maximum proof uses no empirical cutoff. |
| Four-ring counterexamples | Exact verified certificates. Python checks geometry and grounded inverses. Lean kernel computations check matching data, inverses and inequalities for the literal labeled edge lists. The connection to the graph-theoretic claim is given on paper. |
| Finite star tests and conjecture evidence | Independent exact Python verifier with negative tests. These checks are supplementary to the proof. See [CONJECTURES.md](CONJECTURES.md). |

The Lean axiom audit for the main theorem reports only `propext`, `Classical.choice`, `Quot.sound`. Closed witness checks use `decide +kernel`. Nothing here has had external referee review.

## Reproduction

Use Bash, Python 3.10+ with only the standard library, and the installed Lean 4.33.1 / Mathlib environment that `FC` points to (a project with Mathlib already compiled). From this directory the complete offline check is

```sh
FC=~/lean/formal-conjectures bash run_checks.sh
```

The [check log](audit/check.log) records a clean run. To repeat individual checks use

```sh
python3 formula.py | cmp - certificates/stars.json
python3 explore.py | cmp - certificates/chains.json
python3 emit.py | cmp - lean/Certificates.lean
python3 check.py
python3 general.py
python3 mutate.py
FC=~/lean/formal-conjectures bash lean/check.sh
```

* [formula.py](formula.py) exports `star(a,b,c)`, returning the matching count and exact fraction. [stars.json](certificates/stars.json) rows are $[a,b,c,M,\text{numerator},\text{denominator}]$. Coverage is all 53 sorted positive triples through total 12 plus the four cases of Din's Table 1, including the two three-ring systems.
* [explore.py](explore.py) uses face gluing, endpoint deletion counts and the shifted full Laplacian of Din's (7) for [chains.json](certificates/chains.json). [emit.py](emit.py) renders literal Lean data.
* [check.py](check.py) imports no producer. It builds polygons directly on the lattice, enumerates matchings and checks an integer grounded-inverse identity before summing pair forms. [general.py](general.py) evaluates the six-state expression with both input orders. [mutate.py](mutate.py) requires a clean pass and seven specific rejections on corrupted files.
* [lean/check.sh](lean/check.sh) rebuilds all proofs locally, prints axiom dependencies and requires rejection of a corrupted inverse scale. The FC directory is used read-only.
* For an optional online repetition of bibliographic queries, see [audit/refresh.sh](audit/refresh.sh). [NOTES.md](NOTES.md) and [ESCALATION.md](ESCALATION.md) record the work and the proposed follow-up.
