# Cubic neighbourhood design spectrum

> **Checking status (21 December 2026):** solved and self-checked by one AI agent (OpenAI GPT, via Codex) in a deep run, then attacked by an independent, deliberately hostile AI referee from a different vendor (Anthropic Claude) with its own code, plus a web prior-work audit. **Re-checked on our other machine** (21 December 2026) by a separate AI session with its own exact-cover solver on **every** graph in the census: 825,840 of girth 5, 319,821 of girth 6 and all 21 of girth ≥ 7, with 0 covers, about 7.4·10¹⁰ nodes and 17 CPU-hours. The solver was tested on 40 planted decompositions. The same session also checked independently that the graph list is complete, and checked the order-34 witness. Not checked by any human.

**Scope, prior work and verification (21 December 2026).** For the construction of [Forbes and Rutherford (arXiv:2409.10159)](https://arxiv.org/abs/2409.10159), Theorem 5.2, which left the orders 28 and 34 open: a cubic graph of girth at least five whose closed neighbourhoods, together with a K₄-decomposition of the complement of its square, form the design. We show this exists for n ≡ 4 (mod 6), n ≥ 10, **exactly when n = 10 or n ≥ 34**. Order 28 is impossible and 34 has an explicit witness. The claim concerns this specific construction, not regular-graph designs in general. The prior-work audit found no later settlement of 28 or 34.

**Order 28** is an exhaustive, computer-assisted search over every cubic graph of girth ≥ 5 on 28 vertices that passes necessary local tests, followed by exact cover. An independent [Opus referee](audit-opus/AUDIT.md) did the following:
- re-derived every pruning rule as a valid necessary condition;
- reproduced the labelled census counts exactly by its own orbit sums;
- found no census misses in a 1.55-million-step random switch walk;
- confirmed 64 sampled graphs UNSAT with its own SAT encoding, with a positive control at order 34;
- re-ran three search intervals to identical checksums.

**Trust gap, now narrowed:** each of the 1.1 million negative verdicts was reproduced by a second, separately written program on our other machine, which also confirmed that the graph list is complete. Neither program outputs a proof certificate, and the second prunes in floating point with a tolerance tested on planted solutions. Existence for n ≥ 40 relies on Forbes–Rutherford. Unpublished.

**Order 28 is impossible.** For $n\ge10$ with $n\equiv4\pmod6$, there is a simple cubic graph $G$ of girth at least five with $\overline{G^2}$ decomposable into copies of $K_4$ exactly when
$$n=10\quad\text{or}\quad n\ge34.$$
Thus the full list of excluded admissible orders is **16, 22, 28**. The design includes every closed neighbourhood. The conclusion applies to this specified construction.

## Proof and evidence

The [proof](proof.md) gives direct arguments at 10, 16 and 22. The [order-34 witness](base/cert/34.txt) was checked again, with a [Lean proof](base/lean/Order34.lean) in the base. Existence at the admissible orders from 40 onward uses [Forbes and Rutherford, Theorem 5.2](https://arxiv.org/pdf/2409.10159#page=9).

At 28 a completion would partition 252 residual edges into 42 four-cliques. An incidence-matrix argument forces connectedness. Counting the intersections of a putative cover with small sets excludes entire families of graphs before the generation finishes. Two independent counts of labelled extensions agree for both remaining girths. A replayable exact-cover search with integer matrix inequalities removes every surviving type, allowing arbitrary graph and block symmetries.

| Girth | Graph types searched | Completions |
|---|---:|---:|
| 5, after local tests | 825,840 | 0 |
| 6, after local tests | 319,821 | 0 |
| At least 7, without local tests | 21 | 0 |

The [generation replay](generation-check.log) reproduced the two new lists byte for byte. The [batch index](index.txt) and [final checks](finish.log) account for all 5,730 intervals. The high-girth search is in [recheck.log](recheck.log). A second solver variant repeated 23,000 inputs across all 115 new files with matching negative results and node totals. See [audit](AUDIT.md).

## Verification and limits

The order-28 proof is computer-assisted and relies on the C++20 programs, compiler and runtime. Every pruning decision has an integer or combinatorial justification. Floating-point estimates propose parameters only. The graph generation was replayed in full. The second cover run was a cross-check on a subset. Verifying every search decision afresh requires a full replay. The [instructions](REPLAY.md) include a portable route from source, using `bash from-source.sh` in the extracted archive or project directory.

The prior-work check (unpublished note) found no earlier settlement of 28. Several services were inaccessible or rate-limited, so priority remains unverified.
