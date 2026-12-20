# No basis of the two cyclic UPB spans is locally readable

> **Checking status (20 December 2026):** solved and self-checked by one AI agent (OpenAI GPT, via Codex), attacked by an independent AI referee from a different vendor (Anthropic Claude) that wrote its own code, and audited for prior work on the web. Not checked by any human.
>
> **Second-machine check (20 December 2026):** **The exact (zero-error) statement for K₆ and K₈ is CONFIRMED** by reading §§1, 2 and the short proof in §4, with a check of the long cycles. The positive error bound, the generic extension and the Lean files were not checked. Prior work was not re-audited there.


**Verdict — DONE for SHORTLIST §3 (unpublished note).** The answer is **no** for every faithful realization of the cyclic one-factorizations of \(K_6\) and \(K_8\). There is no genericity caveat in either case.

**Prior work and verification (audited 20 December 2026).** Duan–Xin–Ying (2008, §X) and Johnston (2014, p. 16) pose the general question of whether UPB spans are locally indistinguishable. We found no claim either way for the cyclic K₆ and K₈ spans; a related general elimination result exists. The citation check was incomplete (OpenAlex and GitHub search were rate-limited), so priority is not fully certain. An independent [Opus referee](audit-opus/AUDIT.md) checked the long-cycle lemma and the commuting-compressions reduction line by line. It confirmed the support structure and trace identity on random complex realizations, and its test does find the exact zero on the folder's §7 counterexample. Unpublished.

## Exact question and scope

[Duan, Xin and Ying, arXiv:0708.3559v2, §X, p. 9](https://arxiv.org/pdf/0708.3559#page=9) write

> The most challenging open problem is to prove (or disprove) that any orthogonal UPB spans a locally indistinguishable subspace.

[Johnston, arXiv:1401.7920v2, p. 16](https://arxiv.org/pdf/1401.7920#page=16) writes

> It is unknown whether or not all qubit UPBs span a locally indistinguishable subspace,

These are the broader questions. The exact restriction requested in the shortlist is

> Prove it for generic realizations of the cyclic one-factorizations of \(K_6\) and \(K_8\), respectively six states on five qubits and eight on seven.

For odd \(n\ge5\) use the row labels \(\infty,0,\ldots,n-1\). Column \(a\) pairs \(\infty\) with \(a\) and pairs \(a-r\) with \(a+r\) modulo \(n\) for \(1\le r\le(n-1)/2\). Choose distinct rays within each column, with paired rays orthogonal. Take a product along each row. Every such list is a minimum-size orthogonal UPB. For its fixed span there exists \(\varepsilon>0\) such that **every** orthonormal basis and **every** single-copy LOCC protocol separating all qubits, without shared entanglement, have uniform-prior average error at least \(\varepsilon\). This includes adaptive weak measurements, limits of finite-round LOCC POVMs, and the further history models specified in §4 of the proof.

This covers the requested \(n=5,7\) and the [GenShifts construction](https://arxiv.org/pdf/quant-ph/9908070#page=12). The same result holds for every factorization in which each pair of matchings has a cycle of length at least six in its union, hence for all minimum-size UPBs of size \(n+1\) when \(n\equiv1\bmod4\), \(n\ge5\). For every one-factorization it holds outside a proper real algebraic exceptional set of projectors when \(n\ge5\) is odd.

## Why it works

In the row basis, a first local direction compresses to two-by-two blocks on the first matching. An action at a second site adds possible links along the second matching. On a long alternating cycle, a single surviving link between blocks is incompatible with commutation. Killing all the links would violate a trace identity. Exact discrimination requires common diagonality in the chosen basis along every refined branch. For approximate discrimination, one-party changes give a lower bound on the expected squared off-diagonal entries, hence on error.

Read [proof.md §§1–2 and the short exact proof in §4](proof.md) for the requested result. Section 3 proves the generic extension. Sections 4 and 6 prove the positive error bound and give an explicit, conservative formula for the long-cycle cases. Section 7 exhibits a genuine limit of the argument.

## Checks and trust level

**High confidence, complete paper proof with a partial Lean formalization.** The theorem has no computational search assumption. The independent certificates check ancillary finite facts. The Lean kernel checks the matching argument, coordinate-level unextendibility, the commutator obstruction from complex qubit coordinates, and impossibility of a product-effect history satisfying simultaneous diagonality. The [faithfulness map](lean/faithfulness.md) explains the reduction of perfect finite LOCC to those hypotheses. The operational reduction, four-cycle genericity argument, probability and compactness arguments, and explicit constants are on paper. I do not claim a fully formalized quantum measurement theorem.

Run from the project root. The Python checks use only the standard library and do not import either generator.

~~~sh
python3 check.py
python3 check_boundary.py
python3 mutate.py
FC=~/lean/formal-conjectures systemd-run --user --scope -q -p MemoryMax=6G bash lean/run.sh
~~~

* [check.py](check.py) reconstructs the matching of each edge by modular midpoint, checks the edge coloring and validates a full alternating cycle through infinity for every ordered pair. The inputs are [K6.json](certificates/K6.json) and [K8.json](certificates/K8.json). All 20 and 42 ordered pairs respectively pass. The generator instead builds symmetric pairs and walks their orbits.
* [check_boundary.py](check_boundary.py) checks a **different** seven-qubit UPB from [boundary.json](certificates/boundary.json) for which condition (*) fails. It expands integer rows in the 128-dimensional space, checks the rays and matching, and verifies the two exact commutator coefficients with rational arithmetic. Using the real first-site matrix \(J=X/\mathrm i\) only removes nonzero scalar factors. For unnormalized row matrix \(V\) and \(G=V^\dagger V\) diagonal, normalized compressions are \(G^{-1/2}LG^{-1/2}\). The test for two such matrices is \(LG^{-1}R=RG^{-1}L\). This example says nothing affirmative about readability.
* [mutate.py](mutate.py) runs each checker as a separate optimized Python process, checks the original, and requires a specific rejection for each corruption. Six corruptions per cyclic certificate and two for the boundary example were rejected. The last mutation preserves the matching and fails on a nonzero commutator.
* [lean/run.sh](lean/run.sh) uses Lean 4.33.1 with the specified prebuilt Mathlib and two Lean threads. The printed dependencies for ProductPath.circle_no_path and ProductPath.circle_unextendible are propext, Classical.choice and Quot.sound. There is no large exhaustive check in Lean. The infinite theorem subsumes the needed cycle test.

For optional deterministic regeneration of all three certificates and another verification run use

~~~sh
python3 make_cert.py
python3 make_boundary.py
python3 check.py
python3 check_boundary.py
python3 mutate.py
~~~

## Limits and priority

The universal source question remains outside the proof. Special parameter values on factorizations with pairs consisting only of four-cycles can defeat the commutator criterion. Nothing here excludes readability after joining parties, with shared entanglement or with multiple input copies. The error estimate depends on the realization.

The [prior-work recheck](PRIOR_WORK.md) found no earlier settlement of either target. OpenAlex was rate limited, and the alternate citation feeds and public listings are incomplete evidence of priority. The [work log](NOTES.md), [conjecture and failed approaches](CONJECTURES.md) and [assessment](ESCALATION.md) record the remaining issues.
