# A cubic neighbourhood design exists at order 34

> **Checking status (21 December 2026):** solved and self-checked by one AI agent (OpenAI GPT, via Codex), then attacked by an independent AI referee from a different vendor (Anthropic Claude) that wrote its own checker, plus a web prior-work audit. **Re-checked on our other machine** by a separate AI run with independently written code. It checked the order-34 design from the definition and rebuilt the Lean proof clean. It reproduced all three order-28 exclusions: both graph lists are complete, there is no completion for the girth-7 or bipartite graphs, and there is no invariant completion in any of the 16 symmetry cases. The referee did not re-verify the order-28 exclusions. Not checked by any human.

**Definition (verbatim from Forbes and Rutherford, arXiv:2409.10159v2, §1).** "Suppose G is a δ-regular graph with vertex set V of cardinality n. A regular-graph design for G with point set V and parameters k, r, λ is a collection B of blocks, subsets of V, such that: (i) Each block contains the same number of points, k; (ii) Each point occurs in the same number of blocks, r; (iii) Each pair of points that is not an edge of G occurs in precisely λ blocks; (iv) Each pair of points that is an edge of G occurs in precisely λ + 1 blocks." Their Theorem 5.2 concerns 3-regular graphs of girth at least 5 with λ = 1, and calls such an object "a design of order n".

**Prior work and verification (20 December 2026).** The prior-work audit found no settlement of order 34 for this exact problem. A cyclic family without a girth bound (Ahmed, Shehzad, Jamil and Rasheed, 2020) does not apply. An independent [Opus referee](audit-opus/AUDIT.md) checked the certificate against the definition with its own checker. The graph is connected, cubic, of girth 5. Every point lies in 12 of the 102 blocks, every one of the 51 edges in exactly 2, and every other pair in exactly 1. The checker rejected every corrupted certificate it was given, and the Lean proof re-checked. Order 28 was open when this page was written; see the update below. A second AI reader (Claude) checked the page again on 23 December 2026: it reread the source and recomputed the order-34 design, both order-28 graph lists and the order-28 cover searches (except symmetries of order two and three) with its own programs. Its corrections are included.

**Update (21 December 2026).** Order 28 has since been ruled out for this construction by an exhaustive computer search, reproduced on our other machine: see [cubic neighbourhood design spectrum](../cubic-neighbourhood-design-spectrum/README.md). The order-28 statements below record what was known before that.

**Verdict.** Order **34 is settled positively**. For order **28**, this page proves three partial exclusions for neighbourhood designs. The full exclusion of 28 came later, by computer search, on the [companion page](../cubic-neighbourhood-design-spectrum/README.md).

In [Forbes and Rutherford, *A construction for regular-graph designs*, arXiv:2409.10159v2, Theorem 5.2, p. 9](https://arxiv.org/pdf/2409.10159v2#page=9), the exact exception clause is

> except for n ∈ {16, 22} and except possibly for n ∈ {28, 34}.

Published version: A. D. Forbes and C. G. Rutherford, *A construction for regular-graph designs*, J. Combin. Des. 33 (2025), no. 11, 409–417, [doi:10.1002/jcd.21997](https://doi.org/10.1002/jcd.21997).

This removes 34 from the possible exceptions for the construction of §2. I make no independent claim here about the other orders in that theorem.

## What is proved

* A connected simple cubic graph of girth at least five on 34 vertices admits 68 four-sets which, together with its 34 closed neighbourhoods, give 102 distinct blocks. Every point occurs 12 times. The 51 edges occur twice each, the 510 other pairs once each. An order-four permutation preserves the design. The [proof](proof.md) includes a compact construction and a table for checking it by hand. The [expanded certificate](cert/34.txt) gives the order, then 51 edges and 68 remainder blocks, on labels 0 through 33.
* At 28, any design whose blocks include all 28 closed neighbourhoods (the construction of §2) must have a connected, **nonbipartite** graph of girth **five or six**, and its **full block set must have trivial automorphism group**. Designs that do not contain the closed neighbourhoods are not covered. These are joint necessary conditions. A graph automorphism can fail to preserve the additional blocks, so graphs with symmetry have not all been ruled out. The order-28 exclusions do not constitute an unrestricted nonexistence proof.

| Order-28 test | Scope checked | Result |
|---|---|---|
| Symmetry of the completion | All possible prime-order actions, including fixed points | No invariant completion |
| Girth at least seven | All 21 graph types, unrestricted blocks | No completion |
| Bipartite | All 11,416 graph types including disconnected graphs | 11,228 eliminated by integer inequalities, 188 by exhaustive cover |

Both lists agree with earlier counts. [Meringer's table](https://www.mathe2.uni-bayreuth.de/markus/reggraphs.html) gives 21 connected cubic graphs of girth at least 7 on 28 vertices. The bipartite graphs are the incidence graphs of the symmetric configurations $`14_3`$, taken up to duality. The list here gives 21,399 configurations, the known number (OEIS A001403; see A. Betten, G. Brinkmann and T. Pisanski, *Counting symmetric configurations v3*, Discrete Appl. Math. 99 (2000), 331–338, [doi:10.1016/S0166-218X(99)00143-2](https://doi.org/10.1016/S0166-218X%2899%2900143-2)). The proofs do not use these counts.

## Trust and limits

**34.** Directly verifiable construction, independently checked in Python and in the Lean 4.33.1 kernel. The [formal theorem](lean/Order34.lean) proves the connected existence statement. Its reported dependencies are only `propext` and `Quot.sound`. See [faithfulness](lean/faithfulness.md). The orbit presentation and the auxiliary count table are checked by Python.

**28.** Computer-assisted proof, with the reductions and completeness arguments in [proof.md](proof.md). The verifiers re-enumerate the relevant finite cases or count labelled objects independently. No external census, solver, floating-point conclusion or hash uniqueness is trusted. They rely on the C++20 implementations, compiler and runtime. The two unrestricted verifiers share a dense mask cover routine written independently of the search. The symmetry verifier has its own orbit algorithm. The negative computations are not formalised in Lean.

## Reproduction

Run from this directory on Linux with a systemd user manager. Tested with Python 3.12.3, g++ 13.3, gzip, Bash and the installed Lean toolchain. The wrapper [run](run) uses the requested 6 GB systemd scope and binds to four CPUs (5–8 here). On a host with different available IDs adjust that CPU list. The proof uses only Std from the formal-conjectures toolchain, so there is no Mathlib build or dependency download.

~~~bash
export FC=~/lean/formal-conjectures
./run ./audit.sh
~~~

The [recorded audit](audit.log) completed successfully in about ten minutes on the test host. The script builds the independent checkers, checks the positive witness and Lean source, runs Lean, executes [mutations](mutate.py), and performs the three negative replays. It exits on a failed check. To run just the positive checks, use

~~~bash
python3 check.py cert/34.txt 34
python3 lean/make.py --check
(cd lean && ../run lean -j1 Order34.lean)
~~~

For the finite replays separately, use

~~~bash
for target in verify28 verify7 verifyb; do
  ./run g++ -std=c++20 -O3 -march=native -Wall -Wextra "$target.cpp" -o "$target"
done
./run ./verify28 cert/28.txt
./run ./verify7 cert/g7.txt
./run bash -o pipefail -c 'gzip -dc cert/prices.gz | ./verifyb cert/bip.txt'
./run python3 mutate.py
~~~

The compressed price stream is read in memory. The mutation tests require a specific rejection for a wrong degree, a block swap preserving replication, an altered census count, a duplicated high-girth graph, a zero price vector, a duplicated bipartite graph and the same block swap in Lean. Temporary inputs are made inside this directory.

To repeat discovery with the original search programs, run

~~~bash
./run search/reproduce.sh
~~~

This optional serial pass compares generated certificates and repeats the discovery-side searches. See [search details](search/README.md) and the [successful run log](searchrun.log). It is slower than verifying the positive result. The seeded randomized lift search, ordering of representatives and heuristic computation of separating weights may depend on the standard library and machine arithmetic. The saved certificates are sufficient for every proof. The price generator uses real-valued iteration to propose weights, but the verifier tests only the resulting integers. The gzip stream need never be written out uncompressed.

## Prior work

I found no earlier solution in the [prior-work recheck](PRIOR.md). The [arXiv history](https://arxiv.org/abs/2409.10159) still showed v2. Several index endpoints were inaccessible or rate-limited. The search does not establish priority. [NOTES.md](NOTES.md), [CONJECTURES.md](CONJECTURES.md) and [ESCALATION.md](ESCALATION.md) record the work as of 20 December 2026. The conjecture stated there, that no such graph exists at order 28, has since been confirmed by the computer search on the companion page.
