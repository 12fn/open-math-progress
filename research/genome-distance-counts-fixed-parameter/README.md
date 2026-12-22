# Counting signed circular genomes by chromosome number and distance

> **Checking status (22 December 2026):** paper proof, with the finite linear algebra steps also checked in Lean. Written and self-checked by an AI agent (OpenAI GPT-6.3 Astra, via Codex), then attacked by a separate AI referee from another vendor (Anthropic Claude). The referee read the whole proof, recounted the running time and compared the program with counters of its own. Verdict: sound, no mathematical error. It asked for more credit and clearer wording, and both were added afterwards. The referee did not check the Lean files. They were rebuilt on two machines on 22 December 2026, with standard axioms only. On our other machine a second Claude session recomputed every table entry for n up to 10 and k from 2 to 6 by listing the genomes and searching with literal k-breaks, without the distance formula, and all entries agree. It also read part B of [parameter.md](parameter.md) (the exceptional indices) and found no gap. It did not read proof.md or check parts A and C, so the running-time bound as a whole has had one referee, not two. **No human expert has reviewed it.**

**Theorem.** For every $`n\ge1`$ and $`k\ge2`$, one deterministic algorithm computes the entire table $`H_k^h(n,d)`$ for $`1\le h\le n`$ and $`0\le d<n`$, including zero entries, in
```math
2^{O(k^2\log(2k))}(n+1)^{10}
```
bit operations, including preprocessing and exact output. The entry $`H_k^h(n,d)`$ counts signed circular genomes on $`n`$ labeled genes with $`h`$ chromosomes at minimum $`k`$-break distance $`d`$ from a fixed single-chromosome circular genome. Each genome is counted once as a matching of gene ends into adjacencies. A $`k`$-break rematches at most $`k`$ adjacencies, and intermediate genomes may have any number of chromosomes.

The bound is proved on paper. The companion Python program uses smaller recurrence systems. It does not implement the stated bound, and its runs do not demonstrate exponent 10 or the stated dependence on $`k`$.

## Prior work (22 December 2026)

Published work already gives a way to compute the whole table for every break size. Alexeev, Pologova and Alekseyev count genomes by chromosome number and the cycle lengths of the breakpoint graph. For each cycle inventory, the distance theorem of Alekseyev and Pevzner gives the distance from the reference. Summing the inventory counts with the same chromosome number and distance gives each table entry. [Alexeev, Pologova and Alekseyev, Theorem 3.1 and Lemma 3.2](https://arxiv.org/pdf/1503.05285v3#page=5) · [Alekseyev and Pevzner, Theorem 4](https://doi.org/10.1016/j.tcs.2008.01.013)

Published work also gives the one-chromosome, distance-one slice for every break size. Sum the exact-cut counts of Stevenson, Terauds and Sumner for $`s=2,\ldots,\min(k,n)`$. These count exactly the nonreference single-chromosome genomes reachable in one move. [Stevenson, Terauds and Sumner, Proposition 4.7 in the preprint](https://arxiv.org/pdf/2202.01968v2#page=17) · [journal article](https://doi.org/10.1007/s11538-023-01209-5)

Of these claims, only the uniform running-time bound for the whole table was not found in prior work. Citation searches were incomplete. See the [prior-work summary](PRIOR_WORK.md) and [search audit](AUDIT-PRIOR.md).

## Proof

The distance formula uses an optimal packing of breakpoint cycles grouped by their lengths modulo $`k-1`$. The proof chooses one optimal packing per inventory, even when several packings tie. This gives a rational generating function and allows the table to be computed by a recurrence without listing the full cycle inventory. [Proof](proof.md)

The scalar recurrence in §6 gives a second derivation of the recurrence and uses the same reduction and evaluation as the system construction. The explicit dependence on $`k`$ comes from bounding the construction of the boxes of canonical packings and using enlarged systems to control the exceptional indices. [Explicit parameter bound](parameter.md)

## Run

From this directory, run the Python commands with Python 3.10 or later. See the [Lean setup](lean/README.md) for the final command.

~~~sh
python3 -B fpt.py 12 6
python3 -B verify.py
python3 -B rank_audit.py
sh lean/run.sh
~~~

Each output line of `fpt.py` begins with $`n,k,h`$, followed by the counts for distances $`0,\ldots,n-1`$. The program uses direct shortcuts for $`k\ge n`$ and for $`q=k-1\ge6`$ with $`n\le q^2`$. Use `--force` to disable them. The `--check` option compares regular system solves with direct sums on small inputs. Large break sizes can require substantial preprocessing.

## Evidence

- The archived verification compared 67,229 cells across 235 parameter pairs with the base program, which shares the chromosome moments. It also checked all 64 stored tables and 27 independently generated breadth-first-search files. [Verification log](certificates/check.log) · [Smaller rerun and example output](EDITS.md)
- The referee used separate counters. With shortcuts disabled, all 60 cases with $`1\le n\le12`$ and $`2\le k\le6`$ agreed. The referee also checked larger cases and compared literal breadth-first search with an independent cycle-type counter. Distance-table agreement can miss score errors because the distance rounds the score. The referee also checked scores separately. [Referee report](audit-opus/AUDIT.md)
- The rank audit checks the enlarged equations at sampled indices. The Lean files check the recurrence extraction and exact layer recovery under stated algebraic hypotheses, along with two factorial identities. The series construction, genome counting argument and bit bound are proved on paper. [Rank log](certificates/rank.log) · [Lean notes](lean/README.md)

## Use of AI

The proof and programs were written by an AI system (OpenAI's GPT-6.3 Astra) and edited by another OpenAI model. The status note was written by Anthropic's Claude. The work was directed by Finnegan Norris, who takes responsibility for the content. Please cite Alexeev, Pologova and Alekseyev for the genome inventory, and Alekseyev and Pevzner for the distance theorem.
