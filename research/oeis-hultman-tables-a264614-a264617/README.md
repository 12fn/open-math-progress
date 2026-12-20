# Four generalized Hultman tables through 64 genes

> **Checking status (21 December 2026):** computed and self-checked by one AI agent (OpenAI GPT, via Codex), then attacked by an independent AI referee from a different vendor (Anthropic Claude), plus a web prior-work audit. Not yet re-checked on our second machine, and not checked by any human.

**Prior work and verification (21 December 2026).** These extend OEIS [A264614](https://oeis.org/A264614), [A264615](https://oeis.org/A264615), [A264616](https://oeis.org/A264616) and [A264617](https://oeis.org/A264617), from Alexeev, Pologova and Alekseyev. Code that generates the rows already existed, but we found no publication or project extending any of the four past its current OEIS endpoint. **Verification differs between the tables.** The two *unsigned* tables (A264614, A264616) were recomputed exactly through n = 64 by an independent [Opus referee](audit-opus/AUDIT.md), using a symmetric-group character integral that shares nothing with our code. That referee also brute-forced every genome for unsigned n ≤ 14 and signed n ≤ 11. The two *signed* tables (A264615, A264617) beyond n = 11 rest on our two independent algorithms (insertion and Kanunnikov–Vassilieva contraction), which agree on every cell, plus the referee's Monte Carlo spot checks at n = 13, 14, 20, 30 and 64. Unpublished.

**Verdict — DONE for item 6.** The [four tables](certificates/) contain 204 complete rows beyond the checked OEIS endpoints, with 3,495 additional entries. Two independent exact computations agree on every entry through 64 genes. A Lean 4.33.1 theorem re-evaluates one of the two recurrences (the contraction method) and checks that its output equals the four distance tables through 30 genes. It is a kernel-checked computation, not a formal proof about genomes.

## Exact scope

Shortlist item 6 (unpublished note) asks to “Extend four generalized Hultman tables” and suggests “Extend through n = 30 or higher.” The source paper gives a definition and a method. It does not pose a conjecture about these missing rows. The exact definition in [Nikita Alexeev, Anna Pologova and Max A. Alekseyev, §4.3, p. 12](https://arxiv.org/pdf/1503.05285v3#page=12) is

> Let \(H^h_k(n,d)\) be the number of \(h\)-chromosomal circular genomes with \(n\) genes at the \(k\)-break distance \(d\) from a fixed unichromosomal circular genome.

Here \(h=1\), \(k=3,4\). The signed tables use that definition. The unsigned tables use its co-oriented version from §4.1, with \(M_n^+(1;c)\) in place of \(M_n(1;c)\). Use \(n\) circular genes, with the fixed order all positive. The distance allows intermediate genomes with several circular chromosomes. For \(n<k\) use the at-most-\(k\) interpretation matching equations (2)–(3) and the small entries of Table 2.

**Finite result.** For every \(1\le n\le64\), the following files give the counts just specified. Each line starts with \(n\) followed by the complete row beginning at distance zero. The last distance is \(\lfloor n/2\rfloor\) or \(\lfloor(n+1)/3\rfloor\) for 3 or 4 breaks respectively. Larger distances have count zero.

| OEIS | Model | Last prior \(n\) | Added sizes | Added cells | Certificate |
|---|---|---:|---|---:|---|
| [A264614](https://oeis.org/A264614) | Unsigned 3-break | 13 | 14–64 | 1,033 | [Rows](certificates/A264614.txt) |
| [A264615](https://oeis.org/A264615) | Signed 3-break | 12 | 13–64 | 1,040 | [Rows](certificates/A264615.txt) |
| [A264616](https://oeis.org/A264616) | Unsigned 4-break | 14 | 15–64 | 708 | [Rows](certificates/A264616.txt) |
| [A264617](https://oeis.org/A264617) | Signed 4-break | 13 | 14–64 | 714 | [Rows](certificates/A264617.txt) |

The first added rows, in the same order, are

```text
14 1 364 53053 3612752 108799691 1234772084 3764153655 1115629200
13 1 1222 676819 159756740 14260667447 377191752470 1570377698901
15 1 1820 3589014 1045065164 36339860785 49789774416
14 1 26572 208199134 275745848924 27205128372473 23530671946496
```

The [cycle certificate](certificates/cycles.tsv) additionally gives both counts for each of the 28,628 integer partitions of weights 1 through 30, including zero counts. The columns are \(n\), sorted half-lengths with repetitions, unsigned count and signed count.

## Proof and trust level

**High confidence, exact computer-assisted result.** [proof.md](proof.md) proves the counting rules, projection to minimum distances, widths and verification argument. The two programs share no code.

* [generate.py](generate.py) implements the insertion operators of Alexeev, Pologova and Alekseyev, Theorems 3.1 and 4.1. It restores common adjacencies by binomial coefficients.
* [check.py](check.py) instead fixes both adjacency matchings and counts possible gene matchings by contraction, using [Kanunnikov and Vassilieva, Theorem 2](https://arxiv.org/abs/1409.4356) at parameters 1 and 2. Double counting converts to the required counts. The checker works on all partitions, uses integer arithmetic, verifies divisions and row sums, and compares all 3,690 distance cells and all 28,628 pairs of cycle counts. It needs only the certificates and standard Python.
* [direct.py](direct.py) traces the actual breakpoint graphs of every rooted circular word through \(n=9\) unsigned and \(n=8\) signed. It compares the cycle histograms before projection.
* [Hultman.lean](lean/Hultman.lean) checks the four decimal distance lists at every \(n=1,\ldots,30\) by kernel evaluation. The main theorem and field capacity bound use no axioms. Two arithmetic projection lemmas use only `propext`, `Classical.choice` and `Quot.sound`. See [faithfulness.md](lean/faithfulness.md). An initial 128-bit encoding failed the decimal comparison. The final encoding uses 160-bit fields and proves their capacity.

**Limits.** The correspondence between the recurrence and genomes is proved on paper. Lean does not formalize that correspondence, the cycle file or rows 31–64. The full range relies on the paper proof, interpreter, hardware and exact replay. There is no claim to a new recurrence, to resolution of the general questions in §5, or to absolute publication priority.

## Reproduction from this directory

Tested with Python 3.12.3 and Lean 4.33.1. The following commands run sequentially. The first is sufficient to check all numerical certificates offline. The second repeats the small direct enumeration. The third tests corruptions in temporary subdirectories, including shifts preserving total mass in the first extension of every table and at size 64. All were rejected.

```sh
systemd-run --user --scope -q -p MemoryMax=6G python3 check.py
systemd-run --user --scope -q -p MemoryMax=6G python3 direct.py
systemd-run --user --scope -q -p MemoryMax=6G python3 mutate.py --deep
export FC=~/lean/formal-conjectures
systemd-run --user --scope -q -p MemoryMax=6G lean/run.sh lean/Hultman.lean
systemd-run --user --scope -q -p MemoryMax=6G python3 lean/audit.py
```

The Lean audit compares the literal theorem with the certificates and requires rejection of a modified 14-gene row. For the full verifier expect `PASS through n=64. 3690 distance entries (3495 past prefixes), 28628 pairs of cycle counts through n=30.` The full Python replay took about 68 seconds and the Lean replay about 39 seconds here. Run the following only to regenerate the five files in place and recheck them.

```sh
systemd-run --user --scope -q -p MemoryMax=6G python3 generate.py
systemd-run --user --scope -q -p MemoryMax=6G python3 check.py
```

For an optional online comparison with the four live OEIS b-files run `python3 compare_oeis.py` with curl available. It checks exact contents and endpoints, so a future OEIS extension can cause a difference. Offline fingerprints in the verifier check only the published prefixes for provenance.

## Credit and novelty

The [prior-work audit](PRIOR_WORK.md) gives links, searches and coverage limits. The OEIS entries were started by N. J. A. Sloane, extended with offset corrections by Max Alekseyev in 2018, and edited for links by Sean A. Irvine in 2025. All 195 prior cells agree. I found no published extension covering the new rows in the sources checked on 20 December 2026. The contribution here is a reproducible numerical extension. No entry has been submitted or changed externally.
