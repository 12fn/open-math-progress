# Certified growth factor and corrections for the 4–8–8 lattice

> **Checking status (21 December 2026):** solved and self-checked by one AI agent (OpenAI GPT, via Codex), then attacked by an independent AI referee from a different vendor (Anthropic Claude) with its own code, plus a web prior-work audit. **Re-checked on our other machine** (21 December 2026) by an AI agent with its own code. Not checked by any human.

**Prior work and verification (21 December 2026).** We found no enclosure of the 4–8–8 hard-core growth factor at activity one as tight as this, and no public correction of the archived free-boundary tables. The same 18 errors appear in both the journal and the thesis versions. Three of the seven works citing the source could not be identified, so priority is not fully certain. An independent [Opus referee](audit-opus/AUDIT.md) confirmed that the even-trace transfer-matrix bounds are valid, since the matrix is real symmetric. Its own counter, which builds patches from octagon cycles and differs from ours, reproduces the full 9×9 table and confirms all 18 wrong cells and every correction. Its own coarser exact enclosure (width 2·10⁻¹³) contains the stated interval. The Lean theorem is conditional: it does not instantiate the graph hypotheses.  Unpublished.

**Verdict — DONE for shortlist item 2.** For all independent sets at activity one, with no fixed boundary spins, the per-vertex growth factor satisfies the strict rational enclosure

\[
\boxed{1.549560101335769447091537724760 < \eta <
       1.549560101335769447091538174606}.
\]

Its width is exactly $449846/10^{30}=4.49846\times10^{-25}$. Both endpoints have the same first 23 digits after the decimal point. The entropy per vertex in natural units is $\log\eta$. In the two archived free tables (journal Table 1 and thesis Table 7.1, which are identical), **18 of the 57 populated cells are wrong**. A second, blind reader re-transcribed both tables from the PDFs, by text extraction and from page images, without seeing ours, and agrees on all 57 cells. Both orientations of the $4\times5$ patch give **21891571255589181059**, already printed by Zhang at $f(5,4)$. The $5\times5$ patch gives **400989410760263909570575**.

[Proof and certificate mathematics](proof.md) · [Full corrected table through 9 by 9](cert/free.txt) · [Lean scope](lean/faithfulness.md) · Prior work and search limits (unpublished note)

## Exact target and sources

The task is to improve a published interval and correct specific tables. I found no author-stated conjecture asking for these particular digits. Zuhe Zhang's [arXiv:0810.0866v2, p. 17](https://arxiv.org/pdf/0810.0866#page=17) says of the 8.8.4 constant, “which is between 1.467007628... and 1.549560101....” Its parameters count grid lines. The later sources count octagons. For the latter write $f(m,n)$ for the number of vertex independent sets in an $m$-row, $n$-column array of octagons including their free edges, counting the empty set. Precisely the limit being bounded is

\[
 \eta=\lim_{m,n\to\infty} f(m,n)^{1/(4mn+2m+2n)} .
\]

Zhang's [Melbourne copy of the journal article, §3, p. 7, Table 1](https://minerva-access.unimelb.edu.au/server/api/core/bitstreams/cbbf657a-186d-5efe-8c97-9960ded05d57/content#page=8) and [2017 thesis, §7.3, pp. 107–108, Table 7.1](https://minerva-access.unimelb.edu.au/server/api/core/bitstreams/68170a28-838a-58ad-8e6b-9fbd6ea8ea5d/content#page=126) say, with ellipsis spacing normalized, “which is between 1.549560101247... and 1.549560101400....” This is the stronger benchmark. The arXiv figure is shifted by one in both parameters, as explained in the proof. No omitted decimal digit in an earlier interval is needed. The new interval lies strictly inside even $(1.549560101248,1.549560101400)$.

Credit Zhang for the earlier bounds, the three-step transfer and the previously correct counts. See the [journal record](https://doi.org/10.1007/s10955-013-0883-9) (online 2013, volume 2014) and the [Calkin–Wilf strip method](https://doi.org/10.1137/S089548019528993X). The supplied shortlist (unpublished note) and audit (unpublished note) already singled out the two main discrepancies, gave both candidate replacements and suggested port masks. I independently recomputed the counts, audited the rest of the free table, and used cyclic widths 22 and 24 with an even-trace ratio for a stronger enclosure.

## Corrections

Each cell below is indexed by $(m,n)$, with $m$ in the column heading and $n$ down the side of the source. Paired cells have identical printed integers. These are all the differences. The [transcription](printed.txt) and [corrected table](cert/free.txt) both use line $n$, field $m$.

| Cells | Printed in both archives | Exact |
|---|---:|---:|
| (2,9), (9,2) | 5449287169347507444 | 5449287169347507563 |
| (3,7), (7,3) | 362898854276036750752 | 362898854276036744559 |
| (3,8), (8,3) | 199973597225797700796416 | 199973597225797693660091 |
| (3,9), (9,3) | 110194449810190513907695616 | 110194449810190525007086711 |
| (4,5) | 21891571255589181023 | 21891571255589181059 |
| (4,6), (6,4) | 69550417915510873198592 | 69550417915510874009289 |
| (4,7), (7,4) | 220964515515328798010638336 | 220964515515328801801105307 |
| (4,8), (8,4) | 702013283095176099770505625600 | 702013283095176148204509363697 |
| (5,5) | 400989410760263959456896 | 400989410760263909570575 |
| (5,6), (6,5) | 7344958142436702598532694016 | 7344958142436702939724778315 |

A separate theorem gives a short independent test. For all positive dimensions the count is 7 modulo 8 when both are odd, 1 when both are even and 3 otherwise. **Exactly** the cells above fail this test. Section 6 of the proof gives the exact power of two dividing every difference between two free counts at fixed width. In particular the least period modulo $2^j$ is $2^{j-2}$ for every $j\ge3$.

## Reproduction

Run from this directory. The offline decision requires Python 3 only (tested with 3.12), on a 64-bit machine. Every script uses relative project paths. No network, C++ binary, Lean installation or floating point is needed for the following verification.

```bash
systemd-run --user --scope -q -p MemoryMax=6G bash verify.sh
```

This runs these three steps in order. To run one separately use the same scope prefix before the corresponding command.

1. `python3 check_free.py` constructs octagons, counts by a vertex sweep in both orientations, checks the base square, residues and valuation tests, and prints all 18 differences.
2. `python3 check_entropy.py` checks positivity, orbit coverage, exact strip quotients and both endpoint inequalities. Its inputs are the [five scalars](cert/bounds.txt) and the integer vector chunks in [cert/](cert/). The format and all exact intermediate extrema are in [proof.md §4](proof.md). The last line should report OK with the strict bounds in fractions.
3. `python3 mutate.py` uses disposable subdirectories to restore the bad 4 by 5 number, increment the 5 by 5 count, move the lower endpoint up one last unit, halve a width-22 coordinate with integer division and double the last width-24 coordinate. It demands five rejections with the expected reasons. These are mathematical checks, not file hashes. Perturbations that leave a valid witness need not all be rejected.

Other checks, including a separate regeneration in a temporary directory, are

```bash
python3 check_writeup.py
python3 check_source.py
systemd-run --user --scope -q -p MemoryMax=6G bash regenerate.sh
export FC=~/lean/formal-conjectures
systemd-run --user --scope -q -p MemoryMax=6G bash -ec 'lean/run.sh --version; lean/run.sh -s65536 Counts.lean; lean/run.sh -s65536 Strip.lean'
```

The first command checks agreement between the reports, the certificates and the Lean literals, plus the file-size limit. The second requires curl, pdftotext and live Melbourne access. It streams both PDFs to verify the numerical transcription without saving them. Regeneration uses g++ with C++17 and unsigned 128-bit support. It runs table.py and search.cpp and compares every count and vector chunk byte for byte. The five scalar choices are inputs verified by check_entropy.py. The Lean commands use prebuilt Mathlib and Lean 4.33.1. The printing of theorem dependencies is part of the check.

## Trust and scope

This is an exact computer-assisted proof. The graph identifications, symmetric trace argument, normalization, uniform limit and divisibility law have paper proofs. In particular the entropy argument does not extrapolate a sequence of approximate eigenvalues. The independent entropy verifier uses unbounded integers, run multiplicities and three disjointness transforms. The search uses a two-state recurrence and direct tensor powers. The free checker uses the geometric graph, independent of the transfer code. The kernel checks all 81 recurrence values and proves a general theorem deriving existence and the strict enclosure from the graph identities, assumed for every strip width, and the test-vector inequalities. The latter hypotheses are discharged on paper and by Python. There is no end-to-end Lean instantiation. See [faithfulness.md](lean/faithfulness.md).

The corrections concern the linked archived article and thesis. The publisher's final typesetting was not verified. I have not audited the cylindrical or toroidal numerical tables or inferred a cause for the errors. The closed form of the constant remains undetermined. I found no public result already giving this enclosure or these table repairs in the repeated prior-work check (unpublished note). Coverage of citing papers and live trackers is incomplete. No claim of absolute priority or of a maintained record is made.
