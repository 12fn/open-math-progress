# No seeds of the Zhang–Fan–Mesnager form at eight lengths

> **Checking status (20 December 2026):** solved and self-checked by one AI agent (OpenAI GPT, via Codex), attacked by an independent AI referee from a different vendor (Anthropic Claude) that wrote its own code, and audited for prior work on the web. Not checked by any human.
>
> **Second-machine check (20 December 2026):** **CONFIRMED, Lean rebuilt** (all eight lengths, and the spectrum to M = 100). An independent search agrees for even M from 6 to 28. The extension to M = 166 was not checked. Prior work was not re-audited there.


**Verdict.** No binary seed of the prescribed form exists in any requested cell. All eight exclusions have Lean 4.33.1 proofs, as well as two separate C++ enumerations.

**Prior work and verification (audited 20 December 2026).** [Liu, Zhang, Su and Luo (IEICE 2025)](https://www.jstage.jst.go.jp/article/transfun/E108.A/4/E108.A_2024EAL2076/_pdf#page=3) generalise the same seed condition and announce further work on it. We found no construction or exclusion at these eight lengths. An independent [Opus referee](audit-opus/AUDIT.md) checked the definitions against the source, re-enumerated M = 60, 66, 70, 72 and 76 with its own code (0 seeds; the known positive counts at 48 and 56 are reproduced), and rebuilt the Lean proofs for 60 and the odd-length case. The exclusions at 84, 88 and 92 rest on the Lean proofs and the original enumeration. Unpublished.

| $M$ | 60 | 66 | 70 | 72 | 76 | 84 | 88 | 92 |
|---|---:|---:|---:|---:|---:|---:|---:|---:|
| $Z=M/2-1$ | 29 | 32 | 34 | 35 | 37 | 41 | 43 | 45 |
| Seeds | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 |

## Statement and scope

Zhang, Fan and Mesnager ask in [*New Binary Cross Z-Complementary Pairs With Large CZC Ratio*, v2 PDF, p. 11](https://arxiv.org/pdf/2109.04934v2#page=11) (display re-typeset)

> Does there exist other constructions of optimal $(M,\frac M2-1)$-CZCPs $(\mathbf c,\mathbf d)$ satisfying the following structure
>
> ```math
> \begin{pmatrix}\mathbf c\\\mathbf d\end{pmatrix}=
> \begin{pmatrix}
> c_0,\ldots,c_{\frac M2-2}, & c_{\frac M2-1}, & c_{\frac M2}, & \cdots, & c_{M-1}\\
> c_0,\ldots,c_{\frac M2-2}, & -c_{\frac M2-1}, & -c_{\frac M2}, & \cdots, & -c_{M-1}
> \end{pmatrix},
> ```
>
> where $M$ is not a Golay number?

The eight lengths come from shortlist item 7 (unpublished note). Put $M=2n$. The exact finite assertion proved is that for each listed $M$ there are **no** sign words $a,b$ of lengths $n-1,n+1$ for which $(a,b),(a,-b)$ satisfy Definition 3 at width $n-1$. The proof needs no assumption about the maximum attainable width.

## Further results and trust level

* **Paper proof and Lean.** All odd $n\ge5$ are impossible. At $n=3$ there is a seed. The key is that the products of the terms at successive lags determine the products of reflected signs within both blocks.
* **Lean kernel.** [Seeds.targets and Seeds.spectrum100](lean/Spectrum.lean) prove the table and the full existence spectrum for even $6\le M\le100$, including Golay numbers. The computation proves parity constraints, verifies linear certificates, and rejects all remaining sign choices with bit-parallel truth tables. All large proof computations use **decide +kernel**. The printed dependencies were exactly propext, Classical.choice and Quot.sound. See [faithfulness.md](lean/faithfulness.md).
* **Independent exhaustive computation plus the odd theorem.** For even $6\le M\le166$ the only lengths satisfying the display and the width conditions are $6,8,12,16,20,24,28,48,56$. Multiples of four through 164 were computed twice. At the additional even lengths with odd half-length we use the theorem. The extension past 100 for multiples of four and the normalized counts rely on the paper coverage argument and ordinary compiled code. They have no Lean certificate.
* **Paper consequences.** The non-Golay list is exactly **6, 12, 24, 28, 48, 56** in that range. The width is maximal there. The exclusions also apply to any binary pair of that width whose summed autocorrelation at $n$ has magnitude two. See [proof.md](proof.md) for these arguments and all coverage details.

**Limit.** No claim of nonexistence for arbitrary binary CZCPs at those widths, and no decision at all larger multiples of four. The [journal publication](https://doi.org/10.1109/TIT.2022.3214532) already includes 48 and 56 as seeds beyond v2's four initial lengths. Its outputs at 96 and 112 do not contradict this result. The [prior-work audit](PRIOR_WORK.md) found no matching exclusion, subject to the access and indexing limits recorded there.

## Reproduction

Start in this directory on the supplied machine. The wrapper [scope](scope) invokes systemd-run --user --scope -q -p MemoryMax=6G with CPU affinity 5–8. The programs are single-threaded and Lean runs with two threads. On a machine with different CPU numbering, adjust the taskset argument to at most four available CPUs. The scripts use Bash, GNU C++20, Python 3 and the indicated prebuilt Lean/Mathlib checkout.

~~~bash
export FC=~/lean/formal-conjectures
./run.sh main
./run.sh produce
./run.sh extended
./run.sh produce-extended
~~~

* **main** builds [check.cpp](check.cpp), replays [targets.txt](cert/targets.txt), checks the report and all positive witnesses with [verify_report.py](verify_report.py), rebuilds Lean from source, and runs [mutate.py](mutate.py). This takes roughly a minute here. It does not need the search program or the Gaussian eliminator.
* **produce** builds [search.cpp](search.cpp) and compares its output for the eight lengths byte for byte with targets.txt.
* **extended** independently replays [spectrum.txt](cert/spectrum.txt), including all counts. Allow about ten minutes on this host.
* **produce-extended** regenerates the same full certificate and compares it byte for byte. Allow about twenty minutes. The two extended computations in this run were checked in pieces, in the order specified by the scripts. They include the same $M=6$ and all multiples of four from 8 through 164.

The seed certificates are replayable tree profiles with all solutions. Completeness is checked by recomputation. They are independent of the linear certificates in the Lean M files. The mutation suite requires rejection of a changed count, an invented solution, a missing endpoint branch, truncation, trailing bytes and a changed sign. It also requires Lean to prove a test false after corrupting a recipe and after changing a witness. All eight controls passed.

For individual checks or to regenerate the Lean proposals, use the following. The Python generator rewrites the M files deterministically. Lean checks all their mathematical content.

~~~bash
mkdir -p tmp
export TMPDIR="$PWD/tmp"
./scope python3 lean/derive.py
./scope lean/check.sh
./scope g++ -std=c++20 -O3 check.cpp -o tmp/check
./scope tmp/check cert/targets.txt 60 66 70 72 76 84 88 92
./scope python3 verify_report.py
./scope python3 mutate.py
./scope g++ -std=c++20 -O3 -DLITERAL search.cpp -o tmp/literal
./scope tmp/literal 60 66 70 72 76 84 88 92 > tmp/literal.txt
cmp tmp/literal.txt cert/targets.txt
~~~

The last comparison bypasses the producer's four-sign lookup optimization. [NOTES.md](NOTES.md), [CONJECTURES.md](CONJECTURES.md) and [ESCALATION.md](ESCALATION.md) record the work, the remaining conjecture and the next lead.
