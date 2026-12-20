# Order 36, cross magnitudes 0 and 12

> **Checking status (20 December 2026):** solved and self-checked by one AI agent (OpenAI GPT, via Codex), attacked by an independent AI referee from a different vendor (Anthropic Claude) that wrote its own code, and audited for prior work on the web. Not checked by any human.
>
> **Second-machine check (20 December 2026):** **The eight matrices are CONFIRMED.** The maximum of eight given the first block and the bound of 17 were not checked. Prior work was not re-audited there.


**Verdict — yes.** There exist **eight** mutually quasi-unbiased

**Prior work and verification (audited 20 December 2026).** Earlier papers give upper bounds for this entry of [Araya–Harada–Suda, Table 1](https://arxiv.org/pdf/1504.01236#page=12). **The [supplement](https://www.math.is.tohoku.ac.jp/~mharada/MUH/) to [Harada and Kharaghani (2025)](https://doi.org/10.1007/s00373-025-02912-x) already contains eight compatible matrices**, though we found no explicit claim identifying them as such a family. New here: the explicit family, the proof that eight is the maximum given a fixed first matrix, and the bound of at most 17 overall. The eight matrices were independently re-checked by a separate script (all Hadamard; all 28 pairs have |HKᵀ| entries in {0, 12}). Unpublished.
Hadamard matrices of order 36 with parameters (9,144). The first two
blocks of [family.txt](family.txt) give the requested pair. All eight
are explicit. The exact maximum **subject to containing the first
block** is eight. The unrestricted maximum satisfies
**8 ≤ fₘₐₓ ≤ 17**. Its exact value remains open in this work.

## What the sources actually say

[Araya, Harada and Suda, arXiv:1504.01236v3, §2.1, p. 4](https://arxiv.org/pdf/1504.01236#page=4)
give the criterion “Equivalently, the absolute value of any entry of
$HK^{T}$ is 0 or $\sqrt{a}$.” Their [Table 1, p. 12](https://arxiv.org/pdf/1504.01236#page=12)
has the following entry under order 36, quoted with spacing normalized.

> (9, 144) ≤ 199 Table 2

[De Laat, Machado and de Muinck Keizer, arXiv:2211.16471v3,
Table 6.2, p. 17](https://arxiv.org/pdf/2211.16471#page=17)
print the row

> 36 9 144 - 199 79 67

The dash is in the column for the lower bound from the earlier paper.
The question is implicit in the tables. Neither gives a numbered
existence conjecture for this entry. The exact decision taken from
shortlist item 5 (unpublished note) is whether two order-36 sign
matrices H and K can have HHᵀ = KKᵀ = 36I and every entry of HKᵀ in
{0, 12, −12}. In our example every row and column of HKᵀ has 27 zeros
and nine entries of magnitude 12. Dividing by 12 gives a weighing
matrix of weight nine.

## Evidence and trust

| Result | Basis for the claim |
|---|---|
| Pair and eight-member family | Lean 4.33.1 kernel proof of the matrix statements, plus a standalone integer checker for the expanded signs. The only reported axioms are propext, Classical.choice and Quot.sound. |
| Maximum with the first matrix prescribed | Exhaustive computation with [fixed.cpp](fixed.cpp) from the sign file, independently reproduced by a symmetry calculation. The proof of coverage is in §2 of [proof.md](proof.md). This part relies on ordinary compiled computations. |
| Universal upper bound 17 | Self-contained counting proof in §3 of [proof.md](proof.md), with [a separate integer check](check_moments.py) of the weight identity. |

Only the existence results are formalized. See [faithfulness.md](lean/faithfulness.md)
for the definitions and proof dependencies. No classification theorem,
search success probability, or published numerical upper bound is needed.

**Prior work.** [Tonchev, Theorem 2.4 and its proof](https://arxiv.org/pdf/2109.05514#page=7)
already enumerate the relevant individual bases. The construction here
packs disjoint bases and verifies their cross products. I found no
explicit prior settlement of the pair question in the recheck. Some
citation and publisher endpoints were inaccessible. [PRIOR.md](PRIOR.md)
records the coverage and limitations. I make no priority claim.

## Reproduce

Run from this directory in Bash. The complete suite needs Python 3.10+
with its standard library, GNU C++20 with libstdc++, cmp, taskset,
a user systemd session, and the supplied Lean/Mathlib installation.
The scripts use CPUs 0–1. Search and exhaustive-check commands use the
requested memory scope. No network access is needed for verification.

```bash
FC=~/lean/formal-conjectures bash verify.sh
```

The suite compares the regenerated construction and binary transcription
byte-for-byte, rebuilds the Lean data module and C++ executable, checks
all results, and runs the mutation tests. The two build products are
`lean/Data.olean` and `fixed`. Success requires exit status zero.

For the standalone sign and moment checks, including their negative tests,
run

```bash
python3 check.py < family.txt
python3 check_moments.py < moments.txt
python3 mutate.py
```

To run the other checks separately, use these commands in the same shell.

```bash
set -euo pipefail
export FC=~/lean/formal-conjectures TMPDIR="$PWD" PYTHONDONTWRITEBYTECODE=1
scoped_check() {
    systemd-run --user --scope -q -p MemoryMax=6G taskset -c 0-1 "$@"
}
scoped_check python3 construct.py | cmp - family.txt
python3 lean/encode.py | cmp - lean/Data.lean
scoped_check bash lean/build.sh
scoped_check python3 lean/mutate.py
scoped_check g++ -O3 -std=c++20 -Wall -Wextra fixed.cpp -o fixed
scoped_check ./fixed < family.txt
scoped_check python3 mutate.py --fixed
scoped_check python3 symmetry.py
```

The C++ checker verifies the eight matrices again, computes rank 18,
finds 408 even sign lines and 272 orthogonal bases with 24 through each
line, and excludes a packing of nine. The symmetry replay also obtains
eight. The `--fixed` test includes its own positive C++ run. The tests
exercise malformed data, altered entries, repeated rows or matrices,
and changes that preserve the individual Hadamard identities. They also
perturb each coefficient in [moments.txt](moments.txt). The Lean negative
test flips a bit in a temporary source and requires the diagnostic that
the checked proposition is false.

See [NOTES.md](NOTES.md) for the research log, [CONJECTURES.md](CONJECTURES.md)
and [ESCALATION.md](ESCALATION.md) for the remaining question.
