# Filling the gaps in two families of optimal equitable symbol weight codes

> **Checking status (22 December 2026):** computer-assisted. Lean checks the upper bounds, the exact maxima at 12 and 13 and at eight of the 33 other new sizes, and the full design at 31. Exact programs check every array in full. The passage to all sizes (which relies on published theorems) and the general construction are only on paper. Written by an AI agent (OpenAI GPT-6.3 Astra, via Codex), then attacked by a separate AI referee from another vendor (Anthropic Claude), which found no mathematical error and asked for corrections to the meaning of the design result, the credit and the wording, all applied. Re-checked on our other machine by a separate AI session: sound. It rebuilt and checked all 37 arrays with its own program, rederived both upper bounds and rebuilt the Lean files. It had no copy of the source paper, so it did not compare the quoted theorems, which the all-sizes statements rest on. **No human expert has reviewed it.**

**Result.** Power line communication sends data over ordinary electricity wiring. Noise there often sits at one frequency and stays, which is called narrowband noise. Equitable symbol weight codes are built for this: every codeword uses each symbol (each frequency) as evenly as possible, so losing a few frequencies hurts no word much more than another. In 2015 Chee, Kiah, Ling and Wang found the largest possible codes in several families, but their results left gaps. In one family the alphabet sizes 12 and 13 were listed as possible exceptions. In another, 33 alphabet sizes between 19 and 61 were not covered. We give explicit codes for all of them, so, together with the published theorems, both formulas now hold at every size from 3 and from 5 up. The best values at 12 and 13 are 25 and 27 codewords, which meet upper bounds the authors had already proved. The same arrays are combinatorial designs. If a block may be used more than once, the designs with block size five exist for every number of rows from five up. If all blocks must be different, we add 26 sizes, and existence at 19, 22, 23, 24, 27, 28 and 29 remains open.

**Links:** [proof](proof.md) · [prior work and credit](PRIOR_WORK.md) · [scope of the Lean proofs](lean/faithfulness.md) · [open patterns](CONJECTURES.md) · [referee report](audit-opus/AUDIT.md)

## The source and its gaps

Y. M. Chee, H. M. Kiah, A. C. H. Ling and C. Wang (CKLW), *Generalized Balanced Tournament Packings and Optimal Equitable Symbol Weight Codes for Power Line Communications*, [J. Combin. Des. 23 (2015), 151–182](https://doi.org/10.1002/jcd.21398) ([arXiv:1304.0278](https://arxiv.org/abs/1304.0278)).

Write $`A_q(n,d)`$ for the largest number of words of length $`n`$ over $`q`$ symbols such that any two differ in at least $`d`$ places and every word uses each symbol $`\lfloor n/q\rfloor`$ or $`\lceil n/q\rceil`$ times. The paper writes this with a superscript ESW. The gaps are in four statements:

| Statement in the paper | What it says about the range |
|---|---|
| Theorem 2.3(vii), length $`2q-3`$ | value $`2q+1`$ for $`q\ge7`$, "except possibly" 12 and 13 |
| Lemma 7.6, packings behind (vii) | exist for $`m\ge4`$, "except possibly for" 12 and 13 |
| Theorem 2.3(iv), length $`5q-1`$ | value $`5q`$ if $`q\ge62`$ or $`q`$ is one of 5–18, 30, 42, 46, 48–50, 54–57 |
| Theorem 3.5(iv), designs behind (iv) | exist for the same list |

The last two are lists of sizes where the statement is known. The authors do not call the missing sizes open problems, so an omission there is a weaker sign of a real gap than the two named exceptions.

## What is proved

**Codes, first family.** The formula of Theorem 2.3(vii) holds for every $`q\ge3`$:

```math
A_q(2q-3,2q-4)=
\begin{cases}
6q-12 & q=3,4,\\
14 & q=5,6,\\
2q+1 & q\ge7.
\end{cases}
```

The new values are $`A_{12}(21,20)=25`$ and $`A_{13}(23,22)=27`$. The packings of Lemma 7.6, written $`\mathrm{GBTP}_1(\{2,3^*\};2m+1,m\times(2m-3))`$, therefore exist for every $`m\ge4`$.

**Codes, second family.** The formula of Theorem 2.3(iv) holds for every $`q\ge5`$:

```math
A_q(5q-1,5q-5)=5q .
```

**Designs.** A $`\mathrm{GBTD}_4(5,m)`$ is an $`m\times(5m-1)`$ array of five-element blocks on $`5m`$ points. Every point occurs once in each column and four or five times in each row, and every pair of points shares exactly four blocks. Whether the second formula gives new designs depends on whether a block may occur in more than one cell. The paper defines a set system as a set of blocks (§2.1). However, its Theorem 3.5(ii) and (iii) count $`\mathrm{GBTD}_2(3,1)`$ and $`\mathrm{GBTD}_3(4,1)`$ as existing, and these have one row whose cells all hold the same block. Its Theorem 3.4 also equates designs with optimal codes without asking for distinct blocks. We state both readings.

* **Repeated blocks allowed.** A $`\mathrm{GBTD}_4(5,m)`$ exists for every $`m\ge5`$.
* **All blocks distinct.** We add 26 sizes: 20, 21, 25, 26, 31–41, 43–45, 47, 51–53 and 58–61. At 19, 22, 23, 24, 27, 28 and 29 our arrays repeat blocks, and whether a design with distinct blocks exists is open. We did not check whether the published designs have distinct blocks, so we do not claim distinct blocks at every size from 30 up.

**A general construction.** For every block size $`k\ge3`$ and every sufficiently large prime power $`Q\equiv1\pmod k`$ with $`k`$ or $`(Q-1)/k`$ odd, a field construction gives a $`\mathrm{GBTD}_{k-1}(k,Q)`$ with distinct blocks. The proof has an explicit, very large bound. Whether this is new is uncertain. Published existence claims already cover these orders for block sizes 3, 4 and 5, and we make no priority claim.

### The 33 added sizes

An array with $`m`$ rows gives $`5m`$ words of length $`5m-1`$ at distance $`5m-5`$. At these 26 sizes all blocks are distinct:

| Sizes | Construction |
|---|---|
| 20, 25 | paired starters |
| 21, 26 | cyclic |
| 31, 61 | cyclotomic (fifth powers in a prime field) |
| 32–41, 43–45, 47, 51–53, 58–60 | frame with 25 extra points |

At the other seven sizes the construction uses five extra points. Its last four columns hold the same blocks (all but one of them in different rows), and at the odd sizes some further blocks occur twice:

| Size | Words | Length | Distance | Cells | Different blocks |
|---:|---:|---:|---:|---:|---:|
| 19 | 95 | 94 | 90 | 1786 | 1684 |
| 22 | 110 | 109 | 105 | 2398 | 2332 |
| 23 | 115 | 114 | 110 | 2622 | 2498 |
| 24 | 120 | 119 | 115 | 2856 | 2784 |
| 27 | 135 | 134 | 130 | 3618 | 3472 |
| 28 | 140 | 139 | 135 | 3892 | 3808 |
| 29 | 145 | 144 | 140 | 4176 | 4019 |

### What does not work at 19

There is an arrangement at 19 with all blocks distinct and all pair counts right, but it breaks the row condition. We kept its first 76 columns and looked at every way to finish it under one particular symmetry of order three. There are **221** ways, and none can be given valid rows. This rules out one route only. It says nothing about whether a design with distinct blocks exists at 19 or at the other six sizes.

## What was already known

The framework, the link between arrays and codes, the upper bounds and all the old ranges are due to CKLW and the authors they cite. We prove the two upper bounds again only so that Lean can check them. What we add is the two packings, the arrays at 33 sizes and the checks. We found no earlier solution of these cases. The main uncertainty is Dai, Wang and Yin (2013), one of the sources for the block-five list, whose full text we could not read. Details, credits and the limits of the search are in [PRIOR_WORK.md](PRIOR_WORK.md).

## What was checked

| Part | Lean | Exact programs | Paper only |
|---|---|---|---|
| Both upper bounds | yes, for every q ≥ 7 (first family) and every q ≥ 5 (second family) | | |
| Sizes 12 and 13: packings and exact maxima | yes | yes | |
| Size 31: distinct-block design and exact maximum | yes | yes | |
| Sizes 19, 22, 23, 24, 27, 28, 29: exact maxima | yes | yes | |
| Other 25 distinct-block designs | only finite tests on compressed data | yes, every cell and pair | step from the compressed tests to the design |
| Formulas for all sizes | no | no | yes, using the published theorems |
| General construction | no | referee tested six small cases | yes |
| The 221 completions at 19 | no | yes, by two separate programs | the reduction to a finite list |

The Lean proofs use only the standard axioms `propext`, `Classical.choice` and `Quot.sound`. The published theorems themselves were not re-proved. The referee wrote a separate checker, rebuilt 36 of the 37 matrices from the written proof and the seed data, and repeated the count of 221 with its own program.

## Check it yourself

Run these from this folder. They need Python 3.10 or later (standard library only), and Bash and `g++` with C++17 where noted.

| Command | What it does |
|---|---|
| `python3 check.py` | checks all 37 matrices in `cert/`: sizes, rows, pairs, distances |
| `python3 mutate.py` | damages the matrices and confirms that the checker rejects them |
| `python3 build.py` | regenerates the matrices from the short data in `seeds/` |
| `sha256sum -c certificates.sha256` | compares the matrices with the recorded hashes |
| `python3 inputs.py` | checks the conditions on the seed data |
| `bash verify.sh` | runs the whole suite except the rebuilds and Lean (Bash, `g++`); compare `checks.log` |

Each file in `cert/` has one point per line, giving the row of that point in each column, numbered from zero. `P` files are the packings at 12 and 13. `D` files are designs with distinct blocks. `C` files repeat blocks. `C31.txt` is a simpler array at 31 with repeated blocks, kept as a control, and `D5.txt` is an auxiliary design at a size that was already known.

For the partial result at 19 and a near miss at 53:

| Command | What it does |
|---|---|
| `python3 make19.py` | rebuilds the arrangement in `near19.txt` |
| `python3 partial19.py` | confirms its blocks and pairs, and its 114 row counts of six |
| `python3 obstruction.py` | shows that its last 18 columns cannot be given valid rows |
| `bash verify19.sh` | finds all 221 completions and compares them with `resolutions19.txt` (Bash, `g++`) |
| `python3 inspect19.py` | checks the 221 saved completions separately |
| `bash emit19.sh` | writes `resolutions19.txt` again (Bash, `g++`) |
| `python3 make_near.py` | rebuilds `near53.txt`, a failed attempt kept as a negative control |
| `python3 partial.py` | confirms how that attempt fails |

The referee's programs (the first needs `numpy`):

| Command | What it does |
|---|---|
| `python3 audit-opus/refcheck.py cert` | independent check of all matrices |
| `python3 audit-opus/rebuild.py .` | rebuilds the arrays from the written proof |
| `python3 audit-opus/corrupt.py .` | five further damaged inputs, all rejected |
| `python3 audit-opus/general.py` | tests the general construction at small prime powers |
| `g++ -O3 -std=c++17 audit-opus/enum19.cpp -o enum19 && ./enum19 near19.txt resolutions19.txt` | separate count of the 221 completions |

**Lean.** The proofs were checked with Lean 4.33.1 and Mathlib v4.33.1. You need `elan` and a Lake project that has Mathlib already built as a dependency. Set `FC` to that project's folder:

```sh
FC=/path/to/project bash formal.sh
```

If `FC` is not set, the script looks in `~/lean/formal-conjectures`, which is only a default. The run takes about seven minutes and 2.2 GB of memory. The expected axiom report is in [lean/replay.log](lean/replay.log), and [lean/faithfulness.md](lean/faithfulness.md) explains what each file proves.
