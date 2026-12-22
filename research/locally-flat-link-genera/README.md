# Locally flat genera of oriented links with at most 11 crossings

> **Checking status (22 December 2026):** exact certificates; Lean checks the finite algebra, not the topology or the realization theorem. Written by an AI agent (OpenAI GPT-6.3 Astra, via Codex), then attacked by a separate AI referee from another vendor (Anthropic Claude), which found no error in the main results and asked for corrections to the scope, the credit and some wording, all applied. Not yet re-checked on our other machine. **No human expert has reviewed it.**

LinkInfo lists the locally flat (topological) four-genus of 485 oriented links only as an interval. We determine 483 of them. Most of those values follow from classical bounds or from public data, and the sections below say which do not.

## Statements

Surfaces are compact, connected, oriented and properly embedded in the four-ball, with the given oriented link as boundary. Write $`g_t`$ for the least genus of a locally flat surface, $`g_s`$ for the smooth one, $`g_{\mathbb Z}`$ for a locally flat surface whose complement has infinite cyclic fundamental group, and $`g_{\rm alg}`$ for the algebraic genus of [Feller and Lewark](https://arxiv.org/abs/1611.02679). Braces in a name such as L11n39{0} record the orientation.

**1. Nine links bound a locally flat annulus.** LinkInfo has $`[0,1]`$ for each; the value is 0.

| Oriented links | $`g_t=g_{\mathbb Z}=g_{\rm alg}`$ | $`g_s`$ | Source of the smooth value |
|---|---:|---:|---|
| L11n15{0}, L11n15{1}, L11n30{0}, L11n30{1} | 0 | 1 | Juhász and Morellato |
| L11n139{1} | 0 | 1 | earlier LinkInfo data |
| L10n14{1}, L11n39{0}, L11n112{0}, L11n113{1} | 0 | 0 or 1 | still open |

So the first five bound an annulus in the locally flat category but not in the smooth one. For L11n139{1} the annulus follows at once from the published Conway polynomial $`z`$ and Feller and Lewark's Theorem 1. For the other eight we know of no earlier annulus.

**2. Four links do not.** L9a20{1}, L9a30{1}, L10a63{1} and L11a2{0} have $`g_t=1`$. Their smooth genus was already known to be one. The obstruction is a local case of a general theorem of [Florens and Orevkov](https://arxiv.org/abs/2405.14076) (Theorems 4.3 and 5.6); we evaluate it on these rows.

**3. The table.** [results.csv](results.csv) covers all 485 interval rows.

| Invariant | 0 | 1 | 2 | 3 | 4 | left at [0,1] |
|---|---:|---:|---:|---:|---:|---:|
| $`g_{\mathbb Z}=g_{\rm alg}`$ | 28 | 405 | 39 | 12 | 1 | 0 |
| $`g_t`$ | 30 | 401 | 39 | 12 | 1 | 2 |
| $`g_s`$ | 9 | 381 | 44 | 31 | 8 | 12 |

What is new in it, as far as we know:

* **Locally flat values.** Of the 483, 320 follow from the classical Arf and signature bounds, and 11 more were forced by smooth values in the same table. The other 152 use the Feller–Lewark upper bound (85 rows) or local tests on the Seifert form (67 rows).
* **Cyclic and algebraic genera.** We found no earlier table. The two agree on every row, which supports Feller and Lewark's Question A.
* **Smooth values.** Nearly all are earlier work: 471 of the 473 are printed in, or follow from, public data of LinkInfo, of [Dai, Hayman, Juhász and Morellato](https://arxiv.org/abs/2610.10206) and of [Mert Avci](https://github.com/MertAvci/refined-s-hslice). We found no earlier value for L11n247{0} and L11n247{1}, which both have $`g_s=1`$.
* **Seventy-five strict gaps** $`g_t<g_s`$. All 75 smooth values are earlier work. Only the locally flat side comes from here.

Two rows stay open: L11a192{0} and L11n118{1} have $`g_t\in\{0,1\}`$ although $`g_{\mathbb Z}=1`$.

**4. A realization theorem.** For every $`r\ge2`$ and integers $`0\le a\le b`$, $`a\le c`$, infinitely many nonsplit oriented $`r`$-component links have
```math
(g_t,g_{\mathbb Z},g_{\rm alg},g_s)=(a,b,b,c).
```
One may also choose any tree on the components, prescribe positive multiples of three as absolute linking numbers along its edges, and ask for zero elsewhere. The proof is a connected-sum construction from standard pieces: twisted annuli, pretzel knots and positive untwisted Whitehead doubles, detected by the signature, a rank modulo three and the tau invariant. The links are composite in general. The case $`a=b=c=0`$ already follows from [Appenzeller and Quintanilha](https://arxiv.org/abs/2607.12729).

The full argument is in [proof.md](proof.md), the credits and searches in [PRIOR_WORK.md](PRIOR_WORK.md), and the evidence on Question A in [CONJECTURES.md](CONJECTURES.md).

## How an annulus is found

Take a connected Seifert surface of genus $`g`$ with Seifert matrix $`V`$. If some rank-$`2k`$ integral block $`A`$ of $`V`$ has $`\det(tA-A^T)=t^k`$, Feller and Lewark's theorem gives a locally flat surface of genus $`g-k`$ with infinite cyclic complement group. For each of the nine links we give such a block with $`k=g`$. A connected oriented surface of genus zero with two boundary circles is an annulus.

## Checking it

The certificates are exact integer data. Put the third-party tables in [sources/](sources/README.md) first, then use Python 3.12:

```sh
python -m pip install -r requirements.txt
bash verify.sh
```

| Command | What it checks |
|---|---|
| `python check.py` | rows, forms, blocks, lower bounds, agreement with `results.csv` |
| `python congruence_check.py`, `python auxiliary_check.py` | comparison of our Seifert forms with LinkInfo's and Spherogram's |
| `python audit_counts.py`, `python overlap.py` | counts and comparison with earlier tables |
| `python movies.py` | all 485 smooth upper bounds (needs Regina) |
| `python lee_check.py` | the 75 smooth lower bounds, by Lee homology |
| `python mutate.py` | rejects 2,905 corrupted inputs |

`check.py` alone is not enough: the smooth upper bounds need `movies.py`, and the gaps need `lee_check.py`.

`bash verify_lean.sh` replays 1,058 Lean statements (set `FC` to a formal-conjectures checkout built for Lean 4.33.1). They confirm finite matrix, diagram and Lee-homology arithmetic. They contain no topology and not the realization theorem. See [lean/faithfulness.md](lean/faithfulness.md).

## Two listed values that look wrong

The referee compared the other 3,703 LinkInfo rows with classical bounds and found two conflicts. For L11n459{1,1,1} the table lists locally flat genus 0, but signature of absolute value 6, nullity 1 and four components force at least 2, which is the listed smooth value. For L10a165{0,0,0} it lists both genera as 0, but the link is proper with Arf invariant 1, so both are at least 1. We have not reported these to the maintainers.
