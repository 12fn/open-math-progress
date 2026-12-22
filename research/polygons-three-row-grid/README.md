# The exact growth constant for polygons through a 3 × n grid

> **Checking status (22 December 2026):** paper proof, with the polynomial identity, the algebra of the constant and the 22 tabulated values also checked in Lean. The geometric argument and the limit are on paper only. Written by an AI agent (OpenAI GPT-6.3 Astra, via Codex), then attacked by a separate AI referee from another vendor (Anthropic Claude). The referee counted the polygons directly for up to 9 columns, derived the constant a second way and found no error. It asked for more credit to David Eppstein, which was added. On a second machine a different program recounted the polygons for up to 7 columns and confirmed the constant and the next term numerically; the proof itself was not re-read there. **No human expert has reviewed it.**

Let $a_n$ be the number of simple straight-line polygons through all points of a fixed $3\times n$ integer grid, each used once. Flat angles are permitted. We count an undirected polygon once, without identifying images under grid symmetries.

David Eppstein's [OEIS A331235 comment](https://oeis.org/A331235/internal) reads

> Empirically this sequence appears to be asymptotic to phi^(5n)/(66n), where phi is the golden ratio.

With $\varphi=(1+\sqrt5)/2$, the answer is

```math
a_n=\frac{\varphi^{5n}}{D n}
\left(1+\frac{26-11\sqrt5}{10n}+O(n^{-2})\right),
\qquad D=\pi\sqrt{\frac{445+199\sqrt5}{2}}.
```

The strict enclosure **$`66.27113294<D<66.27113295`$** shows that Eppstein's fitted 66 is the exact constant rounded to the nearest integer, about 0.41% low. This confirms the growth rate and the factor $1/n$ that Eppstein read off from the data. The correction term explains why the fitted denominator converges slowly.

## Proof idea and credit

Eppstein's [original article](https://11011110.github.io/blog/2020/01/12/counting-grid-polygonalizations.html) gives the word method, the exponential estimate and the fit. The article also says that a more careful version of the estimate would probably recover the polynomial factor, which is the route taken here. Eppstein's [arXiv paper](https://arxiv.org/abs/2303.00147) concerns general listing algorithms. Zixuan He's [archived half-turn paper](https://github.com/eli3360593302-hue/published-preprints/blob/main/papers/n1208p2-b06-halfturn-grid-polygons/v1.0/Half-turn%20grid%20polygons%20and%20an%20exact%20three-row%20count.pdf) already explains the geometry of the word rules in the proof of Theorem 3. The side runs must be a prefix and a suffix as in Eppstein's counting procedure. That paper counts polygons fixed by a half-turn.

The accompanying proof derives the bijection in both directions. Choosing and interleaving the occupied gaps, then applying Vandermonde's identity, gives for $n\ge2$

```math
a_n=[x^{n-2}]\frac{(1+x)^2}{(1-x)^{2n}}
\sum_{j=0}^{n-1}\binom{n-1}{j}^2 x^{2j}.
```

A second variable enforces equality of the two binomial indices. On the integration circles the unique maximum occurs at $x=\sqrt5-2$, $z=1$. Both angular directions have nonzero Gaussian curvature, giving the factor $1/n$. The two end contributions and the index shifts determine the multiplier. The proof bounds the tails and the integrated Taylor remainder.

## Exact comparisons

All 22 entries in the [OEIS table](https://oeis.org/A331235/b331235.txt) agree exactly, including $a_1=0$. Selected comparisons follow. The last column is rounded to ten decimal places, certified by integer inequalities. The large integers are supplied in full in the certificate.

| $n$ | $a_n$ | $\varphi^{5n}/(n a_n)$ |
|---:|---:|---:|
| 2 | 1 | 61.4959346906 |
| 3 | 8 | 56.8333638807 |
| 4 | 62 | 60.9959674754 |
| 5 | 532 | 63.0680451150 |
| 10 | 43187630 | 65.1662365427 |
| 22 | 67274331104623532042 | 65.8215883828 |
| 100 | supplied in full | 66.1770603965 |
| 500 | supplied in full | 66.2524925890 |
| 2000 | supplied in full | 66.2664806221 |
| 5000 | supplied in full | 66.2692726290 |

## Verification and trust level

**Complete paper proof with partial Lean verification.** The theorem in `proof.md` is independent of all finite experiments. Lean checks the all-width polynomial identity, the saddle and correction algebra, the strict enclosure, and the 22-term evaluation. The planar argument, coefficient interpretation and analytic limit are proved on paper only. See `faithfulness.md` for the exact mapping. Eventual increase of the normalized denominators is proved. The precise onset remains a separate conjecture.

From the distribution's top level, use Python 3.11 or later with the standard library. The supplied certificates are `terms.txt` (width, count, normalized denominator), `oeis.txt` (public table) and `bounds.txt` (strict endpoints). To verify, test rejection and optionally regenerate the term certificate, run

```sh
python3 check.py
python3 mutate.py
python3 generate.py
python3 check.py
```

The independent checker uses a different binomial sum, direct segment enumeration for widths 1–4, exact radical comparisons, and rational bounds for $\pi$. It covers widths 1–100, 500, 2000 and 5000. The mutation suite requires rejection of changes to two counts, a decimal, an OEIS entry and the interval.

For the Lean checks use a built Formal Conjectures checkout with Lean 4.33.1 and Mathlib. Set `FC` to that checkout if it differs from the runner's default. `lean` must be on your PATH. Run

```sh
(cd lean && bash run.sh && bash mutate.sh)
```

The second script rechecks the valid source and requires rejection of a one-unit change to the last OEIS value. The table uses `decide +kernel`. The reported axiom dependencies are contained in propext, Classical.choice and Quot.sound.

## Not claimed

There is no explicit error bound for a given $n$, and no proved point from which the normalized denominators increase. Nothing here covers grids with more than three rows, or counts up to symmetry. The theorem itself is not formally verified.

## Prior work and limits

**What is new here is the sharp asymptotic and its error term.** Eppstein's 2020 article and program already give an exact way to compute every $a_n$, and the coefficient formula above follows from Eppstein's counting rules by Vandermonde's identity. The geometric argument is also in He's paper. The 22 December 2026 recheck found no earlier proof of the constant or the correction term for the unrestricted count. [DataCite](https://api.datacite.org/dois/10.5281/zenodo.25066266) records He's half-turn result (the Zenodo page itself is no longer available, so we cite the archived copy), and [related work](https://api.datacite.org/dois/10.5281/zenodo.25042625) treats reflection-invariant paths. A [backtracking implementation](https://github.com/520Osbert/backtracking_for_polygonizations) is also public. Search coverage cannot rule out unindexed work. Some citation and global search requests were rate-limited. The optional online metadata checks can be repeated with `(cd audit && bash read.sh && python3 screen.py)`. No network is needed for any proof check.
