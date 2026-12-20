# Exact first thresholds for Gaiser's Open Question 6.4


**Standalone repository with a draft paper:** [12fn/restricted-schur-thresholds](https://github.com/12fn/restricted-schur-thresholds).
> **Trust.** The threshold theorem for every ℓ ≥ 3 and both variants is kernel-checked in Lean 4 (`Schur.gaiser`, `Schur.literal`; standard axioms only). Two independent automated referee audits ([audit-opus](audit-opus/AUDIT.md), [audit-astra](audit-astra/AUDIT.md)) both return SOUND, with independent exact solvers confirming K(ℓ) for ℓ = 3..40 and the failure below it for ℓ ≤ 26. **Note on the source:** the paper's introduction defines the relaxed variant with c(S) ≥ ℓ+1 while p. 12 prints c(S) ≥ ℓ; under the printed definition no threshold exists, and the paper's own p. 12 identities S_r(k; k̃) = S*_r(k) and S_2(k; 2̃) = k²+2k would fail. Both readings are settled here. No human has checked the argument line by line.


**Verdict.** Solved for every $\ell\ge3$. The thresholds for exactly and at least $\ell$ distinct **summand** values coincide. The paper has an indexing discrepancy. Under the literal p. 12 definition of the tilde variant, no such threshold exists. Both readings are covered.

## Source question

Collier Gaiser, [*Restricted generalized Schur numbers*, arXiv:2608.08789v1, p. 12](https://arxiv.org/pdf/2608.08789v1#page=12).

> **Open Question 6.4.** Let $\ell\geq 3$. What is the smallest $K\in\mathbb N$ such that
> $$S_2(k;\ell)=k^2+\left[\frac{(\ell+1)(\ell-2)}{2}+2\right]k+\ell(\ell-2)$$
> for all $k\geq K$? What about $S_2(k;\tilde\ell)$?

## Answer

For each $1\le s<\ell$, define
$$
 C=\binom\ell2,\qquad a_s=\ell+C-s(\ell-1-s),\qquad
 b_s=s\binom{\ell-1}{2}-(\ell-1)s^2-C.
$$

The first threshold for **both** summand conventions is
$$
\boxed{K(\ell)=\ell+\max\left\{
 \mathbf 1_{\ell\ge5},\ 
 \max_{1\le s<\ell}\left\lceil
 \frac{\sqrt{a_s^2+4\max(0,b_s)}-a_s}{2}
 \right\rceil\right\}.}
$$

Equivalently, $m=K-\ell$ is the least nonnegative integer with $m\ge\mathbf 1_{\ell\ge5}$ and $m(a_s+m)\ge b_s$ for all $s$. Both numbers strictly exceed the displayed Schur polynomial at **every** $\ell\le k<K$. Here are initial ranges from the [verified table](cert/starts.txt).

| $\ell$ | $K(\ell)$ |
|---|---|
| 3–4 | $\ell$ |
| 5–18 | $\ell+1$ |
| 19–23 | $\ell+2$ |
| 24–29 | $\ell+3$ |
| 30–34 | $\ell+4$ |

**Prior work (audited 19 December 2026).**

Puyi Sun ([29 October](https://zenodo.org/records/23752136) and [8 November 2026](https://zenodo.org/records/24050500)) reported computer-assisted proof candidates for both summand conventions through ℓ = 20, with K = ℓ for 3–4, ℓ+1 for 5–18 and ℓ+2 for 19–20. [Sun’s paper](https://github.com/PYCSON/restricted-schur-proofs/blob/v1.3.0/paper/restricted-schur-v1.3.pdf) gives K = ((1+√2)/2)ℓ + O(1). Proposition 19 gives the lower constructions for the failed inequalities and §10 asks whether the first offset after the last failure suffices. [Pith](https://pith.science/paper/2608.08789) (14 August 2026) and Sun §10.4 already flagged the indexing problem. Under the literal reading, [Gaiser’s eventual formula](https://arxiv.org/pdf/2608.08789v1#page=12) for ℓ−1 rules out the proposed threshold.

Our contribution is the matching upper proof beyond 20 for both intended conventions, completing Sun’s proposed characterization.

The [proof](proof.md) obtains the inequalities from explicit colourings. For the converse, a red sum and a blue sum of $k-1$ terms give a period of an avoiding colouring above their supports. Consecutive periods force a constant interval. If there is too little space for that contradiction, the first blue sum has to be large, leaving enough red numbers below the $\ell$th blue to represent that sum in red too. Fourteen finite cases complete the proof.

**Indexing.** The introduction uses $c(S)\ge\ell+1$ for the relaxation, consistent with Corollary 6.3. Page 12 prints $c(S)\ge\ell$. The sum itself contributes one different value. The printed inequality therefore allows exactly $\ell-1$ distinct summands. Their eventual upper bound falls strictly below the proposed polynomial, so the literal version has **no** $K$.

## Verification and trust

* [proof.md](proof.md) gives the proof for arbitrary parameters and the finite inference rules. [check.py](check.py) is a standalone verifier implemented independently of [search.py](search.py), [poly.py](poly.py) and [threshold.py](threshold.py). It checks the case trees directly, verifies the polynomial certificates by integer interpolation and recomputes the table through $\ell=100$ from the original colour-block sums. [mutate.py](mutate.py) checks rejection of missing branches, false leaf colours, a corrupted coefficient and an incorrect threshold.
* **Lean 4.33.1 with Mathlib.** [Schur.gaiser](lean/Closed.lean) proves the closed formula is the least threshold for either Boolean, using the polynomial as printed. [Schur.criterion and Schur.answer](lean/Threshold.lean) characterize equality and forcing at the target for every admissible pair. [Schur.literal](lean/Literal.lean) handles the printed alternative. The finite proofs use `decide +kernel` with a [proved verifier](lean/Checker.lean). [Negative.lean](lean/Negative.lean) checks rejection of a corrupted tree. See [faithfulness.md](lean/faithfulness.md) and the [build log](lean/verification.log).
* The formal proof uses only `propext`, `Classical.choice` and `Quot.sound`. It is independent of the search's correctness and of the Python arithmetic verifier. The trust assumptions are Lean's kernel and toolchain, the stated axioms and the correspondence of the definitions with the question. The supplementary existence argument below the threshold in the paper proof uses van der Waerden's theorem. It is unnecessary for the least-threshold and failed-forcing statements in Lean.
* No mathematical gap is known in the threshold result. Exact Schur numbers at the exceptional parameters are not determined here. The [prior-work report](PRIOR.md) found no previous general upper proof beyond ℓ = 20. It records two citing works and a separate [three-colour solution of 6.2](https://www.trureturing.org/research/gaiser-restricted-schur-three-colours/). Priority remains unverified.

## Reproduction

Run from this directory. The Python programs require only the standard library. The first command is an optional file-integrity check.

```sh
sha256sum --check certificates.sha256
python3 check.py
python3 mutate.py
python3 threshold.py 3 4 5 19 100
FC=~/lean/formal-conjectures ./lean/check
```

The Lean script regenerates the tree literals, compiles each local source in dependency order, and prints the axiom reports. It uses the existing compiled packages under `$FC/.lake/packages`, the toolchain in `$FC/lean-toolchain` and Linux CPU affinity 0–3. Local compiled objects are disposable.

To regenerate the certificates too, run the following, then repeat the checks above. The search prints $\ell,k$, node count and split count for each tree.

```sh
python3 search.py
python3 poly.py
python3 threshold.py > cert/starts.txt
```

The [work log](NOTES.md) records the investigation and proof repairs. No network access is needed to rerun the mathematical verification.
