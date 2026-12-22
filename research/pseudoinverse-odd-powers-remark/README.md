# A remark on Pressman's conjecture about odd powers of a pseudoinverse

**In plain English.** Irwin Pressman studied a large matrix M built from an odd number of smaller matrices, and proved that the odd powers of M always have zeros in certain fixed places. Pressman conjectured that the odd powers of its pseudoinverse M⁺ have zeros in the same places. That is true, and it follows in a few lines from facts already in Pressman's paper and in Penrose's paper of 1955. This is a short remark, not a new theorem about pseudoinverses.

> **Checking status (22 December 2026):** short hand proof, **not in Lean**. Written and self-checked by one AI agent (OpenAI's GPT-6.3 Astra), then checked by an AI referee from a different model family (Anthropic's Claude), which wrote its own program. Verdict: sound, and the argument is standard. The referee suggested the shorter proof given here. **No human expert has reviewed it.**

> **Prior-work audit (22 December 2026):** no earlier written answer found, but the conclusion follows directly from published identities. It may well be known.

## Statement

I. S. Pressman, *Generalized Commutators and the Moore–Penrose Inverse*, Electronic Journal of Linear Algebra 37 (2021), 598–612, [DOI 10.13001/ela.2021.4991](https://doi.org/10.13001/ela.2021.4991), p. 607, directly after Theorem 4.4:

> Denote the Moore–Penrose inverse of M by M⁺. Based on experimental evidence, we conjecture that (M⁺)^(2q+1) ∘ P^⋄ = O for q = 1, ….

Here M is the matrix of the map X ↦ [A₁ | … | A_k | X], the alternating sum of all products of the n × n matrices A₁, …, A_k, X. P^⋄ is the permutation matrix that transposes X, and ∘ is the entrywise product.

**Remark.** The conjecture is true as intended, that is, for odd k. It also holds for q = 0.

**Proof in three lines.** By Pressman's Lemma 2.8 and Theorem 2.9(i), MP is skew-symmetric. By Penrose's rules, its pseudoinverse (MP)⁺ = PM⁺ is then skew-symmetric too. So P Y P = −Yᵀ for every odd power Y of M⁺, hence PY has zero diagonal, and those diagonal entries are the entries of Y that P selects. Details are in [PROOF.md](PROOF.md).

**About even k.** The conjecture does not repeat the words "k odd" from Theorem 4.4, but they are clearly meant. For even k the pattern already fails for M itself: with n = k = 2, A₁ = E₁₂ and A₂ = E₂₁, M has the entry 2 in one of the places in question. So this is not an error in the paper, and we do not call it one.

## Who did what

- **Pressman (2021):** the setting, the symmetry of M (credited there in part to Dixon and Pressman, 2018), the zeros for the powers of M, and the conjecture.
- **Penrose (1955):** the rules for the pseudoinverse of a transpose, a multiple and an orthogonal product.
- **This page:** only the observation that these two together answer the question.

## Check it yourself

```sh
sh check.sh        # Python 3.8 or later, standard library, a few seconds
sh check.sh all    # also the referee's program (NumPy and SymPy)
```

| Program | What it does |
|---|---|
| [check.py](check.py) | Exact fractions: the zeros for small odd cases with powers 1, 3, 5 and 7. For n = k = 2, 126 of the 256 pairs of 0–1 matrices break the pattern at the cube ([check.out](check.out)) |
| [audit/pinv.py](audit/pinv.py) (written by the referee) | Random real and complex cases with n = 2 to 4 and k = 0 to 5, and the same count of 126 done separately ([pinv.out](audit/pinv.out)) |

The proof does not use the programs.

**Referee fixes applied.** The page leads with "true as intended". Theorem 2.9(i) is credited. The shorter proof replaces the longer one, and the general version is reduced to one sentence.

## Not checked

- The 2018 paper by Dixon and Pressman.
- Pressman's other conjectures, on nullity and rank, which are different questions.

The prior-work searches found no paper citing Pressman's, and no earlier statement of the remark. We make no claim of priority.

## Use of AI

The original proof and `check.py` were written by an AI system (OpenAI's GPT-6.3 Astra). The program in `audit/` and the shorter proof come from the AI referee (Anthropic's Claude). Another Claude agent wrote up both pages. The work was directed by Finnegan Norris. Please cite Pressman and Penrose.
