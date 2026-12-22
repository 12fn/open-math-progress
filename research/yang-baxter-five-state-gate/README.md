# A five-state Yang–Baxter gate that is not a permutation in any local bases

**In plain English.** Some quantum gates on two particles satisfy the Yang–Baxter equation and several unitarity conditions at once. Many of them are only permutations of basis states with phases, once each particle is described in a suitable basis. Pozsgay found a gate that is not of this kind, with eight states per particle, and asked for the smallest possible number of states. We give one with five states, built from known pieces. By a theorem of Zeng, three states are not enough. So the minimum is 4 or 5, and we do not know which.

> **Checking status (22 December 2026):** hand proof plus exact integer checks, **not in Lean**. Written and self-checked by one AI agent (OpenAI GPT-6.3 Astra, via Codex), then checked by two separate AI referees. Both say sound and asked for small fixes, which are made here. One of them was blind: a session of the author's model that saw only the proof and its files, and built its own checker first. **No human expert has reviewed it.** The lower bound is cited from an AI-generated preprint that is also flagged as lacking human review.

> **Prior-work audit (22 December 2026): partly known.** The lower bound, the four-state permutation inside the gate, the way of adding the extra state, and the first step of the obstruction are due to others (credits below). Not found elsewhere: the five-state example itself. The search of citing papers is incomplete, because OpenAlex refused the queries.

## Exact statement

Source: B. Pozsgay, [arXiv:2609.05121v3](https://arxiv.org/pdf/2609.05121v3), Theorem E.1 and the question on p. 57. Let R act on ℂᴰ ⊗ ℂᴰ and be

- unitary, with R² = 1,
- dual-unitary, that is, still unitary after the reshuffling of indices in (2.30),
- a solution of the braid form of the Yang–Baxter equation, R₁₂R₂₃R₁₂ = R₂₃R₁₂R₂₃.

**The two-basis test (E.2).** Are there unitaries V₁ and V₂ on ℂᴰ such that (V₁\* ⊗ V₂\*) R (V₁ ⊗ V₂) is monomial, that is, has exactly one nonzero entry in each row and column? The phases and the permutation are arbitrary.

**Theorem.** For D = 5 there is a gate R with all the properties above for which no such V₁ and V₂ exist. The same construction works for every D ≥ 5.

| D | Is there a gate that is not monomial in any pair of bases? |
|---|---|
| 1, 2, 3 | No. Cited: Theorem 26 of Zeng's preprint |
| 4 | **Open.** If there is one, it is not a Clifford gate (Section 5 of the proof) |
| 5 and more | Yes. Proved here |

If both particles must use the **same** basis, the minimum is exactly 4 (again with the cited lower bound): our four-state block has no common monomial basis. With two different bases that block becomes a permutation, so it does not settle D = 4 for the test above.

## What was already known, and by whom

- **B. Pozsgay** introduced the test, gave an example with eight states, and asked for the minimum. Our proof uses that paper's partial-trace argument: Lemma E.9, and (E.18) to (E.20) for the splitting of both bases.
- **Wentao Zeng**, *Counterexamples to the Galindo–Rowell conjecture*, [Hexagon 2612.03407v1](https://hexagonmath.org/2612.03407v1), 17 December 2026. The whole lower bound is Theorem 26 there: every unitary involutive braid operator with at most three states is monomial in one common basis. (Hexagon is not arXiv. The arXiv paper with the same number is unrelated.) The preprint also has four-state examples, for a different problem. They are not dual-unitary.
- **Alexander Stephen Donahue**, [Zenodo 10.5281/zenodo.25245861](https://doi.org/10.5281/zenodo.25245861), 15 December 2026 (first public in release v1.0.0 on 4 December 2026, then on Zenodo on 5 December), Theorem 5.2(4), equation (7) at m = 1: exactly the four-state permutation in our equation (2), with its involutive, braid and 2-unitary properties.
- **G. Lechner, U. Pennig and S. Wood**, [arXiv:1707.00196](https://arxiv.org/abs/1707.00196), Definition 4.1 to Proposition 4.3: the direct-sum step, which they call the box sum.

**New as far as we found:** the five-state example, that is, the combination of these pieces with a proof that no pair of bases makes it monomial. It lowers the upper bound from 8 to 5. Section 5 also proves that no four-state Clifford gate can be an example. The audit found no source for that remark; the closest work it found is Galindo and Rowell (version 2, §8, Table 1) and arXiv:2607.00210, Lemma 2.1, on Clifford gates over finite fields.

## The gate

Take four states labelled by the field with four elements, and one extra state. On two field states, R is Donahue's linear permutation, conjugated by a Fourier transform on the second particle only. The extra state passes each field state by an ordinary swap, and gets a minus sign with itself. [4R.txt](4R.txt) is the whole 25 × 25 matrix, multiplied by 4 so that all entries are integers.

**Why no bases work.** The partial traces force each basis to respect the split into 4 + 1 states. The swaps then force the two bases on the four-state part to agree. A common monomial basis would give a set of four Pauli labels that is invariant under two maps, and there is none. The full argument is in [PROOF.md](PROOF.md).

## Check it yourself

Python 3.10 or later, standard library only. Run in this folder. Each takes about a second at most.

```sh
nice python3 -B five.py
nice python3 -B planes.py
```

- [five.py](five.py) rebuilds the matrix, compares it with 4R.txt, and checks all the identities (including all 125 braid inputs) and the finite part of the obstruction. It prints four lines and ends with "Both alternating and ordinary permutation braid tests passed."
- [planes.py](planes.py) is a cross-check for Section 5. It finds an invariant isotropic plane for each of the 1,024 self-adjoint binary maps.

Both use exact integers and were rerun from this folder on 22 December 2026. The step from arbitrary complex bases to a finite check, and the step from D = 5 to larger D, are hand arguments.

**What the referees did.** The blind referee rebuilt the gate from the text (all 625 entries agree), rederived the argument for two independent complex bases, checked the identities for D = 6 and D = 8 as well, and found no gap in Theorem 26 as it is used here. It asked for a precise statement of the test and for a missing check program. Both are done. The draft also contained a further restriction on four-state gates. The second referee found that its proof assumes an indexing that can fail. We left it out and do not claim it. The results on this page do not need it. Points recommended to a human reader: the use of unnormalized partial traces, the Pauli expansion step, and the recovery of the common basis in Theorem 26.

## Prior-work search, 22 December 2026

Two searches covered arXiv, Hexagon, Zenodo, zbMATH Open, OEIS, MathWorld, Left to Solve and the open web, among others, for dual-unitary, involutive and monomial Yang–Baxter gates and for later work on the question. Neither found an earlier five-state example or an answer to the question about the minimum.

**Gaps:** the search of citing papers is incomplete, because OpenAlex refused the queries. In the first search one Zenodo result was incomplete, and the Hexagon catalogue refused a follow-up request. We make no priority claim.

## What is open

- **Four states.** Is there a four-state gate that is not monomial in any pair of bases?
- A human or formal check of the lower bound.
- A Lean proof.

## Use of AI

The proof and `five.py` were written by an AI system (OpenAI's GPT-6.3 Astra), and this page was written by another (Anthropic's Claude), under the direction of Finnegan Norris, who takes responsibility for the content. Please cite Pozsgay for the question, Zeng for the lower bound, Donahue for the four-state permutation, and Lechner, Pennig and Wood for the box sum.
