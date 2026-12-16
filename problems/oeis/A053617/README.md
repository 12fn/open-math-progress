# oeis-a053617

A053617: Number of permutations of length n which avoid the patterns 1234 and 1324.

[Left to Solve](https://lefttosolve.com/p/oeis-a053617) · [OEIS A053617](https://oeis.org/A053617)

Status · **abandoned**

## Attempts

### Attempt 1

- Date in UTC · 2026-12-09T08:52:37Z
- Time spent · 3 min
- Outcome · released (known_barrier)

**Approach.** Identify the avoidance class by the value-complement involution; transfer the target to the published non-D-finiteness problem for Av(4231,4321).

**Where it broke.** The remaining assertion is that F(x)=sum_n |Av_n(4231,4321)| x^n is not D-finite: Pantone's 2015 non-D-finiteness conjecture, discussed by Albert, Homberger, Pantone, Shar and Vatter in Section 5.2 of arXiv:1510.00269v4. The exact implication is: a(n)=|Av_n(4231,4321)| by value complement; if F were D-finite, its coefficients would satisfy an eventual nonzero polynomial-coefficient recurrence; multiplying every coefficient by product_{k<N}(X-k) gives the all-n recurrence forbidden by the target. Thus the target would settle this published open non-D-finiteness problem.

**Salvage.** `OMA.S_oeis_a053617.complement_lt`, `OMA.S_oeis_a053617.occ_complement`, `OMA.S_oeis_a053617.occ_complement_4321`, `OMA.S_oeis_a053617.occ_complement_4231`, `OMA.S_oeis_a053617.complement_involutive`, `OMA.S_oeis_a053617.a_eq_complement_count`

**Closeness (self-estimate).** The counting-sequence identification with Av(4231,4321) is kernel-checked. The non-D-finiteness assertion remains wholly unproved; finite enumeration is not evidence sufficient for that assertion.

**Recorded Lean result.** None in the six salvage lemmas: lake env lean salvage.lean exits 0. No proof of the target is claimed.

**Dead-end summary.**

DEAD END: known barrier — the non-D-finiteness problem for Av(4231,4321).

The exact target would prove Pantone's 2015 non-D-finiteness conjecture for
this avoidance class. Value complement σ(i) ↦ n−1−σ(i) bijects
Av_n(1234,1324) with Av_n(4321,4231). The lemma `a_eq_complement_count`
in `salvage.lean` proves equality of these counts for every n.
D-finiteness of the latter generating function would yield an eventual
P-recursion. Multiplication of its coefficient polynomials by
∏_{k<N}(X−k) makes the recurrence valid at all n without annihilating
its leading polynomial. This contradicts precisely the requested target.

This is the non-D-finiteness problem discussed in Section 5.2 of
https://arxiv.org/abs/1510.00269 and recorded in
https://oeis.org/A053617/internal . Conjecture 5.4 in the paper is stronger:
it asserts non-differential-algebraicity for three classes. The target
would settle the non-D-finiteness question for Av(4231,4321), not the
whole stronger conjecture.

The November 2026 update at
https://dmtcs.episciences.org/en/articles/17543/download reports announced
non-D-finiteness proofs for Av(4123,4312) and Av(4231,4123,4312).
Neither is the target class. No complete proof of this target was found.

Independent computation gives 1,1,2,6,22,90,396,1837,8864,44074,224352
through n=10, with independent brute-force checking through n=8.
These checks cannot rule out polynomial-coefficient recurrences of
arbitrary order and degree.

The six proved Lean lemmas are `complement_lt`, `occ_complement`,
`occ_complement_4321`, `occ_complement_4231`, `complement_involutive`,
and `a_eq_complement_count`, in namespace `OMA.S_oeis_a053617`.
They compile with `lake env lean`; no proof of the target is claimed.
The coefficient-series equivalence and the exceptional-index multiplier
argument are explained informally in `proof.md`, not formalized here.

**Logged details.**

- 2026-12-09T08:52:37Z · released · 3m

**Lean files.** [`Salvage.lean`](lean/Salvage.lean)

## Lemma index

### [`Salvage.lean`](lean/Salvage.lean)

**verified.**

- `OMA.S_oeis_a053617.complement_lt` · line 46 · verified · axioms `Quot.sound`, `propext`

```lean
OMA.S_oeis_a053617.complement_lt {n : ℕ} (σ : Equiv.Perm (Fin n)) (i j : Fin n) :
  (OMA.S_oeis_a053617.complement σ) i < (OMA.S_oeis_a053617.complement σ) j ↔ σ j < σ i
```

- `OMA.S_oeis_a053617.occ_complement` · line 50 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a053617.occ_complement {n : ℕ} (σ : Equiv.Perm (Fin n)) (q q' : Fin 4 → ℕ)
  (hq : ∀ (i j : Fin 4), q' i < q' j ↔ q j < q i) :
  OMA.S_oeis_a053617.occ (OMA.S_oeis_a053617.complement σ) q' = OMA.S_oeis_a053617.occ σ q
```

- `OMA.S_oeis_a053617.occ_complement_4321` · line 68 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a053617.occ_complement_4321 {n : ℕ} (σ : Equiv.Perm (Fin n)) :
  OMA.S_oeis_a053617.occ (OMA.S_oeis_a053617.complement σ) ![4, 3, 2, 1] = OMA.S_oeis_a053617.occ σ ![1, 2, 3, 4]
```

- `OMA.S_oeis_a053617.occ_complement_4231` · line 74 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a053617.occ_complement_4231 {n : ℕ} (σ : Equiv.Perm (Fin n)) :
  OMA.S_oeis_a053617.occ (OMA.S_oeis_a053617.complement σ) ![4, 2, 3, 1] = OMA.S_oeis_a053617.occ σ ![1, 3, 2, 4]
```

- `OMA.S_oeis_a053617.complement_involutive` · line 80 · verified · axioms `Quot.sound`, `propext`

```lean
OMA.S_oeis_a053617.complement_involutive {n : ℕ} (σ : Equiv.Perm (Fin n)) :
  OMA.S_oeis_a053617.complement (OMA.S_oeis_a053617.complement σ) = σ
```

- `OMA.S_oeis_a053617.a_eq_complement_count` · line 85 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
OMA.S_oeis_a053617.a_eq_complement_count (n : ℕ) :
  OMA.S_oeis_a053617.a n =
    {σ | OMA.S_oeis_a053617.occ σ ![4, 3, 2, 1] = 0 ∧ OMA.S_oeis_a053617.occ σ ![4, 2, 3, 1] = 0}.card
```

## Beaten and unfiled work

- [`oeis-a053617.lean`](unfiled/oeis-a053617.lean) · unfiled · Proof attempt for A053617: Number of permutations of length n which avoid the patterns 1234 and 1324. · `type_of% @OMA.S_oeis_a053617.main` · **rejected · contains sorry/admit, axioms outside the allowed set** · axioms Classical.choice, Quot.sound, propext, sorryAx · Unknown (no submission recorded)
