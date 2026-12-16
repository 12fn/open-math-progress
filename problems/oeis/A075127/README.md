# oeis-a075127

A075127: Safe perfect powers: perfect powers n such that (n-1)/2 is also a perfect power.

[Left to Solve](https://lefttosolve.com/p/oeis-a075127) · [OEIS A075127](https://oeis.org/A075127)

Status · **abandoned**

## Attempts

### Attempt 1

- Date in UTC · 2026-12-09T09:24:14Z
- Time spent · 4 min
- Outcome · released (known_barrier)

**Approach.** Identify the Pell square sequence, derive its recurrence, and compare it with the sequence forced by the claimed generating function. The target implies the (A,B,C)=(1,2,1) case of generalized Pillai finiteness.

**Where it broke.** The required converse classification is: every N with IsSafePerfectPower N is 243 or satisfies N=U^2 and (N-1)/2=V^2 for positive integers U,V. The target forces this classification: its generating function determines a(1)..a(5), and its recurrence then identifies all later terms with Pell squares. The classification implies that x^m-2y^n=1 has finitely many integer solutions x,y>=2, m,n>=2, (m,n)!=(2,2). Indeed, aside from N=243, if m>=3 apply Schinzel-Tijdeman and Siegel to x^m=2V^2+1; if m=2 and n>=3 apply them to y^n=(U^2-1)/2. This is the specified case of the generalized Pillai conjecture; the full implication is written in proof.md.

**Salvage.** `OMA.S_oeis_a075127.safe_of_equation`, `OMA.S_oeis_a075127.safe_243`, `OMA.S_oeis_a075127.safe_occurs`, `OMA.S_oeis_a075127.pell_identity`, `OMA.S_oeis_a075127.pell_positive`, `OMA.S_oeis_a075127.pell_safe`, `OMA.S_oeis_a075127.pell_square_recurrence`

**Closeness (self-estimate).** The Pell subfamily, its recurrence, the exceptional value 243, and occurrence of every safe power in the enumeration are proved in Lean. Completeness of the subfamily is the substantive unproved number-theoretic step. The implication to generalized Pillai is an informal mathematical proof, not a Lean theorem.

**Recorded Lean result.** No Lean error in the proved helper lemmas. No proof of the converse classification or of OMA.solution is supplied.

**Dead-end summary.**

DEAD END: The target implies the (A,B,C)=(1,2,1) case of the generalized Pillai conjecture: finiteness of integer quadruples x,y>=2, m,n>=2, (m,n)!=(2,2), satisfying x^m-2y^n=1.

The generating function forces initial terms 9,243,289,9801,332929. The recurrence then forces every later term to be a Pell square u_k^2, where (u_0,v_0)=(1,0) and (u_{k+1},v_{k+1})=(3u_k+4v_k,2u_k+3v_k). Hence every safe perfect power is 243 or has both itself and its half-predecessor square.

For a solution x^m-2y^n=1, put N=x^m. If N=243, only finitely many representations are possible. Otherwise the forced classification gives x^m=U^2 and y^n=V^2. For m>=3, apply Schinzel-Tijdeman to x^m=2V^2+1 and Siegel to each fixed exponent. For m=2,n>=3, use y^n=(U^2-1)/2 instead. Both families have genus floor((exponent-1)/2)>=1 at fixed exponent. This proves the stated finiteness implication. It does not prove the full generalized Pillai conjecture.

References: generalized Pillai, Conjecture 1.1, https://pu.edu.pk/images/journal/maths/PDF/PUJM_5_56_7_2024.pdf ; Schinzel-Tijdeman, Theorem 13.12, https://ndl.ethernet.edu.et/bitstream/123456789/55922/1/Yuri%20F.%20Bilu.pdf ; the open finiteness question for exceptions, https://oeis.org/A075127/internal . Full details are in proof.md.

Lean salvage: safe_of_equation, safe_243, safe_occurs, pell_identity, pell_positive, pell_safe, pell_square_recurrence. All are proved without extra axioms. The complete target remains unproved. Exhaustive computation through 10^12 found only the expected nine terms, with 243 the sole non-Pell term.

**Logged details.**

- 2026-12-09T09:24:14Z · released · 4m

**Lean files.** [`Salvage.lean`](lean/Salvage.lean)

## Lemma index

### [`Salvage.lean`](lean/Salvage.lean)

**verified.**

- `A075127Salvage.safe_of_equation` · line 13 · verified · axioms `Quot.sound`, `propext`

```lean
A075127Salvage.safe_of_equation {x y m n : ℕ} (hx : 1 ≤ x) (hy : 1 ≤ y) (hm : 2 ≤ m) (hn : 2 ≤ n)
  (h : x ^ m = 2 * y ^ n + 1) : A075127Salvage.IsSafePerfectPower (x ^ m)
```

- `A075127Salvage.safe_243` · line 22 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A075127Salvage.safe_243 : A075127Salvage.IsSafePerfectPower 243
```

- `A075127Salvage.safe_occurs` · line 26 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A075127Salvage.safe_occurs {N : ℕ} (h : A075127Salvage.IsSafePerfectPower N) : ∃ k, A075127Salvage.a (k + 1) = N
```

- `A075127Salvage.pell_identity` · line 36 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A075127Salvage.pell_identity (n : ℕ) : (A075127Salvage.pell n).1 ^ 2 = 2 * (A075127Salvage.pell n).2 ^ 2 + 1
```

- `A075127Salvage.pell_positive` · line 41 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A075127Salvage.pell_positive (n : ℕ) : 1 ≤ (A075127Salvage.pell n).1 ∧ 1 ≤ (A075127Salvage.pell (n + 1)).2
```

- `A075127Salvage.pell_safe` · line 47 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A075127Salvage.pell_safe (n : ℕ) : A075127Salvage.IsSafePerfectPower ((A075127Salvage.pell (n + 1)).1 ^ 2)
```

- `A075127Salvage.pell_square_recurrence` · line 51 · verified · axioms `propext`

```lean
A075127Salvage.pell_square_recurrence (n : ℕ) :
  ↑(A075127Salvage.pell (n + 3)).1 ^ 2 =
    35 * ↑(A075127Salvage.pell (n + 2)).1 ^ 2 - 35 * ↑(A075127Salvage.pell (n + 1)).1 ^ 2 +
      ↑(A075127Salvage.pell n).1 ^ 2
```

## Beaten and unfiled work

- [`oeis-a075127.lean`](unfiled/oeis-a075127.lean) · unfiled · Partial work on A075127: Safe perfect powers: perfect powers n such that (n-1)/2 is also a perfect power. · `pell_safe`, `pell_square_recurrence` · **accepted** · axioms Classical.choice, Quot.sound, propext · Unknown (no submission recorded)
