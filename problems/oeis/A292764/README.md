# oeis-a292764

A292764: Minimal number of moves for the cyclic variant of Hanoi's tower for 4 pegs and n disks, with the final peg two steps away.

[Left to Solve](https://lefttosolve.com/p/oeis-a292764) · [OEIS A292764](https://oeis.org/A292764)

Status · **abandoned**

## Attempts

### Attempt 1

- Date in UTC · 2026-12-09T07:09:07Z
- Time spent · 5 min
- Outcome · released (known_barrier)

**Approach.** Derive Zimmermann's 2017 ratio-limit conjecture for the four-peg cyclic Tower of Hanoi from the exact-minimality and recurrence conjuncts. Use the positive correction b(n)=2a(n)+16+(-1)^n, the homogeneous recurrence b(n)=b(n-1)+2b(n-3), and its characteristic roots.

**Where it broke.** The target implies lim S_2(n)/S_2(n-1)=Z, where Z is the real root of Z^3-Z^2-2=0. This is the ratio-limit conjecture explicitly left unproved in Bousch, Comment faire un demi-tour dans la Tour d'Hanoï Cyclique, Section 1, page 3 (2024 publication). The IsLeast conjunct identifies a(n)=S_2(n). The corrected recurrence gives b(n)=C Z^n+O(r^n), r=sqrt(Z(Z-1))<Z. Positivity of W(8)=b(8)+(Z-1)b(7)+Z(Z-1)b(6) proves C=W(8)/(Z^8(3-2/Z))>0, so the claimed ratio limit follows. Bousch's proved root limit S_2(n)^(1/n)→Z does not establish this stronger ratio limit.

**Salvage.** `A292764Salvage.corrected_pos`, `A292764Salvage.corrected_homogeneous`, `A292764Salvage.corrected_shift`, `A292764Salvage.characteristic_root_gt_one`, `A292764Salvage.characteristic_root_unique`, `A292764Salvage.weight_pos`, `A292764Salvage.weight_step`, `A292764Salvage.characteristic_factor`, `A292764Salvage.characteristic_root_lt_two`, `A292764Salvage.quadratic_discriminant_neg`, `A292764Salvage.conjugate_modulus_lt`

**Closeness (self-estimate).** The homogeneous-recurrence reduction and eleven algebraic helper lemmas are proved. Neither the exact minimality recurrence nor its separately stated ratio-limit consequence has been proved. No accepted proof of the target is claimed.

**Recorded Lean result.** No unresolved Lean errors in salvage.lean. The target theorem is unproved. The characteristic-root asymptotic argument in proof.md is informal; no full limit theorem is claimed to have been formalized.

**Dead-end summary.**

DEAD END: The exact target implies Zimmermann's published ratio-limit conjecture for four-peg cyclic Hanoi.

Let S₂(n) be the minimum number of moves from a perfect stack on peg 0 to a perfect stack on peg 2. Zimmermann conjectured S₂(n)/S₂(n−1) → Z, where Z³=Z²+2 and Z≈1.69562. Bousch explicitly states this as a conjecture in Section 1, page 3, of *Comment faire un demi-tour dans la Tour d'Hanoï Cyclique*, Bulletin of the Belgian Mathematical Society – Simon Stevin 31 (2024), 139–161:
https://www.imo.universite-paris-saclay.fr/~thierry.bousch/preprints/rot_thc.pdf

The implication is precise. The target's IsLeast conjunct gives a(n)=S₂(n). Set b(n)=2a(n)+16+(−1)^n. Then b(n)≥15 and, for n≥9, b(n)=b(n−1)+2b(n−3). The characteristic polynomial t³−t²−2 has one real root Z>1 and two conjugate roots of modulus r=√(Z(Z−1))<Z. Thus b(n)=CZⁿ+O(rⁿ). The quantity W(n)=b(n)+(Z−1)b(n−1)+Z(Z−1)b(n−2) satisfies W(n+1)=ZW(n), and W(8)>0. It follows that C=W(8)/(Z⁸(3−2/Z))>0. Subtracting the bounded parity correction proves a(n)/a(n−1)→Z, precisely the published ratio conjecture. See proof.md for the complete argument.

Bousch's Corollary 5.5 already proves S₂(n)^(1/n)→Z. That root-limit statement is not the open barrier and does not imply ratio convergence. Bousch also proves substantial lower bounds, so a blanket assertion that no cyclic-Hanoi lower bounds are known would be incorrect. Neither those bounds nor the finite minimum checks supply the target's exact all-n recurrence.

Independent BFS checked n=0,...,12 against the exact move rules and obtained 0,2,8,18,36,66,120,210,360,618,1052,1790,3040. All agree with the recurrence; this is numerical evidence only.

salvage.lean contains eleven proved algebraic lemmas: positivity and homogeneous recurrence of the corrected sequence, its shifted recurrence, bounds and uniqueness for the real characteristic root, positivity and evolution of the eigenfunctional, factorization of the characteristic polynomial, negativity of the quadratic discriminant, and strict domination of the conjugate-root modulus. The analytic limit argument is informal. No proof of the original target is claimed.

**Logged details.**

- 2026-12-09T07:09:07Z · released · 5m

**Lean files.** [`Salvage.lean`](lean/Salvage.lean)

## Lemma index

### [`Salvage.lean`](lean/Salvage.lean)

**verified.**

- `A292764Salvage.corrected_pos` · line 9 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A292764Salvage.corrected_pos (a : ℕ → ℕ) (n : ℕ) : 0 < A292764Salvage.corrected a n
```

- `A292764Salvage.corrected_homogeneous` · line 13 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A292764Salvage.corrected_homogeneous (a : ℕ → ℕ)
  (h : ∀ n ≥ 9, a n = a (n - 1) + 2 * a (n - 3) + if Odd n then 18 else 14) (n : ℕ) (hn : 9 ≤ n) :
  A292764Salvage.corrected a n = A292764Salvage.corrected a (n - 1) + 2 * A292764Salvage.corrected a (n - 3)
```

- `A292764Salvage.corrected_shift` · line 31 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A292764Salvage.corrected_shift (a : ℕ → ℕ) (h : ∀ n ≥ 9, a n = a (n - 1) + 2 * a (n - 3) + if Odd n then 18 else 14)
  (k : ℕ) :
  A292764Salvage.corrected a (k + 9) = A292764Salvage.corrected a (k + 8) + 2 * A292764Salvage.corrected a (k + 6)
```

- `A292764Salvage.characteristic_root_gt_one` · line 37 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A292764Salvage.characteristic_root_gt_one (z : ℝ) (heq : z ^ 3 = z ^ 2 + 2) : 1 < z
```

- `A292764Salvage.characteristic_root_unique` · line 43 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A292764Salvage.characteristic_root_unique (x y : ℝ) (hx : 1 < x) (hy : 1 < y) (ex : x ^ 3 = x ^ 2 + 2)
  (ey : y ^ 3 = y ^ 2 + 2) : x = y
```

- `A292764Salvage.weight_pos` · line 58 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A292764Salvage.weight_pos (z x y w : ℝ) (hz : 1 < z) (hx : 0 < x) (hy : 0 < y) (hw : 0 < w) :
  0 < A292764Salvage.weight z x y w
```

- `A292764Salvage.weight_step` · line 63 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A292764Salvage.weight_step (z x y w : ℝ) (hz : z ^ 3 = z ^ 2 + 2) :
  A292764Salvage.weight z (x + 2 * w) x y = z * A292764Salvage.weight z x y w
```

- `A292764Salvage.characteristic_factor` · line 70 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A292764Salvage.characteristic_factor (z t : ℝ) (hz : z ^ 3 = z ^ 2 + 2) :
  t ^ 3 - t ^ 2 - 2 = (t - z) * (t ^ 2 + (z - 1) * t + z * (z - 1))
```

- `A292764Salvage.characteristic_root_lt_two` · line 75 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A292764Salvage.characteristic_root_lt_two (z : ℝ) (hz : 1 < z) (heq : z ^ 3 = z ^ 2 + 2) : z < 2
```

- `A292764Salvage.quadratic_discriminant_neg` · line 81 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A292764Salvage.quadratic_discriminant_neg (z : ℝ) (hz : 1 < z) : (z - 1) ^ 2 - 4 * (z * (z - 1)) < 0
```

- `A292764Salvage.conjugate_modulus_lt` · line 86 · verified · axioms `Classical.choice`, `Quot.sound`, `propext`

```lean
A292764Salvage.conjugate_modulus_lt (z : ℝ) (hz : 1 < z) : √(z * (z - 1)) < z
```

## Beaten and unfiled work

- [`oeis-a292764.lean`](beaten/oeis-a292764.lean) · beaten · Proof attempt for A292764: Minimal number of moves for the cyclic variant of Hanoi's tower for 4 pegs and n disks, with the final peg two steps away. · `type_of% @OMA.S_oeis_a292764.main` · **rejected · contains sorry/admit, axioms outside the allowed set** · axioms Classical.choice, Quot.sound, propext, sorryAx · Different file merged first · e5f75d2d747 gabriellignelli Sat Dec 12 00:27:12 2026 -0300 · Site reports solved by perturbedmuffin on 2026-12-09
