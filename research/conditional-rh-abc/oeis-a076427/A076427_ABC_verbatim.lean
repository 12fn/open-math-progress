import FormalConjectures.Wikipedia.ABC
import Mathlib

/-!
# Pillai's conjecture (OEIS A076427, A053289) from the abc conjecture

`abc ⟹ for every n ≥ 1 only finitely many pairs of perfect powers differ by n.`

The only hypothesis is `ABCStatement`, a verbatim copy of the statement of `ABC.abc` in
`FormalConjectures/Wikipedia/ABC.lean` (with its `radical`). No effectivity is needed because the
conclusion is a finiteness statement.
-/

namespace Conditional.Pillai

/-- Verbatim copy of `ABC.radical`. -/
def radical (n : ℕ) : ℕ := n.primeFactors.prod id

/-- Verbatim copy of the statement of `ABC.abc`. -/
def ABCStatement : Prop :=
  ∀ (ε : ℝ) (_ : 0 < ε),
    {(a, b, c) : ℕ × ℕ × ℕ | 0 < a ∧ 0 < b ∧ 0 < c ∧ ({a, b, c} : Set ℕ).Pairwise Nat.Coprime ∧
    a + b = c ∧ (radical <| a * b * c : ℝ)^(1 + ε) < c}.Finite

theorem radical_pos (n : ℕ) : 0 < radical n :=
  Finset.prod_pos fun _ hp => (Nat.prime_of_mem_primeFactors hp).pos

theorem radical_dvd_of {N M : ℕ} (h : ∀ p : ℕ, p.Prime → p ∣ N → p ∣ M) : radical N ∣ M := by
  unfold radical
  apply Finset.prod_primes_dvd
  · intro p hp; exact (Nat.prime_of_mem_primeFactors hp).prime
  · intro p hp
    exact h p (Nat.prime_of_mem_primeFactors hp) (Nat.dvd_of_mem_primeFactors hp)

/-- A non-exceptional triple at `ε = 1/10` satisfies `c^10 ≤ rad(abc)^11`. -/
theorem pow_bound_of_not_exceptional {c R : ℕ} (hR : 0 < R)
    (h : ¬ ((R : ℝ) ^ (1 + (1 / 10 : ℝ)) < c)) : c ^ 10 ≤ R ^ 11 := by
  rw [not_lt] at h
  have hR0 : (0 : ℝ) < R := by exact_mod_cast hR
  have h10 : (c : ℝ) ^ 10 ≤ ((R : ℝ) ^ (1 + (1 / 10 : ℝ))) ^ 10 :=
    pow_le_pow_left₀ (Nat.cast_nonneg c) h 10
  have e : ((R : ℝ) ^ (1 + (1 / 10 : ℝ))) ^ 10 = (R : ℝ) ^ 11 := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hR0.le]
    norm_num
  rw [e] at h10
  exact_mod_cast h10

/-- The elementary size bound: if `u = x^a = y^b + n` with `x, y ≥ 1`, `a, b ≥ 2`, then either
`u ≤ n^2` or `(x y)^6 ≤ u^5`. -/
theorem shape {x y a b n u : ℕ} (hx : 0 < x) (hy : 0 < y) (ha : 1 < a) (hb : 1 < b)
    (hn : 0 < n) (hu : u = x ^ a) (huv : u = y ^ b + n) :
    u ≤ n ^ 2 ∨ (x * y) ^ 6 ≤ u ^ 5 := by
  have hx2 : x ^ 2 ≤ u := hu ▸ Nat.pow_le_pow_right hx ha
  have hy2 : y ^ 2 ≤ u := by
    have : y ^ 2 ≤ y ^ b := Nat.pow_le_pow_right hy hb
    omega
  by_cases h3 : 3 ≤ a ∨ 3 ≤ b
  · right
    rcases h3 with h3 | h3
    · have hx3 : x ^ 3 ≤ u := hu ▸ Nat.pow_le_pow_right hx h3
      calc (x * y) ^ 6 = (x ^ 3) ^ 2 * (y ^ 2) ^ 3 := by ring
        _ ≤ u ^ 2 * u ^ 3 := Nat.mul_le_mul (Nat.pow_le_pow_left hx3 2) (Nat.pow_le_pow_left hy2 3)
        _ = u ^ 5 := by ring
    · have hy3 : y ^ 3 ≤ u := by
        have : y ^ 3 ≤ y ^ b := Nat.pow_le_pow_right hy h3
        omega
      calc (x * y) ^ 6 = (x ^ 2) ^ 3 * (y ^ 3) ^ 2 := by ring
        _ ≤ u ^ 3 * u ^ 2 := Nat.mul_le_mul (Nat.pow_le_pow_left hx2 3) (Nat.pow_le_pow_left hy3 2)
        _ = u ^ 5 := by ring
  · left
    have ha2 : a = 2 := by omega
    have hb2 : b = 2 := by omega
    subst ha2 hb2
    -- x^2 = y^2 + n, so y < x and x + y ≤ n
    have hlt : y < x := by
      by_contra hle
      rw [not_lt] at hle
      have : x ^ 2 ≤ y ^ 2 := Nat.pow_le_pow_left hle 2
      omega
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_lt hlt
    have hxn : y + d + 1 ≤ n := by nlinarith
    rw [hu]
    exact Nat.pow_le_pow_left hxn 2

/-- **Pillai from abc**: values `u` of the larger power are bounded. -/
theorem bounded (habc : ABCStatement) (n : ℕ) (hn : 1 ≤ n) :
    ∃ B : ℕ, ∀ x y a b u : ℕ, 0 < x → 0 < y → 1 < a → 1 < b → u = x ^ a → u = y ^ b + n →
      u ≤ B := by
  have hfin := habc (1 / 10) (by norm_num)
  -- a bound for the third coordinates of the exceptional triples
  obtain ⟨M, hM⟩ : ∃ M : ℕ, ∀ t ∈ {(a, b, c) : ℕ × ℕ × ℕ | 0 < a ∧ 0 < b ∧ 0 < c ∧
      ({a, b, c} : Set ℕ).Pairwise Nat.Coprime ∧ a + b = c ∧
      (radical <| a * b * c : ℝ)^(1 + (1 / 10 : ℝ)) < c}, t.2.2 ≤ M := by
    obtain ⟨M, hM⟩ := (hfin.image (fun t : ℕ × ℕ × ℕ => t.2.2)).bddAbove
    exact ⟨M, fun t ht => hM ⟨t, ht, rfl⟩⟩
  refine ⟨M * n + n ^ 126 + n ^ 2, ?_⟩
  intro x y a b u hx hy ha hb hu huv
  have hu0 : 0 < u := by rw [hu]; positivity
  set v := y ^ b with hv
  have hv0 : 0 < v := by rw [hv]; positivity
  rcases shape hx hy ha hb hn hu huv with h2 | h6
  · have : 0 ≤ M * n + n ^ 126 := Nat.zero_le _
    omega
  -- the coprime triple
  set g := Nat.gcd v n with hg
  have hg0 : 0 < g := Nat.gcd_pos_of_pos_left _ hv0
  obtain ⟨A, hA⟩ : g ∣ v := Nat.gcd_dvd_left _ _
  obtain ⟨Bn, hB⟩ : g ∣ n := Nat.gcd_dvd_right _ _
  have hA0 : 0 < A := by
    rcases Nat.eq_zero_or_pos A with rfl | h; · omega
    exact h
  have hB0 : 0 < Bn := by
    rcases Nat.eq_zero_or_pos Bn with rfl | h; · omega
    exact h
  have hcop : Nat.Coprime A Bn := by
    have := Nat.coprime_div_gcd_div_gcd (m := v) (n := n) hg0
    rw [← hg] at this
    rwa [show v / g = A by rw [hA]; exact Nat.mul_div_cancel_left _ hg0,
      show n / g = Bn by rw [hB]; exact Nat.mul_div_cancel_left _ hg0] at this
  set C := A + Bn with hC
  have huC : u = g * C := by rw [huv, hC, mul_add, ← hA, ← hB]
  have hC0 : 0 < C := by omega
  have hAC : Nat.Coprime A C := by rw [hC]; simpa using hcop
  have hBC : Nat.Coprime Bn C := by rw [hC]; simpa using hcop.symm
  have hpair : ({A, Bn, C} : Set ℕ).Pairwise Nat.Coprime := by
    intro p hp q hq hpq
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hp hq
    rcases hp with rfl | rfl | rfl <;> rcases hq with rfl | rfl | rfl <;>
      first | exact absurd rfl hpq | exact hcop | exact hcop.symm | exact hAC | exact hAC.symm
            | exact hBC | exact hBC.symm
  have hgn : g ≤ n := Nat.le_of_dvd hn (Nat.gcd_dvd_right _ _)
  by_cases hex : ((radical (A * Bn * C) : ℕ) : ℝ) ^ (1 + (1 / 10 : ℝ)) < (C : ℝ)
  · -- exceptional triple
    have hmem : (A, Bn, C) ∈ {(a, b, c) : ℕ × ℕ × ℕ | 0 < a ∧ 0 < b ∧ 0 < c ∧
        ({a, b, c} : Set ℕ).Pairwise Nat.Coprime ∧ a + b = c ∧
        (radical <| a * b * c : ℝ)^(1 + (1 / 10 : ℝ)) < c} :=
      ⟨hA0, hB0, hC0, hpair, rfl, hex⟩
    have hCM : C ≤ M := hM _ hmem
    have : u ≤ M * n := by
      rw [huC, Nat.mul_comm]; exact Nat.mul_le_mul hCM hgn
    have : 0 ≤ n ^ 126 + n ^ 2 := Nat.zero_le _
    omega
  · -- generic triple: C^10 ≤ rad^11, rad ∣ x y n
    have hC10 := pow_bound_of_not_exceptional (radical_pos _) hex
    have hdvd : radical (A * Bn * C) ∣ x * y * n := by
      apply radical_dvd_of
      intro p hp hpd
      rcases (Nat.Prime.dvd_mul hp).1 hpd with h1 | h1
      · rcases (Nat.Prime.dvd_mul hp).1 h1 with h2 | h2
        · -- p ∣ A ∣ v = y^b
          have : p ∣ y ^ b := by rw [← hv, hA]; exact Dvd.dvd.mul_left h2 g
          exact Dvd.dvd.mul_right (Dvd.dvd.mul_left (hp.dvd_of_dvd_pow this) x) n
        · exact Dvd.dvd.mul_left (by rw [hB]; exact Dvd.dvd.mul_left h2 g) _
      · have : p ∣ x ^ a := by rw [← hu, huC]; exact Dvd.dvd.mul_left h1 g
        exact Dvd.dvd.mul_right (Dvd.dvd.mul_right (hp.dvd_of_dvd_pow this) y) n
    have hRle : radical (A * Bn * C) ≤ x * y * n := Nat.le_of_dvd (by positivity) hdvd
    have h1 : C ^ 10 ≤ (x * y * n) ^ 11 := hC10.trans (Nat.pow_le_pow_left hRle 11)
    -- u ≤ n C, so u^60 ≤ n^60 C^60 ≤ n^60 (x y n)^66 = n^126 ((xy)^6)^11 ≤ n^126 u^55
    have h2 : u ≤ n * C := by rw [huC]; exact Nat.mul_le_mul_right C hgn
    have h3 : u ^ 60 ≤ n ^ 126 * u ^ 55 := by
      calc u ^ 60 ≤ (n * C) ^ 60 := Nat.pow_le_pow_left h2 60
        _ = n ^ 60 * (C ^ 10) ^ 6 := by ring
        _ ≤ n ^ 60 * ((x * y * n) ^ 11) ^ 6 :=
            Nat.mul_le_mul_left _ (Nat.pow_le_pow_left h1 6)
        _ = n ^ 126 * ((x * y) ^ 6) ^ 11 := by ring
        _ ≤ n ^ 126 * (u ^ 5) ^ 11 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left h6 11)
        _ = n ^ 126 * u ^ 55 := by ring
    have h4 : u ^ 5 ≤ n ^ 126 := by
      have e : u ^ 60 = u ^ 5 * u ^ 55 := by ring
      rw [e] at h3
      exact Nat.le_of_mul_le_mul_right h3 (by positivity)
    have h5 : u ≤ u ^ 5 := Nat.le_self_pow (by norm_num) u
    have : 0 ≤ M * n + n ^ 2 := Nat.zero_le _
    omega

/-- Perfect powers as in `OMA.S_oeis_a076427`. -/
def IsPerfectPower (u : ℕ) : Prop :=
  ∃ c e : ℕ, 0 < c ∧ 1 < e ∧ u = c ^ e

/-- **A076427 from abc.** The conclusion is the statement of `OMA.S_oeis_a076427.main` verbatim. -/
theorem a076427_of_abc (habc : ABCStatement) : ∀ n : ℕ, 1 ≤ n →
    {uv : ℕ × ℕ | IsPerfectPower uv.1 ∧ IsPerfectPower uv.2 ∧ uv.1 = uv.2 + n}.Finite := by
  intro n hn
  obtain ⟨B, hB⟩ := bounded habc n hn
  apply Set.Finite.subset ((Set.finite_Iic B).prod (Set.finite_Iic B))
  rintro ⟨u, v⟩ ⟨⟨x, a, hx, ha, hu⟩, ⟨y, b, hy, hb, hv⟩, huv⟩
  simp only at hu hv huv
  have h := hB x y a b u hx hy ha hb hu (by rw [← hv]; exact huv)
  refine ⟨h, ?_⟩
  simp only [Set.mem_Iic]
  omega

/-- Solutions as in `OMA.S_oeis_a053289`. -/
def sol (k : ℕ) : Set (ℕ × ℕ × ℕ × ℕ) :=
  {v | 2 ≤ v.1 ∧ 2 ≤ v.2.1 ∧ 2 ≤ v.2.2.1 ∧ 2 ≤ v.2.2.2 ∧
    v.1 ^ v.2.2.1 - v.2.1 ^ v.2.2.2 = k}

/-- **A053289 from abc.** The conclusion is the statement of `OMA.S_oeis_a053289.main` verbatim. -/
theorem a053289_of_abc (habc : ABCStatement) : ∀ k : ℕ, 1 ≤ k → (sol k).Finite := by
  intro k hk
  obtain ⟨B, hB⟩ := bounded habc k hk
  apply Set.Finite.subset ((Set.finite_Iic B).prod ((Set.finite_Iic B).prod
    ((Set.finite_Iic B).prod (Set.finite_Iic B))))
  rintro ⟨x, y, p, q⟩ ⟨hx, hy, hp, hq, h⟩
  simp only at hx hy hp hq h
  have hu : x ^ p = y ^ q + k := by omega
  have hle := hB x y p q (x ^ p) (by omega) (by omega) (by omega) (by omega) rfl hu
  have hxp : x ≤ x ^ p := Nat.le_self_pow (by omega) x
  have hpx : p < x ^ p := (Nat.lt_pow_self (by omega : 1 < x))
  have hyq : y ≤ y ^ q := Nat.le_self_pow (by omega) y
  have hqy : q < y ^ q := (Nat.lt_pow_self (by omega : 1 < y))
  simp only [Set.mem_prod, Set.mem_Iic]
  refine ⟨?_, ?_, ?_, ?_⟩ <;> omega

end Conditional.Pillai


/-! ## The same theorems with the checkout's `ABC.abc` as hypothesis (verbatim, via `type_of%`) -/

theorem Conditional.Pillai.abcStatement_iff : Conditional.Pillai.ABCStatement ↔ type_of% @ABC.abc :=
  Iff.rfl

theorem Conditional.Pillai.a076427_of_ABC_abc (habc : type_of% @ABC.abc) : ∀ n : ℕ, 1 ≤ n →
    {uv : ℕ × ℕ | Conditional.Pillai.IsPerfectPower uv.1 ∧ Conditional.Pillai.IsPerfectPower uv.2
      ∧ uv.1 = uv.2 + n}.Finite :=
  Conditional.Pillai.a076427_of_abc habc

theorem Conditional.Pillai.a053289_of_ABC_abc (habc : type_of% @ABC.abc) :
    ∀ k : ℕ, 1 ≤ k → (Conditional.Pillai.sol k).Finite :=
  Conditional.Pillai.a053289_of_abc habc

#print axioms Conditional.Pillai.a076427_of_ABC_abc
#print axioms Conditional.Pillai.a053289_of_ABC_abc
