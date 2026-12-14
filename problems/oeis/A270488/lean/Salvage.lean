import Mathlib

namespace A270488

/-- The last conjunct in the question. -/
def PositiveX : Prop :=
  ∀ n : ℕ, 2 < n →
    ∃ x y z : ℕ, 0 < x ∧ x ^ 2 + y * (y + 1) + z * (z ^ 2 + 1) = n

theorem nonzero_cubic {x y z t : ℕ}
    (h : x ^ 2 + y * (y + 1) + z * (z ^ 2 + 1) = 9 * t + 5) : 0 < z := by
  by_contra! hz
  obtain rfl : z = 0 := by omega
  have ht : ∀ a b : Fin 9, (a.val ^ 2 + b.val * (b.val + 1)) % 9 ≠ 5 := by decide
  apply ht ⟨x % 9, Nat.mod_lt _ (by decide)⟩ ⟨y % 9, Nat.mod_lt _ (by decide)⟩
  have hm : x ^ 2 + y * (y + 1) ≡ 5 [MOD 9] := by
    simp only [zero_mul, add_zero] at h
    rw [h]
    exact Nat.ModEq.modulus_mul_add
  have hx := Nat.mod_modEq x 9
  have hy := Nat.mod_modEq y 9
  exact ((hx.pow 2).add (hy.mul (hy.add_right 1))).trans hm

theorem progression (h : PositiveX) (t : ℕ) :
    ∃ a b c d : ℕ, 0 < a ∧ 0 < b ∧ 0 < c ∧ 0 < d ∧
      a ^ 2 + b ^ 2 + c ^ 3 + d ^ 3 = 63011844 * t + 43498917 := by
  obtain ⟨x, y, z, hx, he⟩ := h (9 * t + 5) (by omega)
  have hz := nonzero_cubic he
  obtain ⟨u, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hz.ne'
  refine ⟨2646*x, 1323*(2*y+1), 63*u+252, 189*u+168, by positivity, by positivity,
    by positivity, by positivity, ?_⟩
  rw [Nat.succ_eq_add_one] at he
  linear_combination 7001316 * he

theorem idempotent_choice (v : ℕ) :
    ∃ s : ℕ, 0 < s ∧ s ≤ 42 ∧ s * s ≡ s [MOD 42] ∧
      (v % 42 + 42 - s).Coprime 42 := by
  have ht : ∀ a : Fin 42, ∃ b : Fin 42,
      (b.val + 1) * (b.val + 1) % 42 = (b.val + 1) % 42 ∧
      (a.val + 42 - (b.val + 1)).gcd 42 = 1 := by
    decide
  obtain ⟨b, hb, hc⟩ := ht ⟨v % 42, Nat.mod_lt _ (by decide)⟩
  exact ⟨b.val + 1, by omega, by omega, hb, hc⟩

theorem shift_to_unit {v j : ℕ} (hj : 0 < j) (hv : 42 ^ j ≤ v) :
    ∃ s : ℕ, 0 < s ∧ s ≤ 42 ∧ (v - s ^ j).Coprime 63011844 := by
  obtain ⟨s, hs, hs', he, hc⟩ := idempotent_choice v
  have hp : s ^ j ≡ s [MOD 42] := by
    clear hv
    induction j, hj using Nat.le_induction with
    | base => rw [pow_one]
    | succ i _ ih =>
      rw [pow_succ]
      exact (ih.mul_right s).trans he
  refine ⟨s, hs, hs', ?_⟩
  have hm : v ≡ v % 42 + 42 [MOD 42] := by
    show v % 42 = (v % 42 + 42) % 42
    omega
  have hu : (v - s ^ j).Coprime 42 := by
    have heq := Nat.ModEq.sub ((Nat.pow_le_pow_left hs' j).trans hv)
      (show s ≤ v % 42 + 42 by omega) hm hp
    exact heq.gcd_eq.trans hc
  exact (hu.pow_right 8).of_dvd_right (by decide)

theorem unit_order_coprime {k : ℕ} (hk : k.Coprime 42) :
    (Nat.card (ZMod 63011844)ˣ).Coprime k := by
  rw [Nat.card_eq_fintype_card, ZMod.card_units_eq_totient]
  apply Nat.Coprime.symm
  apply Nat.Coprime.of_dvd_right _ (hk.pow_right 8)
  rw [show 63011844 = 2 ^ 2 * 3 ^ 8 * 7 ^ 4 by decide,
    Nat.totient_mul (by decide), Nat.totient_mul (by decide),
    Nat.totient_prime_pow (by decide) (by decide),
    Nat.totient_prime_pow (by decide) (by decide),
    Nat.totient_prime_pow (by decide) (by decide)]
  decide

theorem bounded_root {v k : ℕ} (hk : k.Coprime 42) (hv : v.Coprime 63011844) :
    ∃ r : ℕ, 0 < r ∧ r ≤ 63011844 ∧ r ^ k ≡ v [MOD 63011844] := by
  let : Fact (1 < (63011844 : ℕ)) := ⟨by decide⟩
  obtain ⟨u, hu⟩ := (powCoprime (unit_order_coprime hk)).surjective
    (ZMod.unitOfCoprime v hv)
  rw [powCoprime_apply] at hu
  let a : ZMod 63011844 := u.val
  refine ⟨a.val, ?_, (ZMod.val_lt a).le, ?_⟩
  · apply Nat.pos_of_ne_zero
    intro he
    have h0 := ZMod.natCast_zmod_val a
    rw [he, Nat.cast_zero] at h0
    exact u.ne_zero h0.symm
  · apply (ZMod.natCast_eq_natCast_iff _ _ _).mp
    rw [Nat.cast_pow, ZMod.natCast_zmod_val]
    change (u : ZMod 63011844) ^ k = _
    rw [← Units.val_pow_eq_pow_val, hu, ZMod.coe_unitOfCoprime]

theorem residue_cover {N j k : ℕ} (hj : 0 < j) (hk : k.Coprime 42)
    (hN : 43498917 + 42 ^ j + 63011844 ^ k ≤ N) :
    ∃ s r t : ℕ, 0 < s ∧ s ≤ 42 ∧ 0 < r ∧ r ≤ 63011844 ∧
      63011844 * t + 43498917 + s ^ j + r ^ k = N := by
  have hnonneg := Nat.zero_le (63011844 ^ k)
  obtain ⟨s, hs, hs', hv⟩ := shift_to_unit (v := N - 43498917) hj (by omega)
  obtain ⟨r, hr, hr', hmod⟩ := bounded_root hk hv
  have hsj := Nat.pow_le_pow_left hs' j
  have hrk := Nat.pow_le_pow_left hr' k
  obtain ⟨t, ht⟩ := (Nat.modEq_iff_dvd' (by omega : r ^ k ≤ N - 43498917 - s ^ j)).mp hmod
  exact ⟨s, r, t, hs, hs', hr, hr', by omega⟩

/-- The exponents of the two additional powers are independent. -/
theorem mixed_waring (h : PositiveX) {j k : ℕ} (hj : 0 < j) (hk : k.Coprime 42)
    (N : ℕ) (hN : 43498917 + 42 ^ j + 63011844 ^ k ≤ N) :
    ∃ a b c d s r : ℕ, 0 < a ∧ 0 < b ∧ 0 < c ∧ 0 < d ∧ 0 < s ∧ 0 < r ∧
      s ≤ 42 ∧ r ≤ 63011844 ∧
      a ^ 2 + b ^ 2 + c ^ 3 + d ^ 3 + s ^ j + r ^ k = N := by
  obtain ⟨s, r, t, hs, hs', hr, hr', he⟩ := residue_cover hj hk hN
  obtain ⟨a, b, c, d, ha, hb, hc, hd, hp⟩ := progression h t
  exact ⟨a, b, c, d, s, r, ha, hb, hc, hd, hs, hr, hs', hr', by rw [hp, he]⟩

/-- The second representation in Wooley, J. London Math. Soc. 88 (2013),
Corollary 1.6, with 2k+1 = 11. -/
theorem waring_2233611
    (h : ∀ n : ℕ, 2 < n →
      ∃ x y z : ℕ, 0 < x ∧ x ^ 2 + y * (y + 1) + z * (z ^ 2 + 1) = n) :
    ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N →
      ∃ a b c d s r : ℕ, 0 < a ∧ 0 < b ∧ 0 < c ∧ 0 < d ∧ 0 < s ∧ 0 < r ∧
        a ^ 2 + b ^ 2 + c ^ 3 + d ^ 3 + s ^ 6 + r ^ 11 = N := by
  refine ⟨43498917 + 42 ^ 6 + 63011844 ^ 11, ?_⟩
  intro N hN
  obtain ⟨a,b,c,d,s,r,ha,hb,hc,hd,hs,hr,_,_,he⟩ :=
    mixed_waring h (j := 6) (k := 11) (by decide) (by decide) N hN
  exact ⟨a,b,c,d,s,r,ha,hb,hc,hd,hs,hr,he⟩

end A270488
