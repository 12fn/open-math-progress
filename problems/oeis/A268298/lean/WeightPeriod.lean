import WeightSum
open Finset OMA.S_oeis_a268298
namespace A268298

theorem weight_period {p k r u L d w : ℕ} (hp : p.Prime) (hp3 : p ≠ 3) (ho : Odd p)
    (hd : 0 < d) (hd1 : 3 ∣ p^d-1) (hd2 : ∀ n : ℕ, 3 ∣ p^n-1 → d ∣ n)
    (he : u=d*3^w) (hL : L=6 ∨ L=8) (hr : u*L ≤ r)
    (ht : p^(u*L) < 3^(k+1)) (hz : p^(u*L) ≤ 3^k ∨ 2*3^k+1 < p^(u*L))
    (h1 : ∀ i, u*(L+1) ≤ i → i ≤ r → 3^(k+1)*p^(r-i)+1 < p^i)
    (h2 : ∀ i, u*L < i → i ≤ r → p^i+1 < 3^(k+1)*p^(r-i) ∨ ¬3 ∣ p^i+1) :
    a (3^k*p^r) ≠ 1 := by
  have hu : 0 < u := by rw [he];positivity
  have hp0 := hp.pos
  have hp' : 3 ≤ p := by have := hp.two_le;obtain ⟨a,ha⟩ := ho;omega
  have h3 : ¬3 ∣ p := fun h => hp3 ((hp.eq_one_or_self_of_dvd 3 h).resolve_left (by decide)).symm
  have h3' : ¬3 ∣ p^r := fun h => h3 (Nat.prime_three.dvd_of_dvd_pow h)
  let t := 3^(k+1)
  let D := (p:ℤ)^(u*840)-1
  let Z : ℤ := 9*t
  let B := padicValNat 3 (p^d-1)+w
  have hd' : (3:ℤ)^(B+1) ∣ D := factor_weight hp hp3 hd hd1 hd2 he
  have hb : 0 < B := by
    have hh := one_lt_pow₀ hp.one_lt hd.ne'
    have := one_le_padicValNat_of_dvd (by omega : p^d-1 ≠ 0) hd1
    dsimp [B];omega
  have per (i : ℕ) (hi : 0 < i) : 3^B ∣ p^i-1 ↔ u ∣ i := by
    rw [he];exact three_period hp.one_lt h3 hd hd1 hd2 hi
  have hmain : D*(a (3^k*p^r)-1) ≡
      (-(t:ℤ)*p^r)*↑(∑ j ∈ range L, 840/(j+1) : ℕ) [ZMOD Z] := by
    rw [residual (by positivity) h3', Nat.sum_divisorsAntidiagonal (fun x y => G (3^(k+1)*y) x),
      Nat.sum_divisors_prime_pow hp,mul_sum]
    apply sum_at_multiples hu hr
    · intro i hi hn
      rw [Nat.pow_div hi hp0]
      by_cases h0 : i=0
      · have h3t : 2 < 3^(k+1) := by rw [pow_succ'];have := pow_pos (by decide : 0 < 3) k;omega
        rw [h0,pow_zero,G_unit (h3t.trans_le (Nat.le_mul_of_pos_right _ (by positivity))),mul_zero]
      apply scaled_other_three (one_lt_pow₀ hp.one_lt h0) (by positivity) hd'
      · by_cases h : u ∣ i
        · obtain ⟨v,rfl⟩ := h
          have hv : L+1 ≤ v := by
            by_contra! hh
            have hv0 : 0 < v := Nat.pos_of_mul_pos_left (Nat.pos_of_ne_zero h0)
            exact hn (v-1) (by omega) (by rw [Nat.sub_add_cancel hv0])
          exact .inl (h1 _ (Nat.mul_le_mul_left u hv) hi)
        exact .inr (mt (per i (by omega)).mp h)
      rcases le_or_gt i (u*L) with hi'|hi'
      · left
        exact (odd_step ho.pow ((by decide : Odd 3).pow)
          ((Nat.pow_le_pow_right hp0 hi').trans_lt ht)).trans_le (Nat.le_mul_of_pos_right _ (by positivity))
      exact (h2 i hi' hi).imp_right (fun hh h => hh ((dvd_pow_self 3 hb.ne').trans h))
    intro j hj
    have hi := Nat.mul_le_mul_left u (show j+1 ≤ L from hj)
    rw [Nat.pow_div (hi.trans hr) hp0]
    apply period_weight hp.one_lt ho hu ((dvd_pow_self 3 hb.ne').trans ((per u hu).mpr (dvd_refl _))) (by omega) (hi.trans hr) _
      ((Nat.pow_le_pow_right hp0 hi).trans_lt ht)
    · rcases hi.eq_or_lt with hh|hh
      · rwa [hh]
      left
      have h := Nat.pow_le_pow_right hp0 (by omega : u*(j+1)+1 ≤ u*L)
      rw [pow_succ] at h
      rw [pow_succ] at ht
      have := Nat.mul_le_mul_left (p^(u*(j+1))) hp'
      omega
    have hh : j < 8 := by omega
    interval_cases j <;> decide
  intro ha
  rw [ha,sub_self,mul_zero] at hmain
  have ht0 : (t:ℤ) ≠ 0 := by unfold t;positivity
  have hh := hmain.dvd
  dsimp only [Z] at hh
  rw [sub_zero,neg_mul,neg_mul,dvd_neg,mul_assoc,mul_comm 9,mul_dvd_mul_iff_left ht0] at hh
  have hnat : 9 ∣ p^r*(∑ j ∈ range L, 840/(j+1) : ℕ) := by exact_mod_cast hh
  exact sum_weights hL (((Nat.prime_three.coprime_iff_not_dvd.mpr h3').pow_left 2).dvd_of_dvd_mul_left hnat)
