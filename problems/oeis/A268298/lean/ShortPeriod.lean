import ShortMod
open Finset OMA.S_oeis_a268298
namespace A268298

theorem short_period {p k r u L d w : ℕ} (hp : p.Prime) (hp3 : p ≠ 3) (ho : Odd p)
    (hd : 0 < d) (hd1 : 3 ∣ p^d-1) (hd2 : ∀ n : ℕ, 3 ∣ p^n-1 → d ∣ n)
    (he : u=d*3^w) (hL : 23 ≤ L) (hL' : L ≤ 68) (hu3 : 3 ≤ u) (hr : u*L ≤ r)
    (ht : 3*p^(u*L) ≤ 3^(k+1)) (hp5 : 5 ≤ p) (hl : 2*p^r < 3*3^(k+1))
    (h1 : ∀ i, u*(L+1) ≤ i → i ≤ r → 3^(k+1)*p^(r-i)+1 < p^i)
    (h2 : ∀ i, u*L < i → i ≤ r → p^i+1 < 3^(k+1)*p^(r-i) ∨ ¬3^(padicValNat 3 (p^d-1)+w) ∣ p^i+1) :
    a (3^k*p^r) ≠ 1 := by
  have hu : 0 < u := by rw [he];positivity
  have hp0 := hp.pos
  have hp' : 3 ≤ p := by have := hp.two_le;obtain ⟨a,ha⟩ := ho;omega
  have h3 : ¬3 ∣ p := fun h => hp3 ((hp.eq_one_or_self_of_dvd 3 h).resolve_left (by decide)).symm
  have h3' : ¬3 ∣ p^r := fun h => h3 (Nat.prime_three.dvd_of_dvd_pow h)
  let t := 3^(k+1)
  let D := (p:ℤ)^(u*harmonicBase)-1
  let Z : ℤ := shortMod L*t
  have hc : shortMod L ∣ 81 := Nat.gcd_dvd_left _ _
  have hcz : Z ∣ 81*↑(3^(k+1):ℕ) := mul_dvd_mul_right (by exact_mod_cast hc : (shortMod L:ℤ) ∣ 81) _
  let B := padicValNat 3 (p^d-1)+w
  have hd' : (3:ℤ)^(B+3) ∣ D := harmonic_factor hp hp3 hd hd1 hd2 he
  have hb : 0 < B := by
    have hh := one_lt_pow₀ hp.one_lt hd.ne'
    have := one_le_padicValNat_of_dvd (by omega : p^d-1 ≠ 0) hd1
    dsimp [B];omega
  have per (i : ℕ) (hi : 0 < i) : 3^B ∣ p^i-1 ↔ u ∣ i := by
    rw [he];exact three_period hp.one_lt h3 hd hd1 hd2 hi
  have hmain : D*(a (3^k*p^r)-1) ≡
      (-(t:ℤ)*p^r)*↑(∑ j ∈ range L, harmonicBase/(j+1) : ℕ) [ZMOD Z] := by
    rw [residual (by positivity) h3', Nat.sum_divisorsAntidiagonal (fun x y => G (3^(k+1)*y) x),
      Nat.sum_divisors_prime_pow hp,mul_sum]
    apply harmonic_sum hu hr
    · intro i hi hn
      rw [Nat.pow_div hi hp0]
      by_cases h0 : i=0
      · have h3t : 2 < 3^(k+1) := by rw [pow_succ'];have := pow_pos (by decide : 0 < 3) k;omega
        rw [h0,pow_zero,G_unit (h3t.trans_le (Nat.le_mul_of_pos_right _ (by positivity))),mul_zero]
      apply Int.ModEq.of_dvd hcz
      apply harmonic_other (one_lt_pow₀ hp.one_lt h0) (by positivity) hd'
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
          ((Nat.pow_le_pow_right hp0 hi').trans_lt (by have := pow_pos hp0 (u*L);omega))).trans_le (Nat.le_mul_of_pos_right _ (by positivity))
      exact h2 i hi' hi
    intro j hj
    have hi := Nat.mul_le_mul_left u (show j+1 ≤ L from hj)
    rw [Nat.pow_div (hi.trans hr) hp0]
    by_cases hj' : j+1=L
    · rw [hj']
      apply short_weight hc (Nat.gcd_dvd_right _ _) hp.one_lt ho hu
        ((dvd_pow_self 3 hb.ne').trans ((per u hu).mpr (dvd_refl _))) (by omega) hr _ ht
      exact Nat.mul_div_cancel' (harmonic_dvd (by omega) (by omega))
    apply Int.ModEq.of_dvd hcz
    apply harmonic_weight hp.one_lt ho hu ((dvd_pow_self 3 hb.ne').trans ((per u hu).mpr (dvd_refl _))) (by omega) (hi.trans hr)
    · exact Nat.mul_div_cancel' (harmonic_dvd (by omega) (by omega))
    have hgap := Nat.mul_le_mul_left u (show j+1+1 ≤ L by omega)
    rw [mul_add u (j+1),mul_one] at hgap
    exact short_bound hp5 hl (by omega)
  intro ha
  rw [ha,sub_self,mul_zero] at hmain
  have ht0 : (t:ℤ) ≠ 0 := by unfold t;positivity
  have hh := hmain.dvd
  dsimp only [Z] at hh
  rw [sub_zero,neg_mul,neg_mul,dvd_neg,mul_assoc,mul_comm (shortMod L:ℤ),mul_dvd_mul_iff_left ht0] at hh
  have hnat : shortMod L ∣ p^r*(∑ j ∈ range L, harmonicBase/(j+1) : ℕ) := by exact_mod_cast hh
  have hc' : Nat.Coprime 81 (p^r) := (Nat.prime_three.coprime_iff_not_dvd.mpr h3').pow_left 4
  exact short_test ⟨L,by omega⟩ hL ((hc'.of_dvd_left hc).dvd_of_dvd_mul_left hnat)
