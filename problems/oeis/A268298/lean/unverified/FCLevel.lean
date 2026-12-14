import FCLarge
open Finset OMA.S_oeis_a268298
namespace A268298

theorem large_prime_level {C : ℕ} (hC : 0<C) :
    ∃ A : ℝ, 0 < A ∧ ∀ (T : ℕ), 0<T → ∀ S : Finset ℕ,
      (∀ n ∈ S, 0<n ∧ a n=1 ∧ 3*C*n ≤ T^2 ∧
        ∃ p : ℕ, p.Prime ∧ p≠3 ∧ p ∣ n ∧ 3*n ≤ C*p^2) →
      (S.card:ℝ) ≤ A*T*(1+Real.log T)^2 := by
  obtain ⟨R,hR⟩ := fixed_scale_exists C
  have hh : 0 < fcCost R := by linarith [fc_cost_base hR.1]
  refine ⟨3*(18*(C:ℝ))^2*(4*(150*fcCost R+2)),by positivity,?_⟩
  intro T ht S hs
  apply fc_large_count hR ht
  intro n hn
  obtain ⟨hn0,he,hb,p,hp,h3,hd,hg⟩ := hs n hn
  obtain ⟨U,hU⟩ := (dvd_mul_of_dvd_right hd 3 : p ∣ 3*n)
  rw [mul_comm p] at hU
  have h0 : 0<U := Nat.pos_of_mul_pos_right (hU ▸ (by positivity : 0<3*n) : 0<U*p)
  have hl : U ≤ C*p := by
    apply (Nat.mul_le_mul_right_iff hp.pos).mp
    rw [← hU,mul_assoc,← sq];exact hg
  have hu : U ≤ T := by
    apply (Nat.pow_le_pow_iff_left (by decide : 2≠0)).mp
    rw [sq]
    apply (Nat.mul_le_mul_left U hl).trans
    rwa [mul_left_comm,← hU,← mul_assoc,mul_comm C]
  exact ⟨U,mem_Icc.mpr ⟨h0,hu⟩,p,hp,h3,hU,hl,he⟩
