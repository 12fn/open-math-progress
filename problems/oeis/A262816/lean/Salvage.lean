import Mathlib

namespace OMA.S_oeis_a262816

/-- A262816: the number of representations of n described in the OEIS name. -/
noncomputable def a (n : ℕ) : ℕ :=
  Set.ncard {x : ℕ × ℕ × ℤ | x.2.2 ≠ 0 ∧
    (x.1 : ℤ) ^ 3 + (x.2.1 : ℤ) ^ 2 + x.2.2 * (3 * x.2.2 - 1) / 2 = (n : ℤ)}

lemma pentagonal_exact (z : ℤ) :
    2 * (z * (3*z - 1) / 2) = z * (3*z - 1) := by
  apply Int.mul_ediv_cancel'
  rcases Int.even_or_odd z with ⟨k, hk⟩ | ⟨k, hk⟩
  · exact ⟨k * (3*z - 1), by rw [hk]; ring⟩
  · exact ⟨z * (3*k+1), by rw [hk]; ring⟩

lemma norm_of_positive {n : ℕ} (h : 0 < a n) :
    ∃ x y : ℕ, ∃ u : ℤ, u ≠ 0 ∧
      24 * (n : ℤ) + 1 = 24 * (x : ℤ)^3 + 24 * (y : ℤ)^2 + u^2 := by
  unfold a at h
  obtain ⟨⟨x, y, z⟩, _, he⟩ := Set.nonempty_of_ncard_ne_zero (ne_of_gt h)
  change (x : ℤ)^3 + (y : ℤ)^2 + z * (3*z-1) / 2 = (n : ℤ) at he
  refine ⟨x, y, 6*z - 1, by omega, ?_⟩
  linear_combination -24 * he + 12 * pentagonal_exact z

lemma norm_not_seventeen (u y : ℤ) :
    (u^2 + 24*y^2) % 289 ≠ 17 := by
  intro h
  obtain ⟨k, hk⟩ : ∃ k : ℤ, u^2 + 24*y^2 = 17 + 289*k := by
    exact ⟨(u^2 + 24*y^2) / 289, by omega⟩
  have hz : (u : ZMod 17)^2 + 24*(y : ZMod 17)^2 = 0 := by
    have hm := congrArg (fun t : ℤ => (t : ZMod 17)) hk
    push_cast at hm
    rw [hm]
    have h₁ : (17 : ZMod 17) = 0 := by decide
    have h₂ : (289 : ZMod 17) = 0 := by decide
    rw [h₁, h₂, zero_mul, zero_add]
  have hn : ∀ a b : ZMod 17, a^2 + 24*b^2 = 0 → a = 0 ∧ b = 0 := by decide
  obtain ⟨hu, hy⟩ := hn _ _ hz
  obtain ⟨v, hv⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd u 17).mp hu
  obtain ⟨w, hw⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd y 17).mp hy
  have : u^2 + 24*y^2 = 289 * (v^2 + 24*w^2) := by
    rw [hv, hw]
    norm_num
    ring
  omega

lemma bounded_norm {n : ℕ} {r : ℤ} (hr : 0 < r) (h : 0 < a n)
    (h17 : (24*(n : ℤ)+1) % 289 = 17)
    (hb : 576*r^6 * (24*(n : ℤ)+1) < 60000*(r^6)^3) :
    ∃ x y u : ℤ, 0 < x ∧ u ≠ 0 ∧
      0 < 64*r^6+6*y ∧ 0 < 64*r^6-6*y ∧
      0 < 96*r^6+u ∧ 0 < 96*r^6-u ∧
      24*(n : ℤ)+1 = 24*x^3 + 24*y^2 + u^2 := by
  obtain ⟨x,y,u,hu,he⟩ := norm_of_positive h
  have hx : x ≠ 0 := by
    intro hx
    rw [he, hx] at h17
    simp only [Nat.cast_zero, zero_pow, ne_eq, OfNat.ofNat_ne_zero,
      not_false_eq_true, mul_zero, zero_add] at h17
    apply norm_not_seventeen u y
    rw [add_comm]
    exact h17
  have hR : 0 < r^6 := by positivity
  have hsmall : 24*(n : ℤ)+1 < 105*(r^6)^2 := by
    apply lt_of_mul_lt_mul_left _ (show 0 ≤ 576*r^6 by positivity)
    exact hb.trans (by nlinarith only [show 0 < (r^6)^3 by positivity])
  have hx3 : 0 ≤ (x : ℤ)^3 := by positivity
  have hy : (6*(y : ℤ))^2 < (64*r^6)^2 := by
    nlinarith only [he, hsmall, hx3, sq_nonneg u, sq_nonneg (r^6)]
  have hu' : u^2 < (96*r^6)^2 := by
    nlinarith only [he, hsmall, hx3, sq_nonneg (y : ℤ), sq_nonneg (r^6)]
  have hya := (abs_lt_of_sq_lt_sq' hy (by positivity))
  have hua := (abs_lt_of_sq_lt_sq' hu' (by positivity))
  exact ⟨x,y,u, by omega, hu, by omega, by omega, by omega, by omega, he⟩

theorem two_decompositions {n : ℕ} {r c : ℤ} (hr : 0 < r) (hc : 0 < c)
    (h : 0 < a n) (h17 : (24*(n : ℤ)+1) % 289 = 17)
    (hb : 576*r^6 * (24*(n : ℤ)+1) < 60000*(r^6)^3) :
    ∃ b d e f g j : ℤ, 0 < c ∧ 0 < b ∧ 0 < d ∧ 0 < e ∧ 0 < f ∧ 0 < g ∧ 0 < j ∧
      c^3 + 2*64^3*(r^6)^3 + 576*r^6*(24*(n : ℤ)+1) =
        c^3 + b^3 + d^3 + e^3 + f^2 ∧
      c^3 + 2*(64^3+96^3)*(r^6)^3 + 576*r^6*(24*(n : ℤ)+1) =
        c^3 + b^3 + d^3 + e^3 + g^3 + j^3 := by
  obtain ⟨x,y,u,hx,hu,hd,he,hg,hj,hn⟩ := bounded_norm hr h h17 hb
  refine ⟨24*r^2*x, 64*r^6+6*y, 64*r^6-6*y, |24*r^3*u|, 96*r^6+u, 96*r^6-u,
    hc, by positivity, hd, he, abs_pos.mpr (by positivity), hg, hj, ?_, ?_⟩
  · rw [hn, sq_abs]
    ring
  · rw [hn]
    ring

end OMA.S_oeis_a262816
