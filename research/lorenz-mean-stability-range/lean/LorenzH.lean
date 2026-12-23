import LorenzR
set_option maxRecDepth 1000000
set_option maxHeartbeats 4000000
open Filter Topology MeasureTheory Set
namespace LorenzMean

/-- Existence of the certificate for `β ≥ 3/10`, `β + 1 < σ ≤ 2(β + 1)`, `1 < r ≤ r_H`. -/
lemma cert_hopf {s b q : ℝ} (hb : 3 / 10 ≤ b) (hn : b + 1 < s) (hnb : s ≤ 2 * (b + 1)) (hq : 0 < q)
    (hqH : q * (s - b - 1) ≤ (s + 1) * (s + b + 1)) :
    ∃ c : ℕ → ℝ, ∀ X D W : ℝ, LG s b q c X D W ≤ 1 - X ^ 2 * (1 - W) := by
  have hb0 : 0 < b := by linarith
  have hs0 : 0 < s := by linarith
  have hn0 : 0 < s - b - 1 := by linarith
  have hd : 0 < 2 * s - b := by linarith
  have hpos : 0 < (s + 1) * (s + b + 1) := by positivity
  obtain ⟨k, hk⟩ : ∃ k, k = 2 * s * (q * (s - b - 1) / ((s + 1) * (s + b + 1)) - 1) := ⟨_, rfl⟩
  obtain ⟨mu, hmu⟩ : ∃ mu, mu = s * b * (s + 1) * (3 - q * (s - b - 1) / ((s + 1) * (s + b + 1))) / (s - b - 1) := ⟨_, rfl⟩
  obtain ⟨H, P, Th, h1, h3, hT, hH, hHP, hLa, hsl⟩ := params (b := b) (n := s - b - 1)
    (x := q * (s - b - 1) / ((s + 1) * (s + b + 1))) (s := s) (q := q) hb hn0 (by linarith) (by positivity)
    (by rw [div_le_one hpos]; exact hqH) (by ring)
    (by
      have e1 : b + (s - b - 1) + 2 = s + 1 := by ring
      have e2 : 2 * b + (s - b - 1) + 2 = s + b + 1 := by ring
      rw [e1, e2]; field_simp) hk hmu
  obtain ⟨c0, hc0⟩ := link hs0 hb0 hq hd rfl hn0
  obtain ⟨g, hg⟩ := quartic hs0 hb0 hq h1 h3 hT
  have hTh : 0 < Th := by
    have h := hLa.trans_le hsl
    exact pos_of_mul_pos_right (a := 2 * s * b * (s + 1) / (s - b - 1)) h (by positivity)
  obtain ⟨c1, hc1⟩ : ∃ c1, c1 = b * (s - b - 1) / (2 * s * (s + 1) * (2 * s - b) ^ 2) := ⟨_, rfl⟩
  have hc1p : 0 < c1 := by rw [hc1]; positivity
  refine ⟨fun i => c0 i + c1 / Th * g i, fun X D W => ?_⟩
  rw [LG_lin, hc0 X D W, ← hc1]
  have e := hg X D W
  set om := 2 * s * b * (s + 1) / (s - b - 1)
  set F := -2 * s * ((2 * s - b) * X * D - b * (X ^ 2 - 1 + W)) - k * (2 * s * (X ^ 2 - 1 + W)) + mu * (X ^ 2 - 1 + 2 * s / b * W)
  set f := X ^ 2 - 1 + 2 * s / b * W
  set f1 := 2 * s * (X ^ 2 - 1 + W)
  set M := LG s b q g X D W
  have hSS : 0 ≤ F ^ 2 + 2 * (2 * s - b) * b * F * (P * W ^ 2)
        + H * (2 * s - b) ^ 2 * (q * W ^ 2 + b * D ^ 2) * (q * W ^ 2 + D ^ 2) := by
    have : F ^ 2 + 2 * (2 * s - b) * b * F * (P * W ^ 2)
        + H * (2 * s - b) ^ 2 * (q * W ^ 2 + b * D ^ 2) * (q * W ^ 2 + D ^ 2) =
        (F + (2 * s - b) * b * P * W ^ 2) ^ 2 + (2 * s - b) ^ 2 * ((H * q ^ 2 - b ^ 2 * P ^ 2) * W ^ 4
          + (b + 1) * q * H * (W ^ 2 * D ^ 2) + b * H * D ^ 4) := by ring
    rw [this]
    have : 0 ≤ H * q ^ 2 - b ^ 2 * P ^ 2 := by linarith
    positivity
  rw [← e] at hSS
  have hf : 0 ≤ (om * Th - (H*b^2*q^2 + 2*P*b^2*mu + mu^2)) * f ^ 2 := mul_nonneg (by linarith) (sq_nonneg _)
  have hM : M ≤ Th * (om * f ^ 2 - f1 ^ 2) := by linarith
  have h5 : c1 / Th * M ≤ c1 * (om * f ^ 2 - f1 ^ 2) := by
    calc c1 / Th * M ≤ c1 / Th * (Th * (om * f ^ 2 - f1 ^ 2)) := by gcongr
      _ = _ := by field_simp
  linarith

/-- **Upper bound up to the Hopf value.** `β ≥ 3/10`, `β + 1 < σ ≤ 2(β + 1)`, `1 < r ≤ r_H`. -/
theorem mean_x2z_le_hopf {sg bt r : ℝ} (hb : 3 / 10 ≤ bt) (h1 : bt + 1 < sg) (h2 : sg ≤ 2 * (bt + 1)) (hr : 1 < r)
    (hrH : r ≤ sg * (sg + bt + 3) / (sg - bt - 1)) {x y z : ℝ → ℝ} (h : IsLorenzSolution sg bt r x y z) :
    meanX2Z x z ≤ ((bt * (r - 1) ^ 2 : ℝ) : EReal) := by
  have hq : 0 < r - 1 := by linarith
  have hn : 0 < sg - bt - 1 := by linarith
  rw [le_div_iff₀ hn] at hrH
  obtain ⟨c, hc⟩ := cert_hopf hb h1 h2 hq (by nlinarith)
  refine h.mean_le_of_certificate (by linarith) (by linarith) hr
    (fun X Y Z => G4 c X (Y - X) (1 - Z)) (fun X Y Z => G4X c X (Y - X) (1 - Z) - G4D c X (Y - X) (1 - Z))
    (fun X Y Z => G4D c X (Y - X) (1 - Z)) (fun X Y Z => - G4W c X (Y - X) (1 - Z)) 1 one_pos ?_ ?_ ?_
  · unfold G4; fun_prop
  · intro X Y Z X' Y' Z' t hX hY hZ
    have hD := hY.sub hX
    have hW := hZ.const_sub 1
    have d := (((((((((((((((((((hW.pow 1).const_mul (c 0)).add ((hW.pow 2).const_mul (c 1))).add ((hW.pow 3).const_mul (c 2))).add ((hW.pow 4).const_mul (c 3))).add ((hD.pow 2).const_mul (c 4))).add (((hD.pow 2).mul (hW.pow 1)).const_mul (c 5))).add (((hD.pow 2).mul (hW.pow 2)).const_mul (c 6))).add ((hD.pow 4).const_mul (c 7))).add (((hX.pow 1).mul (hD.pow 1)).const_mul (c 8))).add ((((hX.pow 1).mul (hD.pow 1)).mul (hW.pow 1)).const_mul (c 9))).add ((((hX.pow 1).mul (hD.pow 1)).mul (hW.pow 2)).const_mul (c 10))).add (((hX.pow 1).mul (hD.pow 3)).const_mul (c 11))).add ((hX.pow 2).const_mul (c 12))).add (((hX.pow 2).mul (hW.pow 1)).const_mul (c 13))).add (((hX.pow 2).mul (hW.pow 2)).const_mul (c 14))).add (((hX.pow 2).mul (hD.pow 2)).const_mul (c 15))).add (((hX.pow 3).mul (hD.pow 1)).const_mul (c 16))).add ((hX.pow 4).const_mul (c 17)))
    refine (d.congr_of_eventuallyEq (Eventually.of_forall fun u => ?_)).congr_deriv ?_
    · simp only [G4, Pi.add_apply, Pi.mul_apply, Pi.pow_apply, Pi.sub_apply]; ring
    · simp only [G4X, G4D, G4W, Pi.add_apply, Pi.mul_apply, Pi.pow_apply, Pi.sub_apply]; push_cast; ring
  · intro X Y Z
    have := hc X (Y - X) (1 - Z)
    simp only [LG] at this
    refine le_trans (le_of_eq ?_) (this.trans (le_of_eq ?_)) <;> ring

/-- **Theorem B, formalised part.** For `β ≥ 3/10` and `β + 1 < σ ≤ 2(β + 1)` the greatest long-time mean of `x² z`
is `β (r-1)²` for every `1 < r ≤ r_H = σ(σ+β+3)/(σ-β-1)`. -/
theorem isGreatest_mean_x2z_hopf {sg bt r : ℝ} (hb : 3 / 10 ≤ bt) (h1 : bt + 1 < sg) (h2 : sg ≤ 2 * (bt + 1))
    (hr : 1 < r) (hrH : r ≤ sg * (sg + bt + 3) / (sg - bt - 1)) :
    IsGreatest {m : EReal | ∃ x y z : ℝ → ℝ, IsLorenzSolution sg bt r x y z ∧ m = meanX2Z x z}
      ((bt * (r - 1) ^ 2 : ℝ) : EReal) := by
  have hb0 : 0 < bt := by linarith
  refine ⟨⟨_, _, _, equilibrium_isSolution hb0 hr, (equilibrium_mean hb0 hr).symm⟩, ?_⟩
  rintro m ⟨x, y, z, h, rfl⟩
  exact mean_x2z_le_hopf hb h1 h2 hr hrH h

end LorenzMean

#print axioms LorenzMean.isGreatest_mean_x2z_hopf
