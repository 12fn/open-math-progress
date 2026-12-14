import LocalReduce
open Finset OMA.S_oeis_a268298
namespace A268298

lemma local_weight {R d b A : ℝ} (hA : 0<A) (hd : A<d)
    (hb : A*d^2 < b^2) (hb' : b^2 ≤ R^48) :
    ∃ D, A ≤ D ∧ D ≤ R^16 ∧ d*D^2 ≤ R^48 ∧ (d ≤ D ∨ b^2 ≤ D*d^2) := by
  have hd0 := hA.trans hd
  let D := min d (b^2/d^2)
  have h1 : A ≤ D := le_min hd.le ((le_div_iff₀ (by positivity)).mpr hb.le)
  have h2 : D ≤ d := min_le_left _ _
  have h3 : D*d^2 ≤ b^2 := (le_div_iff₀ (by positivity : 0<d^2)).mp (min_le_right _ _)
  have hD := hA.trans_le h1
  have hh : d*D^2 ≤ R^48 := by
    apply le_trans _ (h3.trans hb')
    nlinarith [mul_le_mul_of_nonneg_left h2 (mul_pos hd0 hD).le]
  refine ⟨D,h1,?_,hh,?_⟩
  · apply (pow_le_pow_iff_left₀ hD.le (by positivity : 0 ≤ R^16) (by decide : 3≠0)).mp
    rw [← pow_mul]
    exact le_trans (by nlinarith [mul_le_mul_of_nonneg_right h2 (sq_nonneg D)] : D^3 ≤ d*D^2) hh
  unfold D
  rcases le_total d (b^2/d^2) with h|h
  · exact .inl (by rw [min_eq_left h])
  right
  rw [min_eq_right h,div_mul_cancel₀ _ (by positivity)]

lemma local_spread_radius {R d D L : ℝ} (hR : 0<R) (hl : 1 ≤ L) (hd0 : 0<d)
    (hd : d ≤ R^24) (hD : 0<D) (hh : d*D^2 ≤ R^48) :
    d ≤ 7*L*R^36/D ∧ R^24*(49*d*L) ≤ (7*L*R^36/D)^2 := by
  have hL : 0 < L := by linarith
  constructor
  · rw [le_div_iff₀ hD]
    apply le_trans _ (le_mul_of_one_le_left (by positivity : 0 ≤ R^36) (by linarith : 1 ≤ 7*L))
    apply (sq_le_sq₀ (by positivity) (by positivity)).mp
    calc
      _ = d*(d*D^2) := by ring
      _ ≤ R^24*R^48 := by gcongr
      _ = _ := by ring
  rw [div_pow,le_div_iff₀ (by positivity)]
  calc
    _ = 49*L*R^24*(d*D^2) := by ring
    _ ≤ 49*L^2*R^24*R^48 := by gcongr;nlinarith
    _ = _ := by ring
