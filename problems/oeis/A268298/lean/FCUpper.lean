import FCExtract
open Finset OMA.S_oeis_a268298
namespace A268298

lemma fc_upper {p U i j : ℕ} (hp : p.Prime) (hm : magClose (U*p) i j) :
    p ≤ 18*U := by
  obtain ⟨hi,hij,_,⟨v,hv⟩,hlo,hhi,_⟩ := hm
  have hj := hi.trans hij
  rw [hv,Nat.mul_div_cancel_left _ hj] at hlo
  rw [hv] at hhi
  have hv' : v < 18*j := (Nat.mul_lt_mul_left hj).mp (by nlinarith)
  have hd : p ∣ j*v := hv ▸ dvd_mul_left _ _
  apply (Nat.mul_le_mul_right_iff hp.pos).mp
  rw [mul_assoc,hv]
  rcases hp.dvd_mul.mp hd with h|h
  · have := Nat.le_of_dvd hj h
    nlinarith
  have hh := Nat.le_of_dvd (hj.trans hlo) h
  exact (Nat.mul_le_mul (hh.trans hv'.le) hh).trans (by rw [mul_assoc])

noncomputable def fcLog (U : ℕ) := 1+4*Real.log (36*(U:ℝ)^2)

lemma fc_log_pos {U : ℕ} (hu : 0<U) : 1 ≤ fcLog U := by
  have hU : (1:ℝ) ≤ U := by exact_mod_cast hu
  have h := Real.log_nonneg (by nlinarith : (1:ℝ) ≤ 36*(U:ℝ)^2)
  unfold fcLog;linarith

lemma fc_of_close {p U i j C : ℕ} (hp : p.Prime) (hu : 0<U) (hc : U ≤ C*p)
    (hm : magClose (U*p) i j) :
    ∃ z ∈ U.divisors ×ˢ U.divisors ×ˢ U.divisors, fcKey U C (18*U^2) (fcLog U) z p := by
  have hp0 := hp.pos
  have h := fc_upper hp hm
  have hh : U*p ≤ 18*U^2 := by nlinarith
  have hL : 4*Real.log (2*↑(U*p):ℝ) ≤ fcLog U := by
    have h1 : (2:ℝ)*↑(U*p) ≤ 36*U^2 := by exact_mod_cast (by omega : 2*(U*p) ≤ 36*U^2)
    have h2 := Real.log_le_log (by positivity) h1
    unfold fcLog;linarith
  obtain ⟨g,k,x,y,he,e⟩ := ent_from_close (by positivity) hh hL hm
  exact fc_extract hu hp hc he e
