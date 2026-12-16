import TvCubic
open Finset OMA.S_oeis_a268298
namespace A268298

open Filter MeasureTheory Topology Set ArithmeticFunction

lemma tv_size {z t H R : ℤ} (hr : 8≤R) (ht : 9≤t) (ht' : t≤R)
    (hz : |z|≤R^3) (hh : 0<H) (hh' : H≤R) :
    |tvF t z H| ≤ R^16 := by
  have h0 : 0<R := by omega
  have h1 : R≤R^3 := by nlinarith [mul_le_mul_of_nonneg_left (show 1≤R^2 by nlinarith) h0.le]
  have h2 : t*H≤R^3 := calc
    _ ≤ R*R := by gcongr
    _ ≤ R^3 := by nlinarith [mul_le_mul_of_nonneg_left (show 1≤R by omega) (sq_nonneg R)]
  have h3 := abs_le.mp hz
  have h4 : 3*R^3≤R^4 := by nlinarith [mul_le_mul_of_nonneg_left hr (show 0≤R^3 by positivity)]
  have h5 : R^4+R^4≤R^5 := by nlinarith [mul_le_mul_of_nonneg_left hr (sq_nonneg (R^2))]
  have h6 : |t*z|≤R^4 := by rw [abs_mul,abs_of_pos (by omega : 0<t),show R^4=R*R^3 by ring];gcongr
  have h7 := abs_le.mp h6
  unfold tvF
  apply le_trans (abs_add_le _ _)
  simp only [abs_mul,abs_pow,abs_of_pos hh]
  have h8 : |z-t*H|≤R^4 := abs_le.mpr (by have := mul_pos (by omega : 0<t) hh;omega)
  have h9 : |z+t*H-H|≤R^4 := abs_le.mpr (by have := mul_pos (by omega : 0<t) hh;omega)
  have ha : |t*z-H|≤R^5 := abs_le.mpr (by omega)
  have hb : |z-H|≤R^4 := abs_le.mpr (by omega)
  have hc : |t-1|≤R := abs_le.mpr (by omega)
  calc
    _ ≤ R^4*R^4*R^5+R^4*R*R^2 := by gcongr
    _ = R^13+R^7 := by ring
    _ ≤ R^13+R^13 := by gcongr;omega
    _ ≤ R^16 := by nlinarith [mul_le_mul_of_nonneg_left (show 2≤R^3 by omega) (show 0≤R^13 by positivity)]

lemma tv_card {R : ℕ} (hr : 1<R) {v : ℤ} (hv : v≠0) (hb : |v|≤(R:ℤ)^16)
    {S : Finset ℕ} (hs : ∀ q ∈ S, q.Prime ∧ R<q ∧ (q:ℤ)∣v) : S.card≤16 := by
  have hh : S⊆v.natAbs.primeFactors := by
    intro q hq
    obtain ⟨h1,_,h2⟩ := hs q hq
    exact Nat.mem_primeFactors.mpr ⟨h1,Int.natCast_dvd_natCast.mp (by rw [Int.natCast_natAbs,dvd_abs];exact h2),
      Int.natAbs_ne_zero.mpr hv⟩
  have h1 := (Finset.prod_dvd_prod_of_subset _ _ (fun q => q) hh).trans (Nat.prod_primeFactors_dvd _)
  apply (Nat.pow_le_pow_iff_right hr).mp
  calc
    R^S.card = ∏ _ ∈ S, R := by simp
    _ ≤ ∏ q ∈ S, q := Finset.prod_le_prod' (fun q hq => (hs q hq).2.1.le)
    _ ≤ v.natAbs := Nat.le_of_dvd (Int.natAbs_pos.mpr hv) h1
    _ ≤ R^16 := by zify;exact hb
