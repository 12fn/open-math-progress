import RamCost
import Pointwise
namespace A270706
open Finset
noncomputable section

def shiftedRow (n D X : ℕ) (A : ℤ) (q : ℕ) :=
  amp 1 D q * signedSegment n q X A

lemma shifted_block (n D X b q : ℕ) :
    shiftedRow n D X (b*X:ℕ) q = row n D X b q := by
  simp only [shiftedRow,row,signedSegment,segment,rwave,Nat.cast_add]

lemma shifted_error {q D : ℕ} (hq : 0 < q) (hd : q ≤ D) (n X : ℕ) (A : ℤ) :
    |shiftedRow n D X A q - (X:ℝ)*mainWeight 1 (D/q)*coeffMean n q| ≤
      2*ramCost n q := by
  have hq' : 0 < (q:ℝ) := by positivity
  obtain ⟨hl,hu⟩ := weight_interval (Nat.div_pos hd hq)
  have h1 : |mainWeight 1 (D/q)| ≤ 2 := by rwa [abs_of_nonneg (by linarith)]
  rw [shiftedRow,show (X:ℝ)*mainWeight 1 (D/q)*coeffMean n q =
    amp 1 D q*(X*primitiveAF n q) by unfold amp coeffMean; ring,←mul_sub,abs_mul,
    amp,abs_mul,abs_div,Nat.abs_cast]
  have h := mul_le_mul
    (mul_le_mul (div_le_div_of_nonneg_right (chi_abs q) hq'.le) h1
      (abs_nonneg _) (by positivity)) (signed_segment_bound n q X A) (abs_nonneg _)
      (by positivity)
  apply h.trans
  exact le_of_eq (by field_simp)

lemma completed_error {K D : ℕ} {v : Finset ℕ} (hk : K ≤ D) (hv : v ⊆ Icc 1 K)
    (n X : ℕ) (A : ℤ) :
    |(∑ q ∈ v, shiftedRow n D X A q) -
      X * ∑ q ∈ v, mainWeight 1 (D/q)*coeffMean n q| ≤
      2 * ∑ q ∈ v, ramCost n q := by
  rw [mul_sum,←sum_sub_distrib,mul_sum]
  apply (abs_sum_le_sum_abs ..).trans
  apply sum_le_sum
  intro q hq
  obtain ⟨h1,h2⟩ := mem_Icc.mp (hv hq)
  rw [←mul_assoc]
  exact shifted_error h1 (h2.trans hk) n X A

theorem uniform_completion {K D : ℕ} {v : Finset ℕ} (hk : 2 ≤ K)
    (hd : K ≤ D) (hv : v ⊆ Icc 1 K) (n X : ℕ) (A : ℤ) :
    |(∑ q ∈ v, shiftedRow n D X A q) -
      X * ∑ q ∈ v, mainWeight 1 (D/q)*coeffMean n q| ≤
      4*K*penalty K := by
  have h := sum_le_sum_of_subset_of_nonneg (f := ramCost n) hv
    (fun q _ _ => ramCost_pos n q)
  linarith [completed_error hd hv n X A,h.trans (ramCost_sum hk n)]

theorem replace_weight {K D : ℕ} {v : Finset ℕ} (hk : 2 ≤ K)
    (hd : K ≤ D) (hv : v ⊆ Icc 1 K) (n : ℕ) :
    |(∑ q ∈ v, mainWeight 1 (D/q)*coeffMean n q) -
      mainWeight 1 D * ∑ q ∈ v, coeffMean n q| ≤ 2*K/D * penalty K := by
  rw [mul_sum,←sum_sub_distrib]
  apply (abs_sum_le_sum_abs ..).trans
  have h := sum_le_sum_of_subset_of_nonneg (f := fun q => |coeffMean n q|) hv
    (fun q _ _ => abs_nonneg _)
  apply le_trans _ (mul_le_mul_of_nonneg_left (h.trans (coeff_l1 hk n)) (by positivity))
  rw [mul_sum]
  apply sum_le_sum
  intro q hq
  obtain ⟨h1,h2⟩ := mem_Icc.mp (hv hq)
  rw [←sub_mul,abs_mul]
  apply mul_le_mul_of_nonneg_right _ (abs_nonneg _)
  apply (weight_short h1 (h2.trans hd)).trans
  gcongr

theorem completed_main {K D X : ℕ} {v : Finset ℕ} (hk : 2 ≤ K)
    (hd : K ≤ D) (hx : X ≤ D) (hv : v ⊆ Icc 1 K) (n : ℕ) (A : ℤ) :
    |(∑ q ∈ v, shiftedRow n D X A q) -
      X * mainWeight 1 D * ∑ q ∈ v, coeffMean n q| ≤ 6*K*penalty K := by
  have h := mul_le_mul_of_nonneg_left (replace_weight hk hd hv n) (Nat.cast_nonneg X)
  rw [←Nat.abs_cast X,←abs_mul,Nat.abs_cast X,mul_sub,←mul_assoc _ (mainWeight 1 D)] at h
  have h1 : (X:ℝ)*(2*K/D * penalty K) ≤ 2*K*penalty K := by
    have hp := penalty_pos hk
    have hd0 : 0 < D := by omega
    field_simp
    have hx' : (X:ℝ) ≤ D := by exact_mod_cast hx
    nlinarith [mul_le_mul_of_nonneg_right hx' (show 0 ≤ (K:ℝ)*penalty K by positivity)]
  have he := abs_le.mp (h.trans h1)
  have hh := abs_le.mp (uniform_completion hk hd hv n X A)
  rw [abs_le]
  constructor <;> linarith

end
end A270706
