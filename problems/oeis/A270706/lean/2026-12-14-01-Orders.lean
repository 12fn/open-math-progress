import Regular
namespace A270706.Level
open Finset Real Filter Moment
set_option exponentiation.threshold 5000
noncomputable section
open scoped Classical

open Grid
def ord (H j : ℕ) := 2*(240000*H/(j+1))
def width (H j : ℕ) := max (400000*H+1) ((j+1)*ord H j)

lemma ord_props {H j : ℕ} (hH : 10000000 ≤ H) (hj : j ∈ Ico H (100000*H+2)) :
    Even (ord H j) ∧ 400000*H+1 ≤ width H j ∧ (j+1)*ord H j ≤ width H j ∧
      25*(width H j - 249800*H) ≤ 12*(j*ord H j) := by
  obtain ⟨h1,h2⟩ := mem_Ico.mp hj
  have h0 : 0 < j+1 := by omega
  have hs : 4 ≤ ord H j := by
    have h : 2 ≤ 240000*H/(j+1) := (Nat.le_div_iff_mul_le h0).mpr (by omega)
    unfold ord;omega
  have ha : (j+1)*ord H j ≤ 480000*H := by
    rw [ord,mul_left_comm]
    have := Nat.mul_div_le (240000*H) (j+1)
    omega
  have hb : 480000*H < (j+1)*(ord H j + 2) := by
    rw [ord]
    have h := Nat.lt_mul_div_succ (240000*H) h0
    nlinarith
  have h3 : ord H j ≤ 480000 := by
    apply le_of_mul_le_mul_left _ (by omega : 0 < j+1)
    omega
  have h4 : 319000*H ≤ j*ord H j := by
    nlinarith
  rw [add_mul,one_mul] at ha
  unfold width
  rw [add_mul,one_mul]
  refine ⟨even_two_mul _,le_max_left ..,le_max_right ..,?_⟩
  omega

lemma save {H j t : ℕ} (ht : 0 < t) (hH : 10000000 ≤ H) (hj : j ∈ Ico H (100000*H+2)) :
    (t:ℝ)^(width H j-249800*H) ≤ Fine.push (t^j)^ord H j := by
  have h1 : (1:ℝ) ≤ t := by exact_mod_cast ht
  rw [Fine.push,Nat.cast_pow,←Real.rpow_mul_natCast (by positivity),
    ←Real.rpow_natCast_mul (by positivity),←Real.rpow_natCast (t:ℝ) (width H j-249800*H)]
  apply Real.rpow_le_rpow_of_exponent_le h1
  have h : 25*(↑(width H j - 249800*H:ℕ):ℝ) ≤ 12*((j:ℝ)*ord H j) := by
    exact_mod_cast (ord_props hH hj).2.2.2
  linarith

end
end A270706.Level
