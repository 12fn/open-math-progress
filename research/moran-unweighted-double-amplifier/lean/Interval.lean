import Main
import Quant
import Caps
open Finset
noncomputable section
namespace Moran

theorem lowerRobust (b : Bool) :
    witness.Robust b Input.scale (data.mat b) 1 66 := by
  apply (lower b).robust_of_cap (B := 65)
  · intros; unfold Input.mat; positivity
  · intro i
    have h : data.caps b = true := by
      cases b
      · exact Input.caps_dB
      · exact Input.caps_Bd
    have t := of_decide_eq_true ((Input.sites_all _).mp h i)
    rw [Input.sum_sites, Input.wt_eq b graph_checked] at t
    have a := (Nat.cast_le (α := ℝ)).mpr t
    push_cast at a
    exact a
  · left; norm_num

theorem upperRobust (b : Bool) : K.Robust b 1 (tableK b) (-1) (-64) := by
  apply (hi b).robust_of_cap (B := 64)
  · intro i j; unfold tableK; split <;> cases b <;> norm_num [upper]
  · intro i
    have e (j : Site) : tableK b i j = (K.edge i j : ℝ) * upper b := by
      by_cases a : i = j <;> simp [Kedge,a,tableK]
    simp only [e,← sum_mul,← Nat.cast_sum]
    rw [show (∑ j, K.edge i j) = 127 from Kdeg i]
    cases b
    · norm_num [Net.w,Net.wt,Kdeg,upper]
    · norm_num [Net.w,Net.wt,K,upper]
  · right; norm_num

theorem within (b : Bool) {s : ℝ} (hs : 0 < s) (h : s ≤ 1/330000) :
    K.rho b (1+s) < witness.rho b (1+s) := by
  have dn : 0 < 1 + s * (-64) := by linarith
  have dp : 0 < 1 + s * 66 := by positivity
  have low := (lower b).quantitative hs dp (lowerRobust b)
  have high := (hi b).quantitative hs dn (upperRobust b)
  rw [one_mul,one_mul] at low
  rw [neg_one_mul,neg_one_mul,neg_le_neg_iff] at high
  refine high.trans_lt (lt_of_lt_of_le ?_ low)
  apply div_lt_div_of_pos_right _ (by positivity)
  apply add_lt_add_right
  rw [div_mul_eq_mul_div,div_mul_eq_mul_div,div_lt_div_iff₀ dn dp,
    mul_assoc,mul_assoc,mul_lt_mul_iff_right₀ hs]
  unfold witness
  rw [Kmass,KW,Input.totals,Input.wt_total b graph_checked]
  cases b
  · rw [mass_dB, weight_dB]
    norm_num [upper,Input.scale]
    linarith
  · rw [mass_Bd, weight_Bd]
    norm_num [upper,Input.scale]
    linarith

theorem interval :
    witness.Valid ∧ witness.Connected ∧
    ∀ r : ℝ, 1 < r → r ≤ 1 + 1/330000 →
      K.rho true r < witness.rho true r ∧ K.rho false r < witness.rho false r := by
  refine ⟨(lower true).valid,(lower true).connected,?_⟩
  intro r hr hu
  have a (b : Bool) := within b (sub_pos.mpr hr) (by linarith)
  simpa using And.intro (a true) (a false)

#print axioms interval
end Moran
