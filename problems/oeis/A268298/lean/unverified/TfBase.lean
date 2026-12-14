import TfLimit
open Finset OMA.S_oeis_a268298
namespace A268298

open Filter MeasureTheory Topology Set ArithmeticFunction

def tfBase (L z : ℕ) : ℤ := ∑ w ∈ L.divisorsAntidiagonal, G (z*w.2) w.1

lemma tf_div_info {L : ℕ} {w : ℕ × ℕ} (hw : w ∈ L.divisorsAntidiagonal) :
    0<w.1 ∧ 0<w.2 ∧ w.1≤L ∧ w.2≤L ∧ w.1*w.2=L := by
  obtain ⟨he,hn⟩ := Nat.mem_divisorsAntidiagonal.mp hw
  have h1 : 0<w.1 := Nat.pos_of_ne_zero fun h => hn (by rw [←he,h,zero_mul])
  have h2 : 0<w.2 := Nat.pos_of_ne_zero fun h => hn (by rw [←he,h,mul_zero])
  exact ⟨h1,h2,he ▸ Nat.le_mul_of_pos_right w.1 h2,he ▸ Nat.le_mul_of_pos_left w.2 h1,he⟩

lemma tf_base_term {L : ℕ} (hL : 1<L) (w : ℕ × ℕ) (hw : w∈L.divisorsAntidiagonal) :
    Tendsto (fun z : ℕ => (G (z*w.2) w.1:ℝ)/(z:ℝ)^(L-1)) atTop
      (𝓝 (if w=(L,1) then (-1:ℝ)^(L-1)/(L-1).factorial else 0)) := by
  obtain ⟨hf,hg,hf',_,he⟩ := tf_div_info hw
  split
  next h =>
    subst w
    have h := (tf_choose (L-1)).const_mul ((-1:ℝ)^(L-1))
    rw [←mul_div_assoc,mul_one] at h
    refine h.congr' ?_
    filter_upwards [eventually_gt_atTop (L+1)] with z hz
    simp only [mul_one,G_F hL hz,F,Int.cast_mul,Int.cast_pow,Int.cast_neg,Int.cast_one,
      Int.cast_natCast,mul_div_assoc]
  next h =>
    have hf1 : w.1<L := by
      by_contra! hc
      have he' : w.1=L := by omega
      rw [he'] at he
      exact h (Prod.ext he' (Nat.eq_of_mul_eq_mul_left (by omega : 0<L) (he.trans (mul_one L).symm)))
    by_cases ha : w.1=1
    · refine tendsto_const_nhds.congr' ?_
      filter_upwards [eventually_gt_atTop (2:ℕ)] with z hz
      simp [ha,G_unit (show 2<z*w.2 from hz.trans_le (Nat.le_mul_of_pos_right z hg))]
    have hi := (tf_choose_small (show w.1-1<L-1 by omega) hg).const_mul ((-1:ℝ)^(w.1-1))
    rw [mul_zero] at hi
    refine hi.congr' ?_
    filter_upwards [eventually_gt_atTop (w.1+1)] with z hz
    have hj := hz.trans_le (Nat.le_mul_of_pos_right z hg)
    simp only [G_F (by omega : 1<w.1) hj,F,Int.cast_mul,Int.cast_pow,Int.cast_neg,Int.cast_one,
      Int.cast_natCast,mul_div_assoc]

lemma tf_base_limit {L : ℕ} (hL : 1<L) :
    Tendsto (fun z : ℕ => (tfBase L z:ℝ)/(z:ℝ)^(L-1)) atTop
      (𝓝 ((-1:ℝ)^(L-1)/(L-1).factorial)) := by
  have hi := tendsto_finsetSum _ (tf_base_term hL)
  have hw : (L,1) ∈ L.divisorsAntidiagonal := Nat.mem_divisorsAntidiagonal.mpr ⟨mul_one L,by omega⟩
  simpa only [tfBase,Int.cast_sum,sum_div,sum_ite_eq',if_pos hw] using hi
