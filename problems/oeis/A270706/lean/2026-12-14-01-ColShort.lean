import Slow
namespace A270706.Pocket
open Finset Real Filter Smooth Average Curve
open scoped Topology
set_option exponentiation.threshold 5000
noncomputable section
open scoped Classical

def Flat (X : ℕ) := (penalty (X^5)*(1+log (↑(X^5:ℕ):ℝ)))^2 ≤ X
lemma flat_aux (k : ℕ) : ∀ᶠ X : ℕ in atTop, ((38403*log (↑(X^5:ℕ):ℝ))^k*(1+log (↑(X^5:ℕ):ℝ)))^2 ≤ X := by
  filter_upwards [scaled_log (38403*5) ((k+1)*2),eventually_ge_atTop 7] with X h h7
  have h0 := log_large h7
  rw [Nat.cast_pow,Real.log_pow]
  push_cast
  rw [pow_mul,pow_succ] at h
  apply le_trans _ h
  have he : 0 ≤ log X := by linarith
  rw [←mul_assoc]
  apply pow_le_pow_left₀ (by positivity)
  exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)

lemma flat_late : ∀ᶠ X : ℕ in atTop, Flat X := flat_aux degree

lemma col_short {X B j : ℕ} (hb : 2 ≤ B) (hB : Slow B) (hX : Flat X) (hl : B^2 ≤ X)
    (hj : j ≤ X) (s : Finset ℕ) (hs : s ⊆ Icc (B+1) (X^5))
    (ho : ∀ q ∈ s, ¬2 ∣ q) (x : ℕ) :
    ∑ q ∈ s, ∑ y ∈ range j, collision q x y ≤ X*((1+12*penalty B)/B) := by
  have hx : 2 ≤ X := hb.trans ((Nat.le_self_pow (by decide) _).trans hl)
  have hk := hx.trans (Nat.le_self_pow (by decide : 5 ≠ 0) X)
  obtain ⟨n,hn⟩ := mock x s ho
  have hs' : s ⊆ Icc 1 (X^5) := hs.trans (Icc_subset_Icc (by omega) le_rfl)
  have h1 := (sum_le_sum_of_subset_of_nonneg hs' (f:=fun q => ((rootsAt n q).card:ℝ)/q)
    (by intros;positivity)).trans (partial_bound hk le_rfl n)

  have h2 := dyadic hb hB n (X^5) s (hs.trans (Icc_subset_Icc le_rfl
    (Nat.lt_two_pow_self.le.trans (Nat.le_mul_of_pos_right _ (by omega)))))
  have h3 : penalty (X^5)*(1+log (↑(X^5:ℕ):ℝ)) ≤ (X:ℝ)/B := by
    rw [le_div_iff₀ (by positivity)]
    unfold Flat at hX
    nlinarith [show (B:ℝ)^2 ≤ X by exact_mod_cast hl, sq_nonneg
      (penalty (X^5)*(1+log (↑(X^5:ℕ):ℝ)) - B)]
  have he (q) (hq : q ∈ s) : (∑ y ∈ range j, collision q x y) ≤
      ((rootsAt n q).card:ℝ)/q + X*(((rootsAt n q).card:ℝ)/q/q) := by
    have hq' := (mem_Icc.mp (hs hq)).1
    have he : (∑ y ∈ range j, collision q x y) = incidences n q j 0 / q := by
      simp only [collision,hn q hq,incidences,hitShift,zero_add,sum_div,ite_div,zero_div]
    rw [he,show ((rootsAt n q).card:ℝ)/q + X*(((rootsAt n q).card:ℝ)/q/q) =
       (((rootsAt n q).card:ℝ) + X/q*(rootsAt n q).card)/q by ring]
    have hh := (abs_le.mp (incidences_error (by omega : 0 < q) n j 0)).2
    apply div_le_div_of_nonneg_right _ (by positivity)
    have hh' : (j:ℝ)/q ≤ (X:ℝ)/q := by gcongr
    linarith [mul_le_mul_of_nonneg_right hh' (Nat.cast_nonneg (α:=ℝ) (rootsAt n q).card)]
  apply (sum_le_sum he).trans
  rw [sum_add_distrib,←mul_sum]
  exact (add_le_add (h1.trans h3) (mul_le_mul_of_nonneg_left h2 (by positivity))).trans_eq (by ring)

end
end A270706.Pocket
