import Light
namespace A262954.Window
open Finset Sift DivSum Mesh LogBound Bilinear MainWeight LowFreq
open Wide (shallow root_zero)
open scoped Classical
noncomputable section
variable {c n M R T U d a i b L H A X W q V k j m s h p r e Y Z g D x y : ℕ} {u v t z ε : ℝ}

def crop (n X d : ℕ) := if d≤X then toll n d else 0

theorem crop_nn (n X d : ℕ) : 0≤crop n X d := by unfold crop; split;exact toll_nn ..;exact le_rfl

theorem crop_mul (ha : 0<a) (hb : 0<b) (hc : a.Coprime b) (n X : ℕ) :
    crop n X (a*b) ≤ crop n X a * crop n X b := by
  by_cases he : a*b≤X
  · rw [crop,crop,crop,if_pos he,if_pos ((Nat.le_mul_of_pos_right a hb).trans he),
      if_pos ((Nat.le_mul_of_pos_left b ha).trans he),toll_mul ha hb hc]
  rw [crop,if_neg he]
  exact mul_nonneg (crop_nn ..) (crop_nn ..)

theorem crop_bound (hw : shallow n X) (hp : p.Prime) (hk : 0<k) (hd : p^k∣8*n+1) :
    badLight n X (p^k) ≤ 1+14/(p:ℝ) := by
  let f (i : ℕ) : ℝ := if i=0 then 1 else (i+1:ℝ)/p
  have he : ∑ i ∈ range 5, f i = 1+14/(p:ℝ) := by
    norm_num [sum_range_succ,f];ring
  rw [← he,badLight,Nat.sum_divisors_prime_pow hp]
  change ∑ i ∈ range (k+1), crop n X (p^i) ≤ _
  have hh : ∀ i ∈ range (k+1), i ∉ range 5 → crop n X (p^i) = 0 := by
    intro i hi hl
    rw [mem_range] at hi hl
    apply if_neg
    intro h
    exact hw p hp ((Nat.pow_le_pow_right hp.pos (show 5 ≤ i by omega)).trans h)
      (dvd_trans (pow_dvd_pow p (by omega : 4≤k)) hd)
  have hs : range (k+1) ∩ range 5 ⊆ range (k+1) := inter_subset_left
  rw [← sum_subset hs (f:=fun i => crop n X (p^i)) (fun i hi hi' =>
    hh i hi fun h => hi' (mem_inter.mpr ⟨hi,h⟩))]
  apply le_trans _ (sum_le_sum_of_subset_of_nonneg (inter_subset_right (s₁:=range (k+1)))
    (f:=f) (by intro i _ _;unfold f;split <;> positivity))
  refine sum_le_sum fun i _ => ?_
  unfold crop f
  split
  · by_cases h : i=0
    · simp [h,light_one]
    rw [if_neg h]
    exact toll_pp hp (dvd_trans (dvd_pow_self p hk.ne') hd) (by omega)
  split <;> positivity

theorem bad_bound (hw : shallow n X) (hd : M∣8*n+1) :
    badLight n X M ≤ rev M ^ 14 := by
  induction M using Nat.recOnPrimeCoprime with
  | zero => simp at hd
  | prime_pow p k hp =>
    cases k with
    | zero =>
      simp [badLight,rev,light_one]
      split <;> norm_num
    | succ k =>
      apply (crop_bound hw hp (Nat.succ_pos _) hd).trans
      apply le_trans _ (pow_le_pow_left₀ (by positivity) (rev_low hp (Nat.succ_pos k)) 14)
      simpa [div_eq_mul_inv] using (one_add_mul_le_pow (show -2 ≤ 1/(p:ℝ) by
        linarith [show 0 ≤ 1/(p:ℝ) by positivity]) 14)
  | coprime a b ha hb hc ih ij =>
    rw [rev_mul hc,mul_pow]
    apply le_trans _ (mul_le_mul (ih (dvd_trans (dvd_mul_right ..) hd))
      (ij (dvd_trans (dvd_mul_left ..) hd)) (badLight_nn ..) (pow_nonneg (rev_nn _) _))
    unfold badLight
    rw [Local.divisor_product hc,sum_mul_sum]
    apply sum_le_sum
    intro i hi
    apply sum_le_sum
    intro j hj
    have h := (Nat.mem_divisors.mp hi).1
    have h' := (Nat.mem_divisors.mp hj).1
    exact crop_mul (Nat.pos_of_dvd_of_pos h (by omega)) (Nat.pos_of_dvd_of_pos h' (by omega))
      (Nat.Coprime.of_dvd h h' hc) _ _

theorem light_bound (hw : shallow n X) :
    rootLight n X ≤ rev (8*n+1)^14 * har X ^ 8 := by
  apply (light_split hw).trans
  exact mul_le_mul (bad_bound hw (dvd_refl _)) (av_le X 3)
    (sum_nonneg fun i _ => by unfold LogBound.tau;positivity) (pow_nonneg (rev_nn _) _)

end
end A262954.Window
