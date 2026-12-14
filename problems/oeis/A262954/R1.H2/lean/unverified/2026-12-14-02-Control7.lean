import Shift7
namespace A262954.Wide
open Finset Sift Bilinear LowFreq MainWeight DivSum
open SplitSieve (point)
open scoped Classical
open Majority
open Wave (e e_add e_norm)
open Spectrum (bits)
noncomputable section
variable {c n M R T U d a i b L H A X W q V k j m s h p r e Y Z : ℕ} {u v t z ε : ℝ}
theorem bound_interval (f : ℕ → ℝ) (n : ℕ) (hu : 0≤u)
    (hf : ∀ i, i<k → |f (4*j+i+1)| ≤ u) :
    |∑ i ∈ range k, (-1:ℝ)^(4*j+i) *
        (f (4*j+i+1)*(Local.ratio n 7 (4*j+i+1):ℝ))| ≤ u*((8/3)/7^j) := by
  apply (abs_sum_le_sum_abs ..).trans
  apply le_trans _ (mul_le_mul_of_nonneg_left (ratio_tail n j k) hu)
  rw [mul_sum]
  apply sum_le_sum
  intro i hi
  simp only [abs_mul,abs_pow,abs_neg,abs_one,one_pow,one_mul,abs_of_nonneg (ratio_pos ..)]
  exact mul_le_mul_of_nonneg_right (hf i (mem_range.mp hi)) (ratio_pos ..)

theorem control_seven (c n : ℕ) (f : ℕ → ℝ) (hu : 0≤u) (hv : 0≤v)
    (hf : ∀ i, i≤4*j → |f i| ≤ u) (hg : ∀ i, |f i| ≤ v) :
    |seven n c 1 (4*j+k) f| ≤ 11/3*u + (8/3)/7^j*v := by
  have h₀ := share_bounds c n 1
  have h₁ : |share c n 1 * f 0| ≤ u := by
    rw [abs_mul,abs_of_nonneg (show 0≤ share c n 1 by linarith)]
    exact (mul_le_of_le_one_left (abs_nonneg _) h₀.2).trans (hf 0 (by omega))
  have h₂ := bound_interval (j:=0) (k:=4*j) f n hu (fun i hi => hf _ (by omega))
  simp only [Nat.mul_zero,zero_add,pow_zero,div_one] at h₂
  have h₃ := bound_interval (j:=j) (k:=k) f n hv (fun i _ => hg _)
  rw [seven,sum_range_add]
  exact (abs_sub _ _).trans ((add_le_add h₁ ((abs_add_le ..).trans
    (add_le_add h₂ h₃))).trans (by apply le_of_eq; ring))

theorem estimate (hy : 0<Y) (hx : Y≤X) (hk : X<7^(4*j+k+1))
    (he : 0≤ε) (hv : 0≤v) (h : near c n Y X u ε) (h' : near c n 1 X u v)
    (w : ℕ → ℝ) (hs : ∀ d, X<d → w d=0)
    (hf : ∀ i, 0< i → i≤7^(4*j)*Y → w i = w 1) (hw : ∀ i, 0≤w i) (ha : Antitone w) :
    |whole c n X w - u*local7 c n (4*j+k) w 1| ≤
      (11/3*ε + (8/3)/7^j*v)*w 1 := by
  rw [deviation_eq hk c n w hs]
  have hl (i) (hi : i≤4*j) : |deviation c n X w u i| ≤ w 1*ε := by
    apply deviation_near hy hx h w _ hw ha he
    intro a hp hu
    have hh := Nat.pow_le_pow_right (by decide : 0<7) hi
    rw [hf _ (by positivity) (Nat.mul_le_mul hh hu),
        hf _ (by positivity) (Nat.mul_le_mul_right _ hh)]
  have hb (i) : |deviation c n X w u i| ≤ w 1*v := by
    exact deviation_near (by decide) (hy.trans_le hx) h' w
      (fun a hp hu => by rw [show a=1 by omega]) hw ha hv
  exact (control_seven c n _ (mul_nonneg (hw _) he) (mul_nonneg (hw _) hv)
    hl hb).trans (by apply le_of_eq;ring)

end
end A262954.Wide
