import Unfold
namespace A262954.BoxSum
open Finset DivSum Local Arc
open scoped Classical
noncomputable section
variable {n x d v H L X Y T R U a b : ℕ} {c B : ℝ} {f g : ℕ → ℝ}


variable {J : Finset ℕ} {E : ℕ}
theorem size_scale (n : ℕ) : size n ≤ scale n := by
  have := scale_size n
  nlinarith

theorem center_bound (ht : 0<T) (hb : (1:ℚ) ≤ E * ∑ q ∈ J, Local.b n q) :
    1 ≤ 2*(E:ℝ)*center n T J := by
  have h₂ := series_pos (u:=5*T) (by omega)
  have h₃ : (1:ℝ) ≤ E * ∑ q ∈ J, (Local.b n q:ℝ) := by exact_mod_cast hb
  have h₄ := mul_le_mul h₃ h₂ (by norm_num) (by linarith)
  unfold center
  linarith only [h₄]

theorem outside (hn : 40000000<n) (hj : J ⊆ Icc 1 Y)
    (hb : (1:ℚ) ≤ E * ∑ q ∈ J, Local.b n q) (hy : 1≤Y)
    (hs : 64*E*Y^2 ≤ size n) (hf : OMA.S_oeis_a262954.a n ≤ 1) :
    ∃ L ≤ size n, ∃ X, scale n ≤ X ∧ X ≤ 5*scale n ∧
      (size n:ℝ)/(128*E) < |sumQ n L X (Icc 1 X \ J)| := by
  have he : 0 < E := by
    by_contra! h
    simp [show E=0 by omega] at hb
    norm_num at hb
  have ht : 0 < scale n := by have := size_scale n; have := size_min hn;omega
  have hyy : Y ≤ size n := by
    apply le_trans _ hs
    exact le_trans (Nat.le_self_pow (by decide : 2≠0) Y)
      (Nat.le_mul_of_pos_left _ (by positivity))
  by_contra! h
  have hu : 2*size n*center n (scale n) J ≤
      8*(OMA.S_oeis_a262954.a n:ℝ)+8*(size n/(128*E)+6*(Y:ℝ)^2) := by
    apply center_le hn (by positivity)
    intro l hl i hi hk
    have hj' : J ⊆ Icc 1 i :=
      hj.trans (Icc_subset_Icc_right (hyy.trans ((size_scale n).trans hi)))
    have hh := (abs_add_le ..).trans (add_le_add (h l hl i hi hk)
      (sumQ_close (n:=n) hj (hl.trans (size_scale n)) ht hi hk))
    rw [unfold_rect hl (ht.trans_le hi),sumQ,← sum_sdiff hj' (f:=fun q => raw n l q * series (i/q))]
    unfold sumQ at hh
    rwa [add_sub_assoc]
  have hv := mul_le_mul_of_nonneg_left hu (Nat.cast_nonneg (α:=ℝ) E)
  have hp := mul_le_mul_of_nonneg_left (center_bound ht hb) (Nat.cast_nonneg (α:=ℝ) (size n))
  have hq : 64*(E:ℝ)*Y^2 ≤ size n := by exact_mod_cast hs
  have hr : (E:ℝ) ≤ E*(Y:ℝ)^2 := by
    exact_mod_cast Nat.le_mul_of_pos_right E (pow_pos hy 2)
  have hz : 0 < (size n:ℝ) := by exact_mod_cast (show 0<size n by have := size_min hn;omega)
  have hw := mul_le_mul_of_nonneg_left
    (show (OMA.S_oeis_a262954.a n:ℝ) ≤ 1 by exact_mod_cast hf) (Nat.cast_nonneg (α:=ℝ) E)
  have hw' : (E:ℝ)*(size n/(128*(E:ℝ))) = size n/128 := by field_simp
  linarith only [hv,hp,hq,hr,hz,hw,hw']

end
end A262954.BoxSum
