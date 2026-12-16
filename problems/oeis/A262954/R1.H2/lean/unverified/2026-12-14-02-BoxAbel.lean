import BoxLip
namespace A262954.Window
open Finset Sift DivSum Mesh LogBound Bilinear MainWeight LowFreq
open Wide (shallow root_zero)
open scoped Classical
noncomputable section
variable {c n M R T U d a i b L H A X W q V k j m s h p r Y Z g D x y : ℕ} {u v t z ε : ℝ}
open Wave (e e_add e_norm G G_bound G_period)
open Wide (sites tone grid height)
open Majority (Poly coord)
variable {P : ℕ}

theorem parts (f g : ℕ → ℂ) (h : x≤y) :
    (∑ i ∈ Ico x (y+1), f i*g i) = f y*(∑ i ∈ Ico x (y+1), g i) -
       ∑ i ∈ Ico x y, (f (i+1)-f i)*(∑ j ∈ Ico x (i+1),g j) := by
  induction y, h using Nat.le_induction with
  | base => simp
  | succ y h ih =>
    rw [sum_Ico_succ_top (h.trans (Nat.le_succ y)),ih,
      sum_Ico_succ_top (f:=g) (h.trans (Nat.le_succ y)),
      sum_Ico_succ_top (f:=fun i => (f (i+1)-f i)*(∑ j ∈ Ico x (i+1),g j)) h]
    ring

theorem parts_le (f g : ℕ → ℂ) (h : x≤y) (ht : 0≤t)
    (hg : ∀ z, ‖∑ i ∈ Ico x z, g i‖ * t ≤ u) :
    ‖∑ i ∈ Ico x (y+1), f i*g i‖ * t ≤
       (‖f y‖ + ∑ i ∈ Ico x y, ‖f (i+1)-f i‖)*u := by
  rw [parts f g h]
  apply (mul_le_mul_of_nonneg_right ((norm_sub_le ..).trans
    (add_le_add le_rfl (norm_sum_le ..))) ht).trans
  rw [_root_.norm_mul,add_mul,add_mul, mul_assoc,sum_mul,sum_mul]
  refine add_le_add (mul_le_mul_of_nonneg_left (hg _) (norm_nonneg _)) (sum_le_sum ?_)
  intro i hi
  rw [_root_.norm_mul,mul_assoc]
  exact mul_le_mul_of_nonneg_left (hg _) (norm_nonneg _)

theorem box_total (hP : 0<P) (hw : 0<W) (hk : 3≤k)
    (h : Ico x (y+1) ⊆ highBand W P) :
    ∑ i ∈ Ico x y, ‖box P W (i+1)^k - box P W i^k‖ ≤ 2*loss k := by
  have h₁ : Ico x y ⊆ highBand W P := (Ico_subset_Ico le_rfl (Nat.le_succ _)).trans h
  have h₂ (i) (hi : i ∈ Ico x y) : i+1 ∈ highBand W P := by
    obtain ⟨a,b⟩ := mem_Ico.mp hi
    exact h (mem_Ico.mpr ⟨by omega,by omega⟩)
  have he (f : ℕ → ℕ) (hf : ∀ i ∈ Ico x y, f i ∈ highBand W P) (hg : Function.Injective f) :
      ∑ i ∈ Ico x y, ‖box P W (f i)‖^2 ≤ P/(W:ℝ) := by
    rw [← sum_image (g:=f) (hg.injOn (s:=Ico x y)) (f:=fun i => ‖box P W i‖^2)]
    exact (sum_le_sum_of_subset_of_nonneg (image_subset_iff.mpr hf) (by intros; positivity)).trans
      (box_mass hP hw)
  apply (sum_le_sum (s:=Ico x y) fun i hi => box_var hP hw hk (h₁ hi) (h₂ i hi)).trans
  rw [← mul_sum,sum_add_distrib]
  apply (mul_le_mul_of_nonneg_left (add_le_add (he _ h₂ Nat.succ_injective)
    (he id (fun i hi => h₁ hi) Function.injective_id))
    (mul_nonneg (loss_nn _) (by positivity))).trans_eq
  field_simp
  <;> ring

end
end A262954.Window
