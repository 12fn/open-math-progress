import Rect
namespace A270706.Smooth
open Finset
noncomputable section

def delta (n D X : ℕ) (M : ℝ) (d : ℕ) :=
  (42/(D:ℝ)) * |rect n d X - X*M| +
    ∑ i ∈ range X, 18*(1/(D:ℝ)^3)*stepG i * |rect n d (i+1) - ((i+1:ℕ):ℝ)*M|

lemma single_aggregate {n X D : ℕ} (h : window n X D) (M : ℝ) :
    |half n X - X*M| ≤ ∑ d ∈ mid D, delta n D X M d := by
  rw [smooth_rect h M]
  refine (abs_sum_le_sum_abs ..).trans (sum_le_sum fun d hd => ?_)
  apply (abs_add_le ..).trans
  unfold delta
  apply add_le_add
  · rw [abs_mul]
    exact mul_le_mul_of_nonneg_right (wt_abs (by exact_mod_cast h.1)
      (by exact_mod_cast (mem_Ico.mp hd).1) (by positivity)
      (by exact_mod_cast (h.spec le_rfl).1.2)) (abs_nonneg _)
  refine (abs_sum_le_sum_abs ..).trans (sum_le_sum fun i hi => ?_)
  rw [abs_mul]
  exact mul_le_mul_of_nonneg_right (h.delta hd (mem_range.mp hi)) (abs_nonneg _)

lemma aggregate {E : Finset ℕ} {X D : ℕ} (M : ℕ → ℝ)
    (h : ∀ n ∈ E, window n X D) {Z : ℝ} (hz : 0 ≤ Z)
    (hr : ∀ d ∈ mid D, ∀ j ≤ X, ∑ n ∈ E, |rect n d j - j*M n| ≤ Z) :
    ∑ n ∈ E, |half n X - X*M n| ≤ 480 * Z := by
  rcases E.eq_empty_or_nonempty with hE|⟨a,ha⟩
  · rw [hE,sum_empty]; positivity
  have hd0 := (h a ha).1
  have hD : (0:ℝ) < D := by positivity
  apply le_trans (sum_le_sum fun n hn => single_aggregate (h n hn) (M n))
  rw [sum_comm]
  have hb (d : ℕ) (hd : d ∈ mid D) : ∑ n ∈ E, delta n D X (M n) d ≤ 96/(D:ℝ) * Z := by
    unfold delta
    rw [sum_add_distrib,←mul_sum,sum_comm (s := E) (t := range X)]
    calc
      _ ≤ (42/(D:ℝ))*Z + ∑ i ∈ range X, 18*(1/(D:ℝ)^3)*stepG i * Z := by
        apply add_le_add (mul_le_mul_of_nonneg_left (hr d hd X le_rfl) (by positivity))
        apply sum_le_sum
        intro i hi
        have hpos := step_pos i
        rw [←mul_sum]
        exact mul_le_mul_of_nonneg_left (hr d hd (i+1) (mem_range.mp hi)) (by positivity)
      _ ≤ (42/(D:ℝ))*Z + 18*(1/(D:ℝ)^3)*(3*(D:ℝ)^2)*Z := by
        rw [←sum_mul,←mul_sum]
        gcongr
        exact step_mass (h a ha)
      _ = _ := by field_simp; ring
  apply (sum_le_sum hb).trans
  have hc : (mid D).card = 5*D := by rw [mid,Nat.card_Ico]; omega
  rw [sum_const,nsmul_eq_mul,hc,Nat.cast_mul,Nat.cast_ofNat]
  field_simp
  linarith

theorem forced_box {n X D : ℕ} (h : window n X D) (M : ℝ) :
    ∃ d ∈ mid D, ∃ j ≤ X, |half n X - X*M| ≤ 480 * |rect n d j - j*M| := by
  have he : (mid D ×ˢ range (X+1)).Nonempty :=
    ⟨(D,0),mem_product.mpr ⟨mem_Ico.mpr ⟨le_rfl,by have := h.1;omega⟩,
      mem_range.mpr (Nat.succ_pos X)⟩⟩
  obtain ⟨⟨d,j⟩,hdj,hm⟩ := exists_max_image _ (fun p : ℕ × ℕ =>
    |rect n p.1 p.2 - p.2*M|) he
  obtain ⟨hd,hj⟩ := mem_product.mp hdj
  refine ⟨d,hd,j,Nat.le_of_lt_succ (mem_range.mp hj),?_⟩
  have hg := aggregate (X := X) (D := D) (E := {n}) (fun _ => M)
    (by simpa using h) (abs_nonneg (rect n d j - j*M)) (by
      intro e he i hi
      rw [sum_singleton]
      exact hm (e,i) (mem_product.mpr ⟨he,mem_range.mpr (Nat.lt_succ_of_le hi)⟩))
  rwa [sum_singleton] at hg

end
end A270706.Smooth
