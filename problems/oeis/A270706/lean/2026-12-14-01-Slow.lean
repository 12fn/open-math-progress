import Ten
namespace A270706.Pocket
open Finset Real Filter Smooth Average Curve
open scoped Topology
set_option exponentiation.threshold 5000
noncomputable section
open scoped Classical


lemma slow : ∀ᶠ b : ℕ in atTop, penalty (2*b) ≤ 3/2 * penalty b := by
  have h : Tendsto (fun b : ℕ => log (b:ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have he : Tendsto (fun b : ℕ => (1+log 2/log b)^degree) atTop (𝓝 1) := by
    simpa using (tendsto_const_nhds (x := (1:ℝ)) |>.add
      (h.const_div_atTop (log 2))).pow degree
  filter_upwards [he.eventually (ge_mem_nhds (by norm_num : (1:ℝ) < 3/2)),
    eventually_ge_atTop 2] with b hb h2
  have hl : 0 < log b := Real.log_pos (by exact_mod_cast (show 1 < b from h2))
  apply le_trans _ (mul_le_mul_of_nonneg_right hb (penalty_pos h2).le)
  unfold penalty
  rw [Nat.cast_mul,Nat.cast_ofNat,Real.log_mul (by norm_num) (by positivity),←mul_pow]
  exact le_of_eq (congrArg (fun x : ℝ => x^degree) (by field_simp;ring))


def Slow (B : ℕ) := ∀ b ≥ B, penalty (2*b) ≤ 3/2 * penalty b

lemma slow_late : ∀ᶠ B : ℕ in atTop, Slow B := by
  obtain ⟨b,h⟩ := eventually_atTop.mp slow
  exact eventually_atTop.mpr ⟨b,fun _ he _ hq => h _ (he.trans hq)⟩

lemma slope {B : ℕ} (hb : 2 ≤ B) (n : ℕ) {s : Finset ℕ}
    (hs : s ⊆ Icc (B+1) (2*B)) :
    ∑ q ∈ s, ((rootsAt n q).card:ℝ)/q/q ≤ 2*penalty (2*B)/B := by
  have hb0 : (0:ℝ) < B := by positivity
  have h1 := root_sum (by omega : 2 ≤ 2*B) le_rfl n
  apply le_trans (b := ∑ q ∈ s, ((rootsAt n q).card:ℝ)/B/B)
  · apply sum_le_sum
    intro q hq
    have hh : B ≤ q := by have := (mem_Icc.mp (hs hq)).1;omega
    gcongr
  rw [←sum_div,←sum_div]
  have hh := sum_le_sum_of_subset_of_nonneg (f:=fun q => ((rootsAt n q).card:ℝ))
    (hs.trans (Icc_subset_Icc (by omega : 1 ≤ B+1) le_rfl)) (by intros; positivity)
  apply div_le_div_of_nonneg_right _ hb0.le
  rw [div_le_iff₀ hb0]
  push_cast at h1
  linarith

lemma dyadic {B : ℕ} (hb : 2 ≤ B) (h : Slow B) (n : ℕ)
    (l : ℕ) (s : Finset ℕ) (hs : s ⊆ Icc (B+1) (2^l*B)) :
    ∑ q ∈ s, ((rootsAt n q).card:ℝ)/q/q ≤ 12*penalty B/B := by
  induction l generalizing B s with
  | zero =>
    have hh : s = ∅ := by
      ext q
      have he : q ∉ s := fun hq => by have := mem_Icc.mp (hs hq);simp at this;omega
      simp [he]
    rw [hh,sum_empty]
    have := penalty_pos hb
    positivity
  | succ l ih =>
    rw [←sum_filter_add_sum_filter_not s (fun q => q ≤ 2*B)]
    have h1 := slope hb n (s:=s.filter (fun q => q ≤ 2*B))
      (fun q hq => mem_Icc.mpr ⟨(mem_Icc.mp (hs (mem_filter.mp hq).1)).1,(mem_filter.mp hq).2⟩)
    have h2 := ih (by omega : 2 ≤ 2*B) (fun b he => h b (by omega))
      (s.filter (fun q => ¬ q ≤ 2*B)) (by
        intro q hq
        obtain ⟨hq1,hq2⟩ := mem_filter.mp hq
        have h3 := (mem_Icc.mp (hs hq1)).2
        rw [pow_succ,mul_assoc] at h3
        exact mem_Icc.mpr ⟨by omega,h3⟩)
    apply (add_le_add h1 h2).trans
    push_cast
    field_simp
    linarith [h B le_rfl]

end
end A270706.Pocket
