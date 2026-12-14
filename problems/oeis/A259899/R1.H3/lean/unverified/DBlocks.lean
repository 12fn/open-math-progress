import DPair
open Real Finset
namespace HeightSwitch.Uniform
noncomputable section
open _root_.HeightSwitch.Bounds
variable {s : ℝ} {n h j r N H : ℕ}

lemma State.near (h₁ : State s n h) : |(((h:ℝ)+2)^2-s*width n)-bias0 s| ≤ (width n)⁻¹ := by
  rw [show (((h:ℝ)+2)^2-s*width n)-bias0 s = residual s n h by unfold bias0 residual width; ring]
  have hv := h₁.close
  rw [scaled,abs_mul,abs_of_pos (width_pos _)] at hv
  rwa [← one_div,le_div_iff₀ (width_pos _),mul_comm]

lemma State.piece_bound (h₁ : State s n h) (hr : r ≤ j)
    (hu : (base (j+1))^21 ≤ width n) :
    width n * |piece s n h j r - centerVal s (j+1) r| ≤ bound s (j+1) := by
  unfold piece
  rw [show (j:ℝ)+1 = ((j+1:ℕ):ℝ) by simp] at hu ⊢
  apply pair_error h₁.sharp h₁.ref h₁.near (by simp)
  · rw [abs_of_nonneg (by positivity : 0 ≤ (r:ℝ))]
    exact_mod_cast (by omega : r ≤ j+1)
  · exact_mod_cast (by omega : 2 ≤ j+1 ∨ r = 0)
  · exact hu
  · push_cast; ring
  · have hh := Nat.le_mul_of_pos_right (j+1) (by omega : 0 < h+2)
    rw [Nat.cast_sub (by omega)]
    push_cast; ring

lemma small_block {M : ℝ} (h₁ : State s n h) (hM : 0 ≤ M) (hu : M ≤ (base (j+1))^21) :
    M*|measured s n h j| ≤ ((j:ℝ)+1)^2 * bound s (j+1) := by
  have hn := width_pos n
  let a := (j:ℝ)+1
  have ha : 1 ≤ a := by unfold a; simp
  have hb := base_bound ha
  have hp : 0 < base a := by linarith
  have hr : M*(6000*(radius a)^6) ≤ (base a)^114 := by
    have hf : 6000 ≤ (base a)^3 :=
      le_trans (by norm_num : (6000:ℝ) ≤ 32^3) (pow_le_pow_left₀ (by norm_num) hb 3)
    have ht : radius a ≤ base a := by unfold base radius; nlinarith
    calc
      _ ≤ (base a)^21*((base a)^3*(base a)^6) := by
        have hv : 0 ≤ radius a := by unfold radius; positivity
        exact mul_le_mul hu (mul_le_mul hf (pow_le_pow_left₀ hv ht 6) (by positivity)
          (by positivity)) (by positivity) (by positivity)
      _ = (base a)^30 := by rw [← pow_add,← pow_add]
      _ ≤ _ := pow_le_pow_right₀ (by linarith) (by decide)
  rw [measured,normalizeAt,abs_mul,abs_of_pos (by positivity : 0 < width n^2/exp (-s))]
  refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (sharp_block_estimate h₁.sharp)
    (by positivity)) hM).trans ?_
  change M*(width n^2/exp (-s)*(sharpCost a/width n^2)) ≤ a^2*bound s a
  unfold sharpCost bound
  field_simp
  have : 0 < sharpWeight a := exp_pos _
  linarith only [mul_le_mul_of_nonneg_right hr this.le]

lemma compare_block (h₁ : State s n h) (h₂ : State s N H) (hn : n ≤ N) (j : ℕ) :
    width n * |measured s n h j-measured s N H j| ≤ 2*((j:ℝ)+1)^2 * bound s (j+1) := by
  have hw : width n ≤ width N := by unfold width; gcongr
  have hp := width_pos n
  by_cases hb : (base (j+1))^21 ≤ width n
  · rw [measured_eq,measured_eq,← sum_sub_distrib]
    have he : 2*((j:ℝ)+1)^2 * bound s (j+1) =
        ∑ _u ∈ range (j+1), ∑ _v ∈ range (j+1), 2*bound s (j+1) := by
      simp only [sum_const, nsmul_eq_mul,card_range,Nat.cast_add,Nat.cast_one]
      ring
    rw [he]
    refine (mul_le_mul_of_nonneg_left (abs_sum_le_sum_abs _ _) hp.le).trans ?_
    rw [mul_sum]
    apply sum_le_sum
    intro u hu
    rw [← sum_sub_distrib]
    refine (mul_le_mul_of_nonneg_left (abs_sum_le_sum_abs _ _) hp.le).trans ?_
    rw [mul_sum]
    apply sum_le_sum
    intro v hv
    have hr : u-v+(v-u) ≤ j := by have := mem_range.mp hu; have := mem_range.mp hv; omega
    let c := centerVal s (j+1) ((u-v+(v-u) : ℕ):ℝ)
    have h₃ := h₁.piece_bound hr hb
    have h₄ := (mul_le_mul_of_nonneg_right hw (abs_nonneg _)).trans
      (h₂.piece_bound hr (hb.trans hw))
    refine (mul_le_mul_of_nonneg_left (abs_sub_le _ c _) hp.le).trans ?_
    rw [abs_sub_comm c]
    unfold c
    linarith only [h₃,h₄]
  · refine (mul_le_mul_of_nonneg_left (abs_sub _ _) hp.le).trans ?_
    linarith only [small_block h₁ hp.le (le_of_not_ge hb),small_block h₂ hp.le (le_of_not_ge hb)]

end
end HeightSwitch.Uniform
