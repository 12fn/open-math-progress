import SieveData
namespace A270706.Level
open Finset Real Filter Moment
set_option exponentiation.threshold 5000
noncomputable section
open scoped Classical

def loss (up : Bool) (i : ℕ) : ℝ :=
  ((if up then upper i else lower i : ℕ):ℝ)/scale

def cost (i : ℕ) : ℝ := (51*gap i)/(100*(idx i:ℝ))

lemma loss_nn (up : Bool) (i : ℕ) : 0 ≤ loss up i := by unfold loss; positivity

lemma checked {i : ℕ} (hi : 2 ≤ i) (hh : i < 435) : verified i := by
  have h := certificate (⟨i-2,by omega⟩ : Fin 433)
  simpa only [Nat.sub_add_cancel hi] using h

lemma idx_bounds {i : ℕ} (hi : 2 ≤ i) (hh : i < 435) :
    2 ≤ idx i ∧ idx (i+1) ≤ 9600 ∧ 0 < gap i ∧ gap i ≤ idx i := by
  unfold gap idx
  split_ifs <;> omega

lemma scale_pos : (0:ℝ) < scale := by unfold scale; positivity

lemma loss_min {i : ℕ} (hi : 2 ≤ i) (hh : i ≤ 435) (up : Bool) :
    (1:ℝ)/10^12 ≤ loss up i := by
  have h : 100 ≤ if up then upper i else lower i := by
    rcases hh.eq_or_lt with rfl | h
    · rw [endpoints.1,endpoints.2.1]
      simp
    have hv := (checked hi h).2.2.2
    split <;> tauto
  rw [loss,le_div_iff₀ scale_pos]
  exact le_trans (by norm_num [scale] : (1:ℝ)/10^12*scale ≤ 100) (by exact_mod_cast h)

lemma loss_base {i : ℕ} (h : lower i = scale) : loss false i = 1 := by
  simp [loss,h,div_self scale_pos.ne']

lemma cost_step {i a b c : ℕ} (hi : 2 ≤ i) (hh : i < 435)
    (h : (100*idx i-51*gap i)*a ≥ 100*idx i*b+51*gap i*c) :
    (b:ℝ)/scale+cost i*(c/scale:ℝ) ≤ (1-cost i)*(a/scale:ℝ) := by
  obtain ⟨h2,_,_,h3⟩ := idx_bounds hi hh
  have he : (100*(idx i:ℝ)-51*gap i)*a ≥ 100*(idx i:ℝ)*b+51*gap i*c := by
    have h1 := Nat.cast_le (α := ℝ) |>.mpr h
    push_cast [Nat.cast_sub (show 51*gap i ≤ 100*idx i by omega)] at h1
    exact h1
  have hp := scale_pos
  have hi' : 0 < (idx i:ℝ) := by exact_mod_cast (show 0 < idx i by omega)
  unfold cost
  field_simp
  linarith

lemma recurse {i : ℕ} (hi : 2 ≤ i) (hh : i < 435) (up : Bool)
    (hn : ¬(up = false ∧ lower i = scale)) :
    loss up (i+1) + cost i * loss (!up) (lag i) ≤ (1-cost i)*loss up i ∧
      (i < 42 → loss (!up) (lag i) = 1) := by
  have h := checked hi hh
  cases up
  · obtain ⟨hle,hb⟩ := h.2.1.resolve_left (fun he => hn ⟨rfl,he⟩)
    exact ⟨cost_step hi hh hb,by omega⟩
  · exact ⟨cost_step hi hh h.1, fun he => loss_base (h.2.2.1 he)⟩

lemma loss_low : loss false 42 ≤ 85/100 := by
  change (lower 42:ℝ)/scale ≤ 85/100
  rw [div_le_div_iff₀ scale_pos (by norm_num),mul_comm]
  exact_mod_cast endpoints.2.2

end
end A270706.Level
