import BetaGap

namespace A262954.LogMean
open Finset Sift DivSum Real
open scoped Classical
noncomputable section
variable {c n M R T U d a i b L H A X W q V k j m s h p r e Y Z g D x y P Q : ℕ}
variable {t u v : ℝ}

variable {f f₁ f₂ f₃ : AF}

open Filter Topology
open ArithmeticFunction.vonMangoldt
variable [NeZero q] {a₀ : ZMod q}

theorem core_range (ht : 0<t) (n : ℕ) : 0≤core t n ∧ core t n≤1 := by
  have hn : 0≤log n := by
    rcases Nat.eq_zero_or_pos n with h|h
    · simp [h]
    exact log_nonneg (by exact_mod_cast h)
  exact ⟨(exp_pos _).le,exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg
    (neg_nonpos.mpr ht.le) hn)⟩

theorem trial_factor (a₀ : ZMod q) (u : ℝ) (j : ℕ) (t : ℝ) (n : ℕ) :
    trial a₀ u j t n = bead a₀ j j t n * (core t n*(1-core t n)-u) := by
  unfold trial bead
  rw [pow_succ _ (j+1),pow_succ (1-core t n) j]
  ring

theorem bead_bounds (a₀ : ZMod q) (ht : 0<t) (n j : ℕ) :
    0≤bead a₀ j j t n ∧ bead a₀ j j t n≤residueClass a₀ n/n := by
  obtain ⟨hl,hu⟩ := core_range ht n
  have h := div_nonneg (residueClass_nonneg a₀ n) (Nat.cast_nonneg n)
  have hh := mul_nonneg h (pow_nonneg hl (j+1))
  refine ⟨mul_nonneg hh (pow_nonneg (sub_nonneg.mpr hu) j),?_⟩
  exact (mul_le_of_le_one_right hh (pow_le_one₀ (sub_nonneg.mpr hu)
    (sub_le_self _ hl))).trans (mul_le_of_le_one_right h (pow_le_one₀ hl hu))

theorem trial_le (a₀ : ZMod q) (hu : 0≤u) (ht : 0<t) (n j : ℕ) :
    trial a₀ u j t n ≤ residueClass a₀ n/n := by
  rw [trial_factor]
  have hh : core t n*(1-core t n)-u≤1 := by nlinarith [sq_nonneg (core t n-1/2)]
  exact (mul_le_of_le_one_right (bead_bounds a₀ ht n j).1 hh).trans (bead_bounds a₀ ht n j).2

structure Fence (l h : ℕ) (c₀ u : ℝ) : Prop where
  pos : 0<c₀
  low : 0≤u
  high : u<1/4
  limit : ∀ x : ℝ, (x≤exp (-c₀*h) ∨ exp (-c₀*l)≤x) → x*(1-x)≤u

theorem fence_exists (hl : L<H) :
    ∃ c₀ u, Fence L H c₀ u := by
  have h₁ : (L:ℝ)<H := by exact_mod_cast hl
  have hp : 0<(L:ℝ)+H := by linarith [Nat.cast_nonneg (α:=ℝ) L]
  have h₂ : 0<log 2 := by linarith [log_two_gt_d9]
  let c₀ : ℝ := 2*log 2/(L+H)
  have he : c₀*(L+H)=2*log 2 := div_mul_cancel₀ _ hp.ne'
  have hc : 0<c₀ := by unfold c₀;positivity
  have hv := mul_lt_mul_of_pos_left h₁ hc
  let a := exp (-c₀*H)
  let b := exp (-c₀*L)
  have ha : a<1/2 := by
    rw [one_div,← exp_log (by norm_num : (0:ℝ)<2),← exp_neg]
    exact exp_lt_exp.mpr (by linarith)
  have hb : 1/2<b := by
    rw [one_div,← exp_log (by norm_num : (0:ℝ)<2),← exp_neg]
    exact exp_lt_exp.mpr (by linarith)
  refine ⟨c₀,max (a*(1-a)) (b*(1-b)),hc, le_max_of_le_left
    (mul_nonneg (exp_pos _).le (by linarith)),max_lt ?_ ?_,?_⟩
  · nlinarith [sq_pos_of_ne_zero (ne_of_lt (sub_neg.mpr ha))]
  · nlinarith [sq_pos_of_ne_zero (ne_of_gt (sub_pos.mpr hb))]
  intro x hx
  change x≤a ∨ b≤x at hx
  rcases hx with h|h
  · apply le_max_of_le_left;nlinarith
  apply le_max_of_le_right;nlinarith

end
end A262954.LogMean

