import R47
namespace A239428.Harmonic
open A239428.Translates
open Finset Filter

theorem rank_mono : Monotone rank :=
  fun _ _ h => Nat.succ_le_succ (Nat.log_mono_right h)

theorem rank_double {j : ℕ} (hj : 0 < j) : rank (2*j) ≤ 2*rank j := by
  unfold rank Triple.order
  rw [mul_comm 2 j,Nat.log_mul_base (by decide) hj.ne']
  omega

theorem condense (f : ℕ → ℝ) (hf : ∀ j, 0 < j → 0 < f j) (hm : Monotone f)
    (hs : Summable fun j : ℕ => 1/((j:ℝ)*f (rank j))) :
    Summable fun i : ℕ => 1/f i := by
  have h := (summable_condensed_iff_of_nonneg (f := fun j : ℕ => 1/((j:ℝ)*f (rank j)))
    (by intro j;have := hf (rank j) (rank_pos _); positivity) (by
      intro i j hi h
      have := hf (rank i) (rank_pos _)
      apply one_div_le_one_div_of_le (by positivity)
      exact mul_le_mul (Nat.cast_le.mpr h) (hm (rank_mono h)) this.le (by positivity))).mpr hs
  apply (summable_nat_add_iff 1).mp
  convert h using 1
  · rfl
  funext i
  rw [rank,Triple.order,Nat.log_pow (by decide),Nat.cast_pow,Nat.cast_ofNat]
  field_simp

theorem first : ¬Summable (fun j : ℕ => 1/((j:ℝ)*rank j)) := by
  intro h
  exact Real.not_summable_one_div_natCast (condense (fun i => i)
    (fun _ hi => by exact_mod_cast hi) (fun _ _ h => Nat.cast_le.mpr h) h)

noncomputable def term (j : ℕ) : ℝ := 1/((j:ℝ)*(rank j*↑(rank (rank j))))

theorem second : ¬Summable term := by
  intro h
  apply first
  exact condense (fun i => (i:ℝ)*rank i)
    (fun i hi => by have := rank_pos i; positivity)
    (fun i j h => mul_le_mul (Nat.cast_le.mpr h) (Nat.cast_le.mpr (rank_mono h))
      (by positivity) (by positivity)) h
end A239428.Harmonic
