import W3
open OMA.S_oeis_a262954
namespace A262954.Weights
open Finset Sift SplitSieve Linear
open RedLog (pool mem_pool rate)
open Moments (seen)
open scoped Classical
noncomputable section
variable {n H i j p q k m r a b X Y Z M N : ℕ} {S T : Finset ℕ}
variable {x y z u v w t c W : ℝ}

structure Setup (Y Z N : ℕ) : Prop where
  pos : 0 < Z
  above : Z^100 ≤ N
  ready : ∀ m ≥ Z, Ready Y m

theorem Setup.large (g : Setup Y Z N) : Ready Y N :=
  g.ready N ((Nat.le_self_pow (by decide) _).trans g.above)

theorem Setup.log (g : Setup Y Z N) : 0 < Real.log N := by linarith [log_huge g.large.log]

theorem smaller (g : Setup Y Z N) (ht : 0 < t)
    (hl : 0.02*Real.log N ≤ Real.log t) (hu : Real.log t ≤ 1.01*Real.log N) :
    ∃ m ≤ N, Ready Y m ∧ Real.exp (1.007*Real.log m) ≤ t ∧
      Real.log t ≤ 1.01*Real.log (m+1:ℕ) := by
  let u := Real.exp (100 * Real.log t / 101)
  let m := ⌊u⌋₊
  have h₀ : Real.log u = 100 * Real.log t / 101 := Real.log_exp _
  have h₁ : (Z:ℝ) ≤ u := by
    rw [← Real.log_le_log_iff (by exact_mod_cast g.pos) (Real.exp_pos _),h₀]
    have h := Real.log_le_log (by have := g.pos;positivity : (0:ℝ) < ↑(Z^100:ℕ))
      (by exact_mod_cast g.above : _ ≤ (N:ℝ))
    rw [Nat.cast_pow, Real.log_pow, Nat.cast_ofNat] at h
    linarith [g.log]
  have hm : Z ≤ m := Nat.le_floor h₁
  have hr := g.ready m hm
  have hm' : (m:ℝ) ≤ u := Nat.floor_le (Real.exp_pos _).le
  have hm'' : (m:ℝ) ≤ N := by
    apply hm'.trans
    rw [← Real.log_le_log_iff (Real.exp_pos _) (by exact_mod_cast g.large.pos),h₀]
    linarith
  refine ⟨m,by exact_mod_cast hm'',hr,?_,?_⟩
  · rw [← Real.log_le_log_iff (Real.exp_pos _) ht,Real.log_exp]
    linarith [Real.log_le_log (by exact_mod_cast hr.pos) hm',g.log]
  · have h := Real.log_le_log (Real.exp_pos _) (Nat.lt_floor_add_one u).le
    rw [Nat.cast_add,Nat.cast_one]
    change Real.log u ≤ (Real.log ((m:ℝ)+1)) at h
    linarith

end
end A262954.Weights
