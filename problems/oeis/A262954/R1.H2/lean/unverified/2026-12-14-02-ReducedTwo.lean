import Through
namespace A262954

theorem reduce100 :
    (∀ n : ℕ, 3000<n → GoalAt n) ↔ ∀ n : ℕ, 100000000<n → GoalAt n := by
  refine ⟨fun h n hn => h n (by omega),fun h n hn => ?_⟩
  rcases le_or_gt n 100000000 with hl|hl
  · exact Pack.million100 (by omega) hl
  exact h n hl

end A262954

namespace A262954.Window
open Finset Sift DivSum LogBound Local
open Arc (char2 kernelL series series_pos series_abs series_diff)
open Wide (shallow)
open Spectrum (bits)
open scoped Classical
noncomputable section
variable {c n M R T U d a i b L H A X W q V k j m s h p r e Y Z g D x y P Q : ℕ} {u v t z ε δ : ℝ}
open Wide (height grid transition start)
open Majority (spanT)
variable {w B N : ℕ}
open Typical (tilt drift tilt_le tilt_eq)
variable {l t₀ r₀ K F : ℕ} {S : Finset ℕ}
open Arc (trace segment cut)
open Mesh (har har_pow har_mono meet)
variable {E C J : ℕ}
open OMA.S_oeis_a262954 (a)

def joint (n w : ℕ) :=
  n ∈ flaggedAll (bits n) w ∨
    (burst n (64*w) (scaleUp w) ∧ n ∈ strong (bits n) w)

theorem joint_of (g : LargeAt n w) (hw : rankBits n=w) (ha : Remaining.admissible n)
    (hf : ¬GoalAt n) : joint n w := by
  have hn : n<2^bits n := by have := Majority.precision n;omega
  by_cases h : n ∈ flaggedAll (bits n) w
  · exact .inl h
  have hc := calm_outside g.wide g.linear g.high hn h
  exact .inr ⟨(drift_test g.big hf ha g.readyHalf).resolve_left (not_not.mpr hc),
    mem_filter.mpr ⟨mem_range.mpr hn,force_long g hw hf (Wide.shallow_of g.big hf ha) hc⟩⟩

def candidate (n : ℕ) :=
  Remaining.admissible n ∧ Wide.critical n ∧ shallow n (2*spanT n) ∧ stressed n ∧
    (64≤rankBits n → joint n (rankBits n))

theorem candidate_of (hn : 40000000<n) (hf : ¬GoalAt n) (ha : Remaining.admissible n) :
    candidate n :=
  ⟨ha,Wide.critical_of hn hf,Wide.shallow_of hn hf ha,fun _ _ _ _ _ _ _ => drift_test hn hf ha,
    fun hw => joint_of (make_large hw) rfl ha hf⟩

theorem reduced :
    (∀ n : ℕ, 3000<n → GoalAt n) ↔ ∀ n : ℕ, 100000000<n → candidate n →
      ¬(Twist.emptyCase n ∨ Twist.loneCase n) := by
  rw [Twist.equivalent]
  refine ⟨fun h n hn hc => h n (by omega) hc.1,fun h n hn ha ht => ?_⟩
  have hf := (Twist.failure_iff (by omega)).mpr ht
  rcases le_or_gt n 100000000 with he|he
  · exact hf (Pack.million100 (by omega) he)
  exact h n he (candidate_of hn hf ha) ht

end
end A262954.Window
