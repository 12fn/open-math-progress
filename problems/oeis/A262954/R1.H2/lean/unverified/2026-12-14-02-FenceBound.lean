import BetaSupport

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

variable {c₀ : ℝ}

theorem core_pow (hz : 1<Z) (k : ℕ) (c₀ : ℝ) :
    core (c₀/log Z) (Z^k)=exp (-c₀*k) := by
  have hp := log_pos (show (1:ℝ)<Z by exact_mod_cast hz)
  rw [core,Nat.cast_pow,log_pow]
  congr 1
  field_simp

theorem core_anti (ht : 0<t) (hn : 0<n) (hm : n≤ m) :
    core t m ≤ core t n := exp_le_exp.mpr (mul_le_mul_of_nonpos_left
      (log_le_log (by positivity) (Nat.cast_le.mpr hm)) (neg_nonpos.mpr ht.le))

theorem Fence.outside (f : Fence L H c₀ u) (hz : 1<Z) (a₀ : ZMod q) (j : ℕ)
    (hn : n∉Ioc (Z^L) (Z^H)) :
    trial a₀ u j (c₀/log Z) n ≤ 0 := by
  have hp := log_pos (show (1:ℝ)<Z by exact_mod_cast hz)
  have ht := div_pos f.pos hp
  rw [trial_factor]
  apply mul_nonpos_of_nonneg_of_nonpos (bead_bounds a₀ ht n j).1
  apply sub_nonpos.mpr
  apply f.limit
  rw [← core_pow hz H,← core_pow hz L]
  rw [mem_Ioc] at hn
  rcases Nat.eq_zero_or_pos n with h|h
  · right
    rw [h]
    simpa [core] using (core_range ht (Z^L)).2
  rcases le_or_gt n (Z^L) with h'|h'
  · exact .inr (core_anti ht h h')
  exact .inl (core_anti ht (by positivity) (by omega))

def apTotal (a₀ : ZMod q) (Z L H : ℕ) :=
    ∑ n∈Ioc (Z^L) (Z^H), residueClass a₀ n/n

theorem Fence.total (f : Fence L H c₀ u) (hz : 1<Z) (a₀ : ZMod q) (j : ℕ) :
    ∑' n, trial a₀ u j (c₀/log Z) n ≤ apTotal a₀ Z L H := by
  have hp := log_pos (show (1:ℝ)<Z by exact_mod_cast hz)
  have ht := div_pos f.pos hp
  have hh := (trial_sum a₀ ht u j).neg.sum_le_tsum (Ioc (Z^L) (Z^H))
    (fun _ hn => neg_nonneg.mpr (f.outside hz a₀ j hn))
  simp only [Pi.neg_apply,sum_neg_distrib,tsum_neg,neg_le_neg_iff] at hh
  exact hh.trans (sum_le_sum fun n _ => trial_le a₀ f.low ht n j)

end
end A262954.LogMean

