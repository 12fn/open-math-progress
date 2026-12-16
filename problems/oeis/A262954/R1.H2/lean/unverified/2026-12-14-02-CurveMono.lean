import CurveDeriv

namespace A262954.LogMean
open Finset Sift DivSum Real
open scoped Classical
noncomputable section
variable {c n M R T U d a i b L H A X W q V k j m s h p r e Y Z g D x y P Q : ℕ}
variable {t u v : ℝ}

variable {f f₁ f₂ f₃ : AF}

variable {B N : ℕ}
open SplitSieve (point)
variable {S : Finset ℕ}

def profile (X A B Y : ℕ) (s : ℝ) :=
    curve (log X-s)-curve (log A-s)-curve (log B-s)+curve (log Y-s)

theorem Ladder.ord (w : Ladder X A B Y) :
    log Y≤log B ∧ log B≤log A ∧ log A≤log X := by
  have hy := w.pos
  have hb := hy.trans_le w.lo
  have ha := hb.trans_le w.mid
  exact ⟨log_le_log (by positivity) (Nat.cast_le.mpr w.lo),
    log_le_log (by positivity) (Nat.cast_le.mpr w.mid),
    log_le_log (by positivity) (Nat.cast_le.mpr w.hi)⟩

theorem Ladder.profile_anti (w : Ladder X A B Y) : Antitone (profile X A B Y) := by
  have hh (s : ℝ) := (((shifted_deriv (log X) s).sub (shifted_deriv (log A) s)).sub
    (shifted_deriv (log B) s)).add (shifted_deriv (log Y) s)
  unfold profile
  apply antitone_of_deriv_nonpos (fun s => (hh s).differentiableAt)
  intro s
  rw [(hh s).deriv]
  have ⟨h₁,h₂,h₃⟩ := w.ord
  have he := w.logs
  simp only [max_def]
  split_ifs <;> linarith

theorem Ladder.antitone (w : Ladder X A B Y) (hd : 0<d) (he : d≤e) :
    bend X A B Y e ≤ bend X A B Y d :=
  w.profile_anti (log_le_log (by positivity) (Nat.cast_le.mpr he))

theorem Ladder.flat (w : Ladder X A B Y) (hd : 0<d) (he : d≤Y) :
    bend X A B Y d=incline X A B := by
  have hb := he.trans w.lo
  have ha := hb.trans w.mid
  have hx := ha.trans w.hi
  rw [bend,ramp,ramp,ramp,ramp,rise_exact hd hx,rise_exact hd ha,rise_exact hd hb,rise_exact hd he]
  exact w.square d

theorem std_incline (ht : 0<T) (hz : 0<Z) :
    incline (T*Z^40) (T*Z^32) (T*Z^8) = 128*(log Z)^2 := by
  simp only [incline,Nat.cast_mul,Nat.cast_pow,log_mul (by positivity : (T:ℝ)≠0)
    (by positivity : (Z:ℝ)^40≠0),log_mul (by positivity : (T:ℝ)≠0)
    (by positivity : (Z:ℝ)^32≠0),log_mul (by positivity : (T:ℝ)≠0)
    (by positivity : (Z:ℝ)^8≠0),log_pow]
  push_cast;ring

end
end A262954.LogMean

