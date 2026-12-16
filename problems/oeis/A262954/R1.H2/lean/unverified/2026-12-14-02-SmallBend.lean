import CleanHits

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

open Taper (Choice)
open MainWeight (root)

theorem ramp_cost (ha : 0<A) (hh : A≤X) (hd : 0<d) :
    |ramp A d|≤(log X)^2/4 := by
  have hx := ha.trans_le hh
  have hu : rise A d≤log X := max_le
    ((sub_le_self _ (log_nonneg (by exact_mod_cast hd))).trans
      (log_le_log (by positivity) (Nat.cast_le.mpr hh))) (log_nonneg (by exact_mod_cast hx))
  rw [ramp,abs_of_nonneg (by positivity)]
  exact div_le_div_of_nonneg_right (pow_le_pow_left₀ (le_max_right ..) hu _) (by norm_num)

theorem Ladder.cost (w : Ladder X A B Y) (hd : 0<d) :
    |bend X A B Y d| ≤ (log X)^2 := by
  have hb := w.pos.trans_le w.lo
  have ha := hb.trans_le w.mid
  have hx := ha.trans_le w.hi
  rw [bend,abs_le]
  constructor <;> linarith only [abs_le.mp (ramp_cost hx le_rfl hd),
    abs_le.mp (ramp_cost ha w.hi hd),abs_le.mp (ramp_cost hb (w.mid.trans w.hi) hd),
    abs_le.mp (ramp_cost w.pos (w.lo.trans (w.mid.trans w.hi)) hd)]

theorem all_roots (hc : d.Coprime (8*n+1)) :
    (blocked n d).card ≤ d.divisors.card^2 := by
  by_cases ho : d%2=1
  · exact Window.clean_roots ho hc
  rw [Window.blocked_even ho,card_empty]
  exact Nat.zero_le _

def brick (n b L X A B Y d : ℕ) :=
    signOdd d*bend X A B Y d*driftAt n b L d

theorem brick_cost (e : Choice n Z k) (w : Ladder X A B Y) (hx : X≤8*n+1)
    (hd : d∈Icc 1 X) (hc : d.Coprime (8*n+1)) (b L : ℕ) :
    |brick n b L X A B Y d| ≤ 2*(Z:ℝ)^5 := by
  obtain ⟨hd₀,hd₁⟩ := mem_Icc.mp hd
  have hv : (log X)^2 ≤ (Z:ℝ)^2 := pow_le_pow_left₀
    (log_nonneg (by exact_mod_cast (hd₀.trans hd₁ : 1≤X)))
    ((log_le_log (by exact_mod_cast (hd₀.trans hd₁ : 0<X)) (Nat.cast_le.mpr hx)).trans
      (choice_log e)) _
  have hh : ((blocked n d).card:ℝ) ≤ (Z:ℝ)^2 := by
    exact_mod_cast (all_roots hc).trans (Nat.pow_le_pow_left (e.divisors d (hd₁.trans hx)) 2)
  have ht : ((8*n+1).divisors.card:ℝ) ≤ Z := by exact_mod_cast e.divisors _ le_rfl
  rw [brick,abs_mul,abs_mul]
  apply le_trans (mul_le_mul (mul_le_mul (sign_unit d) ((w.cost hd₀).trans hv)
    (abs_nonneg _) (by norm_num)) (drift_bound hc b L) (abs_nonneg _) (by positivity))
  apply le_trans (mul_le_mul_of_nonneg_left (mul_le_mul
    (mul_le_mul_of_nonneg_left ht (by norm_num : (0:ℝ)≤2)) hh (by positivity)
    (by positivity)) (by positivity))
  exact le_of_eq (by ring)

end
end A262954.LogMean

