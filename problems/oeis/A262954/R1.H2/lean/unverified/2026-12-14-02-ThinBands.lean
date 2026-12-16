import StackPressure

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

open SplitSieve (primes mem_primes primes_mono g)
open RedLog (pool mem_pool)
open RootMoment (drift bias)

variable {K C E F : ℕ}

def scarce (n Z k : ℕ) :=
    ∀ i j u, Layers n Z (2*k+25) i j u → 2*k-7≤ i → j≤2*k → u< minimumRate Z k

theorem thin_of_quiet (e : Choice n Z k) (h : Season Z k) (hf : ¬GoalAt n)
    (hd : ¬disturbance n Z k) :
    scarce n Z k ∧ fuel n (fixed Z k)< minimumRate Z k := by
  have hc : ¬channel n Z k (minimumRate Z k) := fun c => hd (c.disturb e h hf)
  have hh (u : ℝ) (c : channel n Z k u) : u< minimumRate Z k :=
    lt_of_not_ge fun hv => hc ((mul_le_mul_of_nonneg_right hv (reserve_nn n _)).trans c)
  exact ⟨fun _ _ _ h₁ h₂ h₃ => hh _ (h₁.middle e h.index h₂ h₃),
    hh _ ((fixed_spec e h.index).bulk_lower n)⟩

theorem scarce.single (h : scarce n Z k) (ha : 0<a) (hi : 2*k-7≤a*r) (hj : b*r≤2*k) :
    (fuel n (cloud Z a b)/(4*(↑(2*k+25:ℕ):ℝ)))^r < minimumRate Z k :=
  h _ _ _ (Layers.repeat ha (by omega) n Z) hi hj

theorem scarce.pair (h : scarce n Z k) (ha : 0<a) (hc : 0<c)
    (hi : 2*k-7≤a+c) (hj : b+d≤2*k) :
    (fuel n (cloud Z a b)/(4*(↑(2*k+25:ℕ):ℝ))) *
     (fuel n (cloud Z c d)/(4*(↑(2*k+25:ℕ):ℝ))) < minimumRate Z k := by
  have hh := h (a+(c+0)) (b+(d+0)) _
    ((Layers.nil.extend hc (by omega)).extend ha (by omega)) (by omega) (by omega)
  simpa only [mul_one] using hh

theorem quiet_abnormal (e : Choice n Z k) (h : Season Z k) (hf : ¬GoalAt n)
    (hd : ¬disturbance n Z k) (hs : 2*k*(160*12^(2*k+9)+1:ℝ)≤log Z) :
    n∈exceptions Z k := by
  have hc := (thin_of_quiet e h hf hd).2
  have hk : 0<k := by have := h.index;omega
  have hp : 0<log Z := by linarith only [h.log_pos]
  have ht : minimumRate Z k ≤ 1/(2*(k:ℝ)) := by
    rw [minimumRate,div_le_div_iff₀ hp (by positivity)]
    linarith only [hs]
  apply exceptions_mem e
  exact by_contra fun hn => (hc.trans_le ht).not_ge (h.fuel e.pos hn)

theorem forced_bands (e : Choice n Z k) (h : Season Z k) (hf : ¬GoalAt n)
    (hs : 2*k*(160*12^(2*k+9)+1:ℝ)≤log Z) :
    disturbance n Z k ∨ (n∈exceptions Z k ∧ scarce n Z k ∧
      fuel n (fixed Z k)< minimumRate Z k) := by
  by_cases hd : disturbance n Z k
  · exact .inl hd
  exact .inr ⟨quiet_abnormal e h hf hd hs,thin_of_quiet e h hf hd⟩

end
end A262954.LogMean

