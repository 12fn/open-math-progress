import DyadicLimit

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

def anomaly (n Z k b : ℕ) (u : ℝ) :=
    cascade n b (Z^(k+1)) (Z^(k-6)) (origin n Z*Z^40) (threshold k Z u)

theorem pressureAt.anomaly (e : Choice n Z k) (h : Season Z k)
    (hu : 0<u) (hf : pressureAt n Z k b u) : LogMean.anomaly n Z k b u := by
  obtain ⟨s,hs,hx,hp⟩ := hf
  have hk := h.index
  have hz := e.pos
  have hl : 0<log Z := by linarith only [h.log_pos]
  have hd := (origin_gt e hk).le.trans hs
  have ht : 0<Z^(k-6) := by positivity
  have hv := volume_pos k
  have h₁ := clean_pos e hk b
  have h₂ := reserve_one (pow_pos hz 16) n
  have h₃ := lt_of_lt_of_le (by norm_num : (0:ℝ)<1) h₂
  have hh : 0≤threshold k Z u := by unfold threshold;positivity
  by_contra hf
  have he := (cascade_bound hh hf ht hd hx.le).trans
    (mul_le_mul_of_nonneg_left (bin_total e h ((ht.trans_le hd).trans hx) (origin_cap e))
      (mul_nonneg hh h₁.le))
  rw [threshold_prod hl] at he
  have hc : 0<cleanCount n b (Z^(k+1))*reserve n (Z^16)*u/(256*log Z) := by positivity
  rw [show ∀ x : ℝ, x/(128*log Z)=2*(x/(256*log Z)) from fun x => by ring] at hp
  linarith only [hc,hp,he]

theorem slump.pressure (h : slump n Z k b) : pressureAt n Z k b (1/(2*k)) := by
  obtain ⟨s,hs,hx,h⟩ := h
  exact ⟨s,hs,hx,h.trans_eq (by ring)⟩

theorem anomaly_test (h : Season Z k) (e : Choice n Z k) (hf : ¬GoalAt n) :
    n∈exceptions Z k ∨ anomaly n Z k 0 (1/(2*k)) ∨ anomaly n Z k (Z^(k+1)) (1/(2*k)) := by
  have hk := h.index
  have hp : 0<k := by omega
  have hu : 0 < (1:ℝ)/(2*k) := by positivity
  rcases plain_test h e hf with ha|ha|ha
  · exact .inl (exceptions_mem e ha)
  · exact .inr (.inl (ha.pressure.anomaly e h hu))
  exact .inr (.inr (ha.pressure.anomaly e h hu))

theorem class_anomaly (hm : m%8=1) (hk : 13≤k) :
    ∃ (u : ℝ) (N : ℕ), 0<u ∧ ∀ n≥N, ∀ r, 8*n+1=m*r^2 → ¬GoalAt n →
      ∃ Z, Choice n Z k ∧ Season Z k ∧
        (anomaly n Z k 0 u ∨ anomaly n Z k (Z^(k+1)) u) := by
  obtain ⟨u,N,hu,hh⟩ := class_test hm hk
  refine ⟨u,N,hu,?_⟩
  intro n hn r hr hf
  obtain ⟨Z,e,h,he⟩ := hh n hn r hr hf
  exact ⟨Z,e,h,he.imp (pressureAt.anomaly e h hu) (pressureAt.anomaly e h hu)⟩

end
end A262954.LogMean

