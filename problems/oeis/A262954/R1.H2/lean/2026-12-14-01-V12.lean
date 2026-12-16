import V11
open OMA.S_oeis_a262954
namespace A262954.Shorten
open Finset Sift SplitSieve Linear
open RedLog (pool mem_pool rate)
open Moments (seen)
open scoped Classical
noncomputable section
variable {n H i j p q k m r a b X Y Z M N U V d s t L : ℕ} {S T : Finset ℕ}
variable {A K R : ℕ} {v w u z : ℝ}
open RootMoment (Grid drift bias coef coef_pos variance entry major var_nn)

def available (n r : ℕ) := (primes (r^3)).filter (Simple n)

def plentiful (A n r : ℕ) :=
  (r:ℝ)^3 ≤ 1000*(A:ℝ)^3 * Real.log r * (available n r).card

structure Scale (A t : ℕ) : Prop where
  big : 100 ≤ A
  ample : C+20 ≤ Real.log A
  le : A ≤ t

theorem Scale.pos (h : Scale A t) : 0 < A := by have := h.big; omega

theorem Scale.tp (h : Scale A t) : 0 < t := h.pos.trans_le h.le

theorem Scale.lo (h : Scale A t) : 50 ≤ Real.log A := by linarith only [h.ample,C_ge]

theorem Scale.order (h : Scale A t) : Real.log A ≤ Real.log t :=
  Real.log_le_log (by exact_mod_cast h.pos) (by exact_mod_cast h.le)

theorem Scale.log (h : Scale A t) : 0 < Real.log t := by linarith only [h.lo,h.order]

theorem Scale.roof (h : Scale A t) : Real.log (↑(A*t:ℕ):ℝ) = Real.log A + Real.log t := by
  rw [Nat.cast_mul, Real.log_mul (Nat.cast_ne_zero.mpr h.pos.ne') (Nat.cast_ne_zero.mpr h.tp.ne')]

theorem Scale.bound (h : Scale A t) : t^3 ≤ (A*t)^3 :=
  Nat.pow_le_pow_left (Nat.le_mul_of_pos_left _ h.pos) _

def sector (A t : ℕ) := pool (t^3) ((A*t)^3)

theorem Scale.prices (h : Scale A t) :
    60 ≤ ∑ p ∈ sector A t, g p * Real.log p ∧
    ∑ p ∈ sector A t, g p * Real.log p ≤ 5*Real.log A := by
  have hp := h.pos
  have ht := h.tp
  have h₁ := Q_bounds (by positivity : 0 < t^3)
  have h₂ := Q_bounds (by positivity : 0 < (A*t)^3)
  rw [sector,Uniform.pool_sdiff,sum_sdiff_eq_sub (primes_mono h.bound)]
  rw [Nat.cast_pow,Real.log_pow,Nat.cast_ofNat] at h₁
  rw [Nat.cast_pow,Real.log_pow,Nat.cast_ofNat,h.roof] at h₂
  change 60 ≤ Q _ - Q _ ∧ Q _ - Q _ ≤ _
  constructor <;> linarith only [h₁,h₂,h.ample,h.lo]

theorem Scale.range (h : Scale A t) (hp : p ∈ sector A t) :
    3*Real.log t ≤ Real.log p ∧ Real.log p ≤ 6*Real.log t := by
  obtain ⟨hp,_,hu,hl⟩ := mem_pool.mp hp
  have ht := h.tp
  have h₁ := Real.log_le_log (by positivity : (0:ℝ)<↑(t^3:ℕ)) (by exact_mod_cast hl.le : _ ≤ (p:ℝ))
  have h₂ := Real.log_le_log (by exact_mod_cast hp.pos : (0:ℝ)<p)
    (by exact_mod_cast hu : (p:ℝ) ≤ ↑((A*t)^3:ℕ))
  rw [Nat.cast_pow,Real.log_pow,Nat.cast_ofNat] at h₁
  rw [Nat.cast_pow,Real.log_pow,Nat.cast_ofNat,h.roof] at h₂
  exact ⟨h₁,by linarith only [h₂,h.order]⟩

theorem Scale.weight (h : Scale A t) :
    5 ≤ Real.log t * ∑ p ∈ sector A t, 1/(p:ℝ) ∧
    Real.log t * ∑ p ∈ sector A t, 1/(p:ℝ) ≤ 5*Real.log A := by
  have hm (p : ℕ) (hp : p ∈ sector A t) :
      Real.log t * (1/(p:ℝ)) ≤ g p * Real.log p ∧
        g p * Real.log p ≤ 12 * (Real.log t * (1/(p:ℝ))) := by
    have hp' : 0 < (p:ℝ) := by exact_mod_cast (mem_pool.mp hp).1.pos
    unfold g
    constructor <;> field_simp <;> linarith only [(h.range hp).1,(h.range hp).2,h.log]
  rw [mul_sum]
  have h₁ := sum_le_sum (s:=sector A t) (fun p hp => (hm _ hp).2)
  rw [← mul_sum] at h₁
  exact ⟨by linarith only [h₁,h.prices.1],(sum_le_sum fun _ hp => (hm _ hp).1).trans h.prices.2⟩

end
end A262954.Shorten
