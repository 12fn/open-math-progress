import BetaLimit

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

theorem beta_next (j : ℕ) :
    (4*j+6:ℝ)*betaMass q (j+1) (j+1) = (j+1:ℝ)*betaMass q j j := by
  unfold betaMass
  rw [show j+1+(j+1)=j+j+1+1 by omega,Nat.factorial_succ (j+j+1+1),
    Nat.factorial_succ (j+j+1),Nat.factorial_succ j]
  push_cast
  field_simp
  <;> ring

theorem beta_gap (hu : u<1/4) :
    ∃ j, 0<betaMass q (j+1) (j+1) - u*betaMass q j j := by
  obtain ⟨j,hj⟩ := exists_nat_gt (1/(1-4*u))
  have ha := (div_lt_iff₀ (by linarith : 0<1-4*u)).mp hj
  have hh : 0<(j+1:ℝ)-(4*j+6)*u := by linarith
  refine ⟨j,?_⟩
  apply pos_of_mul_pos_right _ (by positivity : 0≤(4*j+6:ℝ))
  rw [mul_sub,beta_next]
  linarith only [mul_pos hh (beta_pos (q:=q) j j)]

def trial (a₀ : ZMod q) (u : ℝ) (j : ℕ) (t : ℝ) (n : ℕ) :=
    bead a₀ (j+1) (j+1) t n - u*bead a₀ j j t n

theorem trial_sum (a₀ : ZMod q) (ht : 0<t) (u : ℝ) (j : ℕ) :
    Summable (trial a₀ u j t) :=
  (bead_sum a₀ ht _ _).sub ((bead_sum a₀ ht _ _).mul_left u)

theorem trial_lim (ha : IsUnit a₀) (u : ℝ) (j : ℕ) :
    Tendsto (fun t => t*∑' n,trial a₀ u j t n) (𝓝[>] 0)
      (𝓝 (betaMass q (j+1) (j+1)-u*betaMass q j j)) := by
  apply ((bead_lim ha _ _).sub ((bead_lim ha _ _).const_mul u)).congr'
  filter_upwards [self_mem_nhdsWithin] with t ht
  change 0<t at ht
  unfold trial
  rw [(bead_sum a₀ ht _ _).tsum_sub ((bead_sum a₀ ht _ _).mul_left u),
    tsum_mul_left,mul_sub,mul_left_comm t u]

theorem trial_floor (ha : IsUnit a₀) (hu : u<1/4) :
    ∃ (j : ℕ) (v : ℝ), 0<v ∧ ∀ᶠ t : ℝ in 𝓝[>] 0, v≤t*∑' n,trial a₀ u j t n := by
  obtain ⟨j,hj⟩ := beta_gap (q:=q) hu
  obtain ⟨v,hv,hl⟩ := exists_between hj
  refine ⟨j,v,hv,?_⟩
  exact (trial_lim ha u j).eventually (le_mem_nhds hl)

end
end A262954.LogMean

