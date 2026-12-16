import PrH2
namespace OMA.A274721.Interpolation.PrimeFactor
noncomputable section
open Polynomial
variable {p n l k D e r h : ℕ}

def Improved (n l k D : ℕ) : Prop :=
  0 < l ∧ l ≤ n ∧ 0 < k ∧ 0 < D ∧ 2*l+2 ≤ 2*k+D ∧
    ∀ f : Col l ↪ Row k D, bound n f < (17:ℝ)^fee (selected f).card *
      (factor n l k D:ℝ) * (Real.sqrt 17 ^ n)^(selected f).card

theorem no_exception (hn : 1 < n) (hg : Improved n l k D) : ¬ Exception n := by
  intro e
  obtain ⟨c,hc⟩ := (criterion hn).mp e
  obtain ⟨hl,hln,hk,hd,hcount,h⟩ := hg
  have ne : c ≠ 0 := by
    intro hz
    have := hc.1
    simp [hz] at this
  obtain ⟨f,hf⟩ := minor_exists _ (mat_inj ne hl hln hk hd hcount)
  exact (h f).not_ge ((mul_le_mul_of_nonneg_right (lower n c f hf)
    (by positivity)).trans (minor_upper f hc hn))

open OMA.S_oeis_a274721

theorem from_improved (cover : ∀ n : ℕ, 105000000 < n → ∃ l k D, Improved n l k D) :
    ∀ n : ℕ, 1 < n → a n = A034939 n ∨ a n = 5^n - A034939 n := by
  intro n hn
  by_contra h
  have e : Exception n := ⟨hn,h⟩
  obtain ⟨l,k,D,p⟩ := cover n (exception_large e)
  exact no_exception hn p e

end
end OMA.A274721.Interpolation.PrimeFactor
