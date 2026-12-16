import RI
namespace OMA.A274721.Interpolation.Layers
noncomputable section
open Polynomial OMA.A274721.Interpolation.PrimeFactor
variable {n p l k D r t e h : ℕ}

open OMA.A274721.Interpolation.Shifted (charge)
variable {s : ℕ}
def cost (s r : ℕ) (f : Col l ↪ Row k D) : ℝ :=
  (17:ℝ)^charge l r (selected f).card * (divisor s l k D:ℝ) *
    (Real.sqrt 17 ^ s)^(selected f).card

theorem necessary (e : Exception n) (eq : s+r=n)
    (hl : 0 < l) (hls : l ≤ s) (hk : 0 < k) (hd : 0 < D) (hc : 2*l+2 ≤ 2*k+D) :
    ∃ f : Col l ↪ Row k D, cost s r f ≤ Shifted.bound s n f := by
  obtain ⟨c,h⟩ := (criterion e.1).mp e
  have ht : J^s*(J^r*c) = J^n*c := by rw [← mul_assoc,← pow_add,eq]
  have hi : (J^s*(J^r*c)).im = -1 := by rw [ht]; exact h.1
  have hn : ‖ι (J^s*(J^r*c))‖ ≤ (5:ℝ)^n := by rw [ht]; exact length_bound h e.1
  have ne : J^r*c ≠ 0 := by intro he; simp [he] at hi
  obtain ⟨f,hf⟩ := minor_exists _ (mat_inj ne hl hls hk hd hc)
  refine ⟨f,le_trans ?_ (Shifted.minor_upper f hi hn)⟩
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  exact minor_lower s r c f hf

def Sufficient (n s r l k D : ℕ) : Prop :=
  s+r=n ∧ 0 < l ∧ l ≤ s ∧ 0 < k ∧ 0 < D ∧ 2*l+2 ≤ 2*k+D ∧
    ∀ f : Col l ↪ Row k D, Shifted.bound s n f < cost s r f

open OMA.S_oeis_a274721

theorem from_layers (cover : ∀ n : ℕ, 105000000 < n → ∃ s r l k D, Sufficient n s r l k D) :
    ∀ n : ℕ, 1 < n → a n = A034939 n ∨ a n = 5^n - A034939 n := by
  intro n hn
  by_contra bad
  have e : Exception n := ⟨hn,bad⟩
  obtain ⟨s,r,l,k,D,eq,hl,hls,hk,hd,hc,h⟩ := cover n (exception_large e)
  obtain ⟨f,hf⟩ := necessary e eq hl hls hk hd hc
  exact (h f).not_ge hf

end
end OMA.A274721.Interpolation.Layers
