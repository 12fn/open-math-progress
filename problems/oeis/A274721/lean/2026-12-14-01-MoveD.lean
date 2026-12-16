import MoveB
import MoveC
namespace OMA.A274721.Interpolation.Shifted
noncomputable section
open Polynomial PrimeFactor
variable {n l k D s r : ℕ}

def cost (s r : ℕ) (f : Col l ↪ Row k D) : ℝ :=
  (17:ℝ)^charge l r (selected f).card * (productLB s l k D:ℝ) *
    (Real.sqrt 17 ^ s)^(selected f).card

theorem necessary (e : Exception n) (eq : s+r=n)
    (hl : 0 < l) (hls : l ≤ s) (hk : 0 < k) (hd : 0 < D) (hc : 2*l+2 ≤ 2*k+D) :
    ∃ f : Col l ↪ Row k D, cost s r f ≤ bound s n f := by
  obtain ⟨c,h⟩ := (criterion e.1).mp e
  have ht : J^s*(J^r*c) = J^n*c := by rw [← mul_assoc,← pow_add,eq]
  have hi : (J^s*(J^r*c)).im = -1 := by rw [ht]; exact h.1
  have hn : ‖ι (J^s*(J^r*c))‖ ≤ (5:ℝ)^n := by rw [ht]; exact length_bound h e.1
  have ne : J^r*c ≠ 0 := by intro he; simp [he] at hi
  obtain ⟨f,hf⟩ := minor_exists _ (mat_inj ne hl hls hk hd hc)
  refine ⟨f,le_trans ?_ (minor_upper f hi hn)⟩
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  apply le_trans _ (lower s r c f hf)
  exact mul_le_mul_of_nonneg_left (by exact_mod_cast product_le s l k D) (by positivity)

def Sufficient (n s r l k D : ℕ) : Prop :=
  s+r=n ∧ 0 < l ∧ l ≤ s ∧ 0 < k ∧ 0 < D ∧ 2*l+2 ≤ 2*k+D ∧
    ∀ f : Col l ↪ Row k D, bound s n f < cost s r f

open OMA.S_oeis_a274721

theorem from_shift (cover : ∀ n : ℕ, 105000000 < n → ∃ s r l k D, Sufficient n s r l k D) :
    ∀ n : ℕ, 1 < n → a n = A034939 n ∨ a n = 5^n - A034939 n := by
  intro n hn
  by_contra bad
  have e : Exception n := ⟨hn,bad⟩
  obtain ⟨s,r,l,k,D,eq,hl,hls,hk,hd,hc,h⟩ := cover n (exception_large e)
  obtain ⟨f,hf⟩ := necessary e eq hl hls hk hd hc
  exact (h f).not_ge hf

end
end OMA.A274721.Interpolation.Shifted
