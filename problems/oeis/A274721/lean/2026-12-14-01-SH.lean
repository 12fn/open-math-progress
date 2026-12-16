import SG
namespace OMA.A274721.Interpolation.Prefix
noncomputable section
open Polynomial
variable {n l k D s d : ℕ} {c : GaussianInt}

open OMA.A274721.Interpolation.Shifted (charge)
open OMA.A274721.Interpolation.Layers (divisor minor_lower)
variable {r : ℕ}

def cost (s r l k D : ℕ) : ℝ :=
  (17:ℝ)^charge l r (D+2) * (divisor s l k (D+4):ℝ) *
    (Real.sqrt 17 ^ s)^(D+2)

theorem necessary (e : Exception n) (eq : s+r=n)
    (hls : l ≤ s) (hk : 0 < k) (hd : 0 < D) (he : 2*k+D+2=2*l) :
    ∃ f : Col l ↪ Row k (D+4), Set.range (keep k D) ⊆ Set.range f ∧
      cost s r l k D ≤ Shifted.bound s n f := by
  obtain ⟨c,h⟩ := (criterion e.1).mp e
  have ht : J^s*(J^r*c) = J^n*c := by rw [← mul_assoc,← pow_add,eq]
  have hi : (J^s*(J^r*c)).im = -1 := by rw [ht]; exact h.1
  have hn : ‖ι (J^s*(J^r*c))‖ ≤ (5:ℝ)^n := by rw [ht]; exact length_bound h e.1
  have ne : J^r*c ≠ 0 := by intro he; simp [he] at hi
  obtain ⟨f,hs,hf⟩ := nonzero_minor ne hk hd hls he
  refine ⟨f,hs,le_trans ?_ (Shifted.minor_upper f hi hn)⟩
  rw [cost,← selected_card hs he]
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  exact minor_lower s r c f hf

end
end OMA.A274721.Interpolation.Prefix
