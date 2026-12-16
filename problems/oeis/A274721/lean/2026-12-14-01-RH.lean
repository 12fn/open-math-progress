import RG
namespace OMA.A274721.Interpolation.Layers
noncomputable section
open Polynomial OMA.A274721.Interpolation.PrimeFactor
variable {n p l k D r t e h : ℕ}

def value (n l p k D r t : ℕ) :=
  excess (fun i : Col l => exponent n i % p) (2*r+t) - (2*(k-p*r)+(D-p*t))

theorem value_dvd (hp : p.Prime) (r t n : ℕ) (c : GaussianInt) (f : Col l ↪ Row k D) :
    (p:GaussianInt)^value n l p k D r t ∣ ((mat n l k D c).submatrix f id).det := by
  obtain ⟨s,h⟩ := excess_eq (fun i : Col l => exponent n i % p) (2*r+t)
  rw [value,← h,Nat.sub_sub]
  exact surplus_dvd hp r t n c f s

abbrev Cut (k D : ℕ) := Fin (k+2) × Fin (D+2)

def best (n l p k D : ℕ) :=
  (Finset.univ : Finset (Cut k D)).sup fun j => value n l p k D j.1 j.2

theorem best_dvd (hp : p.Prime) (n : ℕ) (c : GaussianInt) (f : Col l ↪ Row k D) :
    (p:GaussianInt)^best n l p k D ∣ ((mat n l k D c).submatrix f id).det := by
  obtain ⟨u,_,hu⟩ := Finset.exists_mem_eq_sup
    (Finset.univ : Finset (Cut k D)) Finset.univ_nonempty (fun j => value n l p k D j.1 j.2)
  rw [best,hu]
  exact value_dvd hp _ _ _ _ _

theorem best_lower (hr : r ≤ k+1) (ht : t ≤ D+1) (n l p : ℕ) :
    value n l p k D r t ≤ best n l p k D := by
  let z : Cut k D := (⟨r,by omega⟩,⟨t,by omega⟩)
  exact Finset.le_sup (f := fun j : Cut k D => value n l p k D j.1 j.2) (Finset.mem_univ z)

theorem gain_eq (n l p : ℕ) :
    gain n l p = excess (fun i : Col l => exponent n i % p) 3 := by
  unfold gain
  apply le_antisymm
  · apply Finset.sup_le
    intro s _
    exact excess_bound _ _ s
  · obtain ⟨s,hs⟩ := excess_eq (fun i : Col l => exponent n i % p) 3
    rw [← hs]
    exact Finset.le_sup (f:=loss n p) (Finset.mem_univ s)

theorem basic (n l p k D : ℕ) :
    min p (l-p-distN n (2*p)) - (2*(k-p)+(D-p)) ≤ best n l p k D := by
  have h := gain_lower n l p
  rw [gain_eq] at h
  apply le_trans _ (best_lower (r:=1) (t:=1) (by omega) (by omega) n l p)
  simp only [value,mul_one]
  exact Nat.sub_le_sub_right h _

end
end OMA.A274721.Interpolation.Layers
