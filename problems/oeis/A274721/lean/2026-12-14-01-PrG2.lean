import PrF2
namespace OMA.A274721.Interpolation.PrimeFactor
noncomputable section
open Polynomial
variable {p n l k D e r h : ℕ}

def loss (n p : ℕ) (s : Finset (Col l)) : ℕ :=
  s.card - (s.image fun i => exponent n i % p).card * Fintype.card (Fin 3)

def gain (n l p : ℕ) : ℕ := (Finset.univ : Finset (Finset (Col l))).sup (loss n p)

theorem minor_dvd_set (hp : p.Prime) (hk : k ≤ p) (hd : D ≤ p)
    (n : ℕ) (c : GaussianInt) (f : Col l ↪ Row k D) (s : Finset (Col l)) :
    (p:GaussianInt)^loss n p s ∣ ((mat n l k D c).submatrix f id).det := by
  choose a z ha using column (l:=l) hp hk hd n c
  apply det_residues _ s (fun i => exponent n i % p) (p:GaussianInt)
    (fun r t j => generators p k D r t (f j)) a (fun i j => z i (f j))
  intro i
  funext j
  simp only [Matrix.transpose_apply,Matrix.submatrix_apply,id_eq,Pi.add_apply,Pi.smul_apply,
    smul_eq_mul,Finset.sum_apply]
  exact ha i (f j)

theorem minor_dvd (hp : p.Prime) (hk : k ≤ p) (hd : D ≤ p)
    (n : ℕ) (c : GaussianInt) (f : Col l ↪ Row k D) :
    (p:GaussianInt)^gain n l p ∣ ((mat n l k D c).submatrix f id).det := by
  obtain ⟨s,_,hs⟩ := Finset.exists_mem_eq_sup
    (Finset.univ : Finset (Finset (Col l))) Finset.univ_nonempty (loss n p)
  rw [gain,hs]
  exact minor_dvd_set hp hk hd _ _ _ _

end
end OMA.A274721.Interpolation.PrimeFactor
