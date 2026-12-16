import PrG2
import PrK
namespace OMA.A274721.Interpolation.PrimeFactor
noncomputable section
open Polynomial
variable {p n l k D e r h : ℕ}

theorem periodic (hp : p.Prime) (hk : p ≤ k) (e : ℕ) :
    ∃ (a : GaussianInt) (U : GaussianInt[X]) (b : Fin (2*(k-p)) → GaussianInt), ∀ h,
      (remq k e).coeff h = (p:GaussianInt) * U.coeff h +
        (a * (remq k (e%(3*p))).coeff h + ∑ j, b j * (high k p j.val).coeff h) := by
  obtain ⟨a,U,V,h⟩ := cube_expand hp (e%(3*p)) (e/(3*p))
  rw [Nat.mod_add_div] at h
  obtain ⟨b,hb⟩ := high_sum hk V
  refine ⟨a,U %ₘ q^k,b,?_⟩
  intro j
  simp only [remq,h,add_modByMonic,hb,← smul_eq_C_mul,smul_modByMonic,
    coeff_add,coeff_smul,smul_eq_mul,finsetSum_coeff]
  ring

def residues (n l p : ℕ) : Finset ℕ :=
  Finset.univ.image (fun i : Col l => exponent n i % (3*p))

def residueIdx (n p : ℕ) (i : Col l) : ↥(residues n l p) :=
  ⟨exponent n i % (3*p),Finset.mem_image_of_mem _ (Finset.mem_univ i)⟩

abbrev Labels (n l p k D : ℕ) := ↥(residues n l p) ⊕ (Fin (2*(k-p)) ⊕ Fin D)

def vectors (n l p k D : ℕ) : Labels n l p k D → Row k D → GaussianInt
  | .inl r => Sum.elim (fun h => (remq k r.val).coeff h.val) (fun _ => 0)
  | .inr (.inl j) => Sum.elim (fun h => (high k p j.val).coeff h.val) (fun _ => 0)
  | .inr (.inr j) => Sum.elim (fun _ => 0) (fun h => if j = h then 1 else 0)

theorem periodic_column (hp : p.Prime) (hk : p ≤ k) (n : ℕ) (c : GaussianInt) (i : Col l) :
    ∃ (u : Labels n l p k D → GaussianInt) (z : Row k D → GaussianInt), ∀ j,
      mat n l k D c j i = (p:GaussianInt) * z j +
        ∑ t, u t * vectors n l p k D t j := by
  obtain ⟨a,U,b,h⟩ := periodic hp hk (exponent n i)
  let u : Labels n l p k D → GaussianInt := Sum.elim
    (fun r => if r = residueIdx n p i then a else 0)
    (Sum.elim b (fun j => mat n l k D c (.inr j) i))
  refine ⟨u,Sum.elim (fun j => U.coeff j.val) (fun _ => 0),?_⟩
  intro j
  cases j with
  | inl j =>
    rw [mat_q,h]
    simp [Fintype.sum_sum_type,u,vectors]
    exact Or.inl rfl
  | inr j =>
    simp [Fintype.sum_sum_type,u,vectors]

end
end OMA.A274721.Interpolation.PrimeFactor
