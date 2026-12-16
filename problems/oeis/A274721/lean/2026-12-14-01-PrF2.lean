import PrD
import PrE
import PrGen
namespace OMA.A274721.Interpolation.PrimeFactor
noncomputable section
open Polynomial
variable {p n l k D e r h : ℕ}

def exponent (n : ℕ) : Col l → ℕ := Sum.elim (fun j => 0+j.val) (fun j => n+j.val)

def scalar (c : GaussianInt) (i : Col l) : GaussianInt :=
  J^(idx i) * star J^(l-1-idx i) * Sum.elim (fun _ => c) (fun _ => star c) i

theorem mat_q (n : ℕ) (c : GaussianInt) (i : Col l) (h : Fin (2*k)) :
    mat n l k D c (.inl h) i = (remq k (exponent n i)).coeff h.val := by
  cases i <;> rfl

theorem mat_bin (n : ℕ) (c : GaussianInt) (i : Col l) (h : Fin D) :
    mat n l k D c (.inr h) i = scalar c i * ((exponent n i).choose h.val : GaussianInt) := by
  cases i <;> rfl

def generators (p k D r : ℕ) : Fin 3 → Row k D → GaussianInt :=
  ![Sum.elim (fun j => (remq k r).coeff j.val) (fun _ => 0),
    Sum.elim (fun j => (remq k (r+p)).coeff j.val) (fun _ => 0),
    Sum.elim (fun _ => 0) (fun j => (r.choose j.val : GaussianInt))]

theorem column (hp : p.Prime) (hk : k ≤ p) (hd : D ≤ p) (n : ℕ) (c : GaussianInt)
    (i : Col l) :
    ∃ (a : Fin 3 → GaussianInt) (z : Row k D → GaussianInt), ∀ j,
      mat n l k D c j i = (p:GaussianInt) * z j +
        ∑ t, a t * generators p k D (exponent n i % p) t j := by
  obtain ⟨a,b,U,hq⟩ := residue_q hp hk (exponent n i)
  obtain ⟨V,hv⟩ := residue_binomial hp (exponent n i)
  refine ⟨![a,b,scalar c i],Sum.elim (fun j => U.coeff j.val)
    (fun j => scalar c i * V.coeff j.val),?_⟩
  intro j
  rw [Fin.sum_univ_three]
  cases j with
  | inl j =>
    rw [mat_q,hq]
    simp [generators]
    ring
  | inr j =>
    rw [mat_bin,hv j.val (lt_of_lt_of_le j.isLt hd)]
    simp [generators]
    ring

end
end OMA.A274721.Interpolation.PrimeFactor
