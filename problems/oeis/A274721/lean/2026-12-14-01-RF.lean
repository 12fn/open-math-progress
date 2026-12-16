import RD
import RE
namespace OMA.A274721.Interpolation.Layers
noncomputable section
open Polynomial OMA.A274721.Interpolation.PrimeFactor
variable {n p l k D r t e h : ℕ}

abbrev Local (r t : ℕ) := Fin (2*r) ⊕ Fin t
abbrev Shared (p k D r t : ℕ) := Fin (2*(k-p*r)) ⊕ Fin (D-p*t)

def vector (p k D r t : ℕ) : (ℕ × Local r t) ⊕ Shared p k D r t → Row k D → GaussianInt
  | .inl (u,.inl i) => Sum.elim (fun h => (remq k (u+p*i.val)).coeff h.val) (fun _ => 0)
  | .inl (u,.inr i) => Sum.elim (fun _ => 0) (fun h => (low p u i.val).coeff h.val)
  | .inr (.inl i) => Sum.elim (fun h => (high k (p*r) i.val).coeff h.val) (fun _ => 0)
  | .inr (.inr i) => Sum.elim (fun _ => 0) (fun h => if h.val = p*t+i.val then 1 else 0)

theorem layered_column (hp : p.Prime) (k D r t n : ℕ) (c : GaussianInt) (i : Col l) :
    ∃ (a : Local r t ⊕ Shared p k D r t → GaussianInt) (z : Row k D → GaussianInt),
      ∀ j, mat n l k D c j i = (p:GaussianInt) * z j +
        ∑ w, a w * vector p k D r t (tag (exponent n i % p) w) j := by
  obtain ⟨a,b,U,hq⟩ := layered_q hp k (exponent n i) r
  obtain ⟨g,h,V,hv⟩ := layered_bin hp D (exponent n i) t
  refine ⟨Sum.elim (Sum.elim a (fun j => scalar c i * g j))
    (Sum.elim b (fun j => scalar c i * h j)),
    Sum.elim (fun j => U.coeff j.val) (fun j => scalar c i * V.coeff j.val),?_⟩
  intro j
  cases j with
  | inl j =>
    rw [mat_q,hq]
    simp [Fintype.sum_sum_type,tag,vector]
    ring
  | inr j =>
    rw [mat_bin,hv]
    simp [Fintype.sum_sum_type,tag,vector,mul_add,Finset.mul_sum,mul_assoc]
    ring

def surplus (n p k D r t : ℕ) (s : Finset (Col l)) :=
  s.card - ((s.image fun i => exponent n i % p).card * (2*r+t) + (2*(k-p*r)+(D-p*t)))

theorem surplus_dvd (hp : p.Prime) (r t n : ℕ) (c : GaussianInt) (f : Col l ↪ Row k D)
    (s : Finset (Col l)) :
    (p:GaussianInt)^surplus n p k D r t s ∣ ((mat n l k D c).submatrix f id).det := by
  choose a z ha using layered_column (l:=l) hp k D r t n c
  have h := mixed_det ((mat n l k D c).submatrix f id) s (fun i => exponent n i % p)
    (p:GaussianInt) (fun w j => vector p k D r t w (f j)) a (fun i j => z i (f j)) (by
      intro i
      funext j
      simp only [Matrix.transpose_apply,Matrix.submatrix_apply,id_eq,Pi.add_apply,Pi.smul_apply,
        smul_eq_mul,Finset.sum_apply]
      exact ha i (f j))
  simpa only [Local,Shared,Fintype.card_sum,Fintype.card_fin,surplus] using h

end
end OMA.A274721.Interpolation.Layers
