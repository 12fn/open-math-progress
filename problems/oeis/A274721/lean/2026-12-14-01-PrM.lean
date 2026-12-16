import PrL
namespace OMA.A274721.Interpolation.PrimeFactor
noncomputable section
open Polynomial
variable {p n l k D e r h : ℕ}

def periodGain (n l p k D : ℕ) : ℕ :=
  2*l - ((residues n l p).card + (2*(k-p) + D))

theorem period_dvd (hp : p.Prime) (hk : p ≤ k)
    (n : ℕ) (c : GaussianInt) (f : Col l ↪ Row k D) :
    (p:GaussianInt)^periodGain n l p k D ∣ ((mat n l k D c).submatrix f id).det := by
  choose a z ha using periodic_column (D:=D) (l:=l) hp hk n c
  have u := det_residues ((mat n l k D c).submatrix f id) Finset.univ (fun _ => 0)
    (p:GaussianInt) (fun _ t j => vectors n l p k D t (f j)) a (fun i j => z i (f j)) (by
      intro i
      funext j
      simp only [Matrix.transpose_apply,Matrix.submatrix_apply,id_eq,Pi.add_apply,Pi.smul_apply,
        smul_eq_mul,Finset.sum_apply]
      exact ha i (f j))
  apply dvd_trans _ u
  apply pow_dvd_pow
  have h : (Finset.univ.image (fun _ : Col l => (0:ℕ))).card ≤ 1 := by
    apply Finset.card_le_one.mpr
    simp
  have b := Nat.mul_le_mul_right (Fintype.card (Labels n l p k D)) h
  rw [one_mul] at b
  simp only [periodGain,Finset.card_univ,Col,Fintype.card_sum,Fintype.card_fin,Labels,
    Fintype.card_coe] at b ⊢
  omega

def fullGain (n l p k D : ℕ) :=
  max (if k ≤ p ∧ D ≤ p then gain n l p else 0)
    (if p ≤ k then periodGain n l p k D else 0)

theorem full_dvd (hp : p.Prime) (n : ℕ) (c : GaussianInt) (f : Col l ↪ Row k D) :
    (p:GaussianInt)^fullGain n l p k D ∣ ((mat n l k D c).submatrix f id).det := by
  unfold fullGain
  rcases le_total (if k ≤ p ∧ D ≤ p then gain n l p else 0)
      (if p ≤ k then periodGain n l p k D else 0) with h|h
  · rw [max_eq_right h]
    split
    · exact period_dvd hp (by assumption) _ _ _
    · simp
  · rw [max_eq_left h]
    split
    · exact minor_dvd hp (by tauto) (by tauto) _ _ _
    · simp

end
end OMA.A274721.Interpolation.PrimeFactor
