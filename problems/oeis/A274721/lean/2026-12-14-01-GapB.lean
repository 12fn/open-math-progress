import GapA
namespace OMA.A274721.Gap
noncomputable section
open OMA.A274721.Interpolation OMA.A274721.Interpolation.PrimeFactor
open OMA.A274721.Bands (Rows E Cell index e_inj inj_index group place rows_card integral
  numerator common shared pay numerator_prod)
open OMA.A274721.Rotation (card_col)
variable {K Q p n : ℕ}

theorem split_rows (M : Matrix (Col K) (Col K) GaussianInt)
    (u : Col K → Bool → Col K → GaussianInt)
    (z : Col K → Bool → GaussianInt)
    (he : ∀ i, M i = ∑ b, z i b • u i b) :
    M.det = ∑ s : Col K → Bool, (∏ i, z i (s i)) *
      (Matrix.of fun i => u i (s i)).det := by
  let F : (Col K → GaussianInt) [⋀^Col K]→ₗ[GaussianInt] GaussianInt := Matrix.detRowAlternating
  have e : M.det = F.toMultilinearMap (fun i => ∑ b, z i b • u i b) := by
    rw [show (fun i => ∑ b, z i b • u i b) = M from funext (fun i => (he i).symm)]
    rfl
  rw [e,MultilinearMap.map_sum]
  apply Finset.sum_congr rfl
  intro s _
  change F (fun i => z i (s i) • u i (s i)) = _
  rw [F.map_smul_univ,smul_eq_mul]
  rfl

def block (e : Col K → ℕ) (b : Col K → Bool) : Matrix (Col K) (Col K) GaussianInt :=
  Matrix.of fun i => half K (e i) (b i)

def gain (p : ℕ) (e : Col K → ℕ) (s : Finset (Col K)) :=
  s.card - (s.image fun i => e i % p).card * 2 - 2*(K-p)

theorem block_factor (hp : p.Prime) (e : Col K → ℕ) (b : Col K → Bool)
    (s : Finset (Col K)) :
    (p:GaussianInt)^gain p e s ∣ (block e b).det := by
  let u (i : Col K) (t : Bool) := if t then half K (e i % p) (b i)
    else half K (e i) (b i) - half K (e i % p) (b i)
  rw [split_rows _ u (fun _ _ => 1) (by
    intro i
    rw [Fintype.sum_bool,one_smul,one_smul]
    simp [block,u]
    rfl)]
  apply Finset.dvd_sum
  intro t _
  apply dvd_mul_of_dvd_right
  let M := Matrix.of (fun i => u i (t i))
  by_cases hm : M.det = 0
  · rw [show (Matrix.of fun i => u i (t i)).det = 0 from hm]; exact dvd_zero _
  have hc := term_bound s (fun i => e i % p) (fun i => if t i then some (b i) else none)
    Matrix.detRowAlternating (fun i => u i (t i)) hm (half K) (by
      intro i a h
      cases ht : t i <;> simp [ht] at h
      simp [u,h])
  simp only [Fintype.card_bool,ite_eq_right_iff,reduceCtorEq,imp_false] at hc
  refine dvd_trans (pow_dvd_pow (p:GaussianInt) (Nat.sub_le_sub_right hc (2*(K-p)))) ?_
  apply residual_factor
  intro i hi j hj
  have h := (Finset.mem_filter.mp hi).2
  simp only [Matrix.of_apply,u,if_neg h,Pi.sub_apply]
  exact half_sub hp _ _ _ hj

end
end OMA.A274721.Gap
