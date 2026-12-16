import DescentE
namespace FourSquareRefinement.Cornacchia

def pick (R M k : ℤ) := first R M (k%M) 0 1

theorem spec {R M : ℤ} (k : ℤ) (hR : 0 ≤ R) (hM : 0 < M) (hm : R < M^2) :
    let p := pick R M k
    p.1^2 ≤ R ∧ p.2 ≠ 0 ∧ M ∣ p.1-k*p.2 ∧
      ∀ X Y : ℤ, X^2 ≤ R → Y ≠ 0 → M ∣ X-k*Y → |p.2| ≤ |Y| := by
  obtain ⟨he,hn,⟨i,j,hi,hj⟩,hmin⟩ :=
    firstOutput R M (k%M) 0 1 hR hm hM (Int.emod_nonneg _ hM.ne')
      (Int.emod_lt_of_pos k hM) le_rfl (by decide)
  have ht := Int.emod_add_mul_ediv k M
  refine ⟨he,hn,?_,?_⟩
  · refine ⟨i-j*(k/M),?_⟩
    unfold pick
    rw [hi,hj]; linear_combination j*ht
  · rintro X Y hX hY ⟨c,hc⟩
    have hx : (c+Y*(k/M))*M+Y*(k%M)=X := by linear_combination Y*ht-hc
    simpa [pick] using hmin (c+Y*(k/M)) Y (by rwa [hx]) (by simpa)

end FourSquareRefinement.Cornacchia
