import QD
namespace OMA.A274721.Interpolation.SmallPoly
noncomputable section
open Polynomial
variable {n d h m i : ℕ} {c a b : GaussianInt} {P : GaussianInt[X]}

theorem ReducedPair.star_dvd (h : ReducedPair c a b) : a ∣ star b := by
  have hn : a.norm = b.norm := by
    have e := congrArg (fun x : ℝ => x^2) h.equal.symm
    simp only [mag_sq] at e
    exact_mod_cast e
  apply h.cop.dvd_of_dvd_mul_left
  rw [← Zsqrtd.norm_eq_mul_conj,← hn,Zsqrtd.norm_eq_mul_conj]
  exact dvd_mul_right _ _

def ends (n t : ℕ) : Set GaussianInt :=
  {z | ∃ (P : GaussianInt[X]) (d m i : ℕ), P.natDegree ≤ d ∧ m ≤ d+1 ∧
    (∀ h < m, Tight n d P h) ∧
    (d+t ≤ m+i ∧ z = P.coeff i ∨ i+t ≤ m ∧ z = star (P.coeff i))}

theorem ReducedPair.ends_dvd (h : ReducedPair c a b) (hc : Short n c) (hn : 1 < n)
    {z : GaussianInt} (hz : z ∈ ends n m) : a^m ∣ z := by
  obtain ⟨P,d,t,i,hd,ht,hw,he⟩ := hz
  have e := coeff_powers h.left_ne hd (h.power_dvd hc hn hd ht hw) i
  rcases he with ⟨hi,rfl⟩|⟨hi,rfl⟩
  · exact (pow_dvd_pow a (by omega : m ≤ t+i-d)).trans ((dvd_mul_right _ _).trans e)
  · obtain ⟨u,hu⟩ := (dvd_mul_left _ _).trans e
    rw [hu,star_mul,star_pow]
    exact dvd_mul_of_dvd_right ((pow_dvd_pow a (by omega : m ≤ t-i)).trans
      (pow_dvd_pow_of_dvd h.star_dvd _)) _

theorem ReducedPair.span_dvd (h : ReducedPair c a b) (hc : Short n c) (hn : 1 < n)
    {z : GaussianInt} (hz : z ∈ Ideal.span (ends n m)) : a^m ∣ z := by
  have he : Ideal.span (ends n m) ≤ Ideal.span {a^m} := by
    apply Ideal.span_le.mpr
    intro u hu
    exact Ideal.mem_span_singleton.mpr (h.ends_dvd hc hn hu)
  exact Ideal.mem_span_singleton.mp (he hz)

end
end OMA.A274721.Interpolation.SmallPoly
