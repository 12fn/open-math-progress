import Mmap
namespace OMA.A277312
open Finset Filter Real ArithmeticFunction OMA.S_oeis_a277312


lemma balanced_mass_aux {R Y : ℕ} (hr : 1 ≤ R) (hu : logScale R ≤ 5*R)
    (hx : 1 ≤ Real.log (sizeR R)) (hy : Y ≤ sizeR R) (z : ℝ) :
    (∑ m ∈ balancedRows R Y z, (m:ℝ)⁻¹) * (Real.log (sizeR R)/128) ≤
    (1+Real.log (sizeR R)) * (Dcap R * (100 * (R:ℝ)^2)) := by
  classical
  let S := balancedRows R Y z
  have he (m : ℕ) (hm : m ∈ S) : ∃ d : ℕ, d ∣ m ∧
      Real.log (sizeR R)/128 ≤ Real.log d ∧ |Real.log d - z| ≤ 20 * (R:ℝ)^2 :=
    (mem_filter.mp hm).2.2.2
  choose! D hD using he
  let A := S.sigma fun m => (D m).primeFactors
  let g := fun x : Σ _ : ℕ, ℕ => (x.1:ℝ)⁻¹ * logShare x.2
  have hsub : A.image route ⊆ (fewDivs R).sigma (stripUnion R z) := by
    intro a ha
    obtain ⟨⟨m,r⟩,hm,rfl⟩ := mem_image.mp ha
    obtain ⟨hm,hr⟩ := mem_sigma.mp hm
    exact route_in hy hm (hD _ hm).1 (hD _ hm).2.2 hr
  have hd (x : Σ _ : ℕ, ℕ) (h : x ∈ A) : x.2 ∣ x.1 := by
    obtain ⟨ha,hb⟩ := mem_sigma.mp h
    exact (Nat.dvd_of_mem_primeFactors hb).trans (hD _ ha).1
  have hi : Set.InjOn route (A : Set (Σ _ : ℕ, ℕ)) := by
    intro a ha b hb h
    have hi' (x : Σ _ : ℕ, ℕ) (hx : x ∈ A) :
        (fun y : Σ _ : ℕ, ℕ => (⟨y.1*y.2,y.2⟩ : Σ _ : ℕ, ℕ)) (route x) = x := by
      simp only [route,Nat.div_mul_cancel (hd x hx)]
    exact (hi' a ha).symm.trans (by rw [h,hi' b hb])
  have ht : (∑ x ∈ A.image route, g x) ≤ _ := (sum_le_sum_of_subset_of_nonneg hsub
    (fun x _ _ => mul_nonneg (by positivity) (logShare_nn _))).trans (strip_total hr hu hx z)
  rw [sum_image hi] at ht
  refine le_trans ?_ ht
  unfold A
  rw [sum_sigma,sum_mul]
  apply sum_le_sum
  intro m hm
  have hs := (mem_filter.mp hm).2.1.squarefree_of_dvd (hD m hm).1
  refine (mul_le_mul_of_nonneg_left (hD m hm).2.1 (by positivity : 0 ≤ (m:ℝ)⁻¹)).trans ?_
  have hlog : (∑ r ∈ (D m).primeFactors, Real.log r) = Real.log (D m) := by
    rw [← Real.log_prod (fun q hq => by exact_mod_cast
      (Nat.prime_of_mem_primeFactors hq).ne_zero),← Nat.cast_prod,
      Nat.prod_primeFactors_of_squarefree hs]
  rw [← hlog,mul_sum]
  exact sum_le_sum fun r hr => strip_weight (Nat.prime_of_mem_primeFactors hr)
    ((Nat.dvd_of_mem_primeFactors hr).trans (hD m hm).1)
#print axioms balanced_mass_aux
end OMA.A277312
