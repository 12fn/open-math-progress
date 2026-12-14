import Apair
namespace OMA.A277312
open OMA.TotientPrimePairs Finset Real Nat ArithmeticFunction

lemma multiple_weight {L d : ℕ} (hL : 0 < L) (hd : 0 < d) :
    ∑ g ∈ L.divisors.filter (d ∣ ·), (g:ℝ)⁻¹ ≤ ratio L / d := by
  let A := L.divisors.filter (d ∣ ·)
  have hm (g : ℕ) (hg : g ∈ A) : d * (g/d) = g := Nat.mul_div_cancel' (mem_filter.mp hg).2
  have hs : A.image (· / d) ⊆ L.divisors := by
    intro x hx
    obtain ⟨g,hg,rfl⟩ := mem_image.mp hx
    have hg' : g/d ∣ g := ⟨d,by rw [mul_comm,hm g hg]⟩
    exact Nat.mem_divisors.mpr ⟨hg'.trans (Nat.dvd_of_mem_divisors (mem_filter.mp hg).1),hL.ne'⟩
  have hi : Set.InjOn (· / d) (A : Set ℕ) := by
    intro x hx y hy he
    exact (hm x hx).symm.trans ((congrArg (d * ·) he).trans (hm y hy))
  rw [le_div_iff₀ (by positivity),sum_mul]
  apply le_trans _ (divsum hL)
  refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg hs (fun _ _ _ => by positivity))
  rw [sum_image hi]
  apply sum_le_sum
  intro g hg
  have hd' : (d:ℝ) ≠ 0 := by positivity
  rw [Nat.cast_div (mem_filter.mp hg).2 hd',inv_div,mul_comm,div_eq_mul_inv]

noncomputable def increment (p : ℕ) := (primeEulerFactor p)⁻¹ ^ 2 - 1

lemma increment_nn {p : ℕ} (hp : p.Prime) : 0 ≤ increment p := by
  obtain ⟨h,h'⟩ := primeEulerFactor_bounds hp
  exact sub_nonneg.mpr (one_le_pow₀ ((one_le_inv₀ h).mpr h'))

lemma avg_ratio {L : ℕ} (hL : 0 < L) :
    ∑ g ∈ L.divisors, ratio g ^ 2 * (g:ℝ)⁻¹ ≤
      ratio L * ∏ p ∈ L.primeFactors, (1 + increment p / (p:ℝ)) := by
  classical
  let f (s : Finset ℕ) := ∏ p ∈ s, increment p
  let d (s : Finset ℕ) := ∏ p ∈ s, p
  have hf (s : Finset ℕ) (hs : s ∈ L.primeFactors.powerset) : 0 ≤ f s :=
    prod_nonneg fun _ hp => increment_nn (Nat.prime_of_mem_primeFactors (mem_powerset.mp hs hp))
  have h1 (g : ℕ) (hg : g ∈ L.divisors) :
      ratio g ^ 2 * (g:ℝ)⁻¹ ≤ ∑ s ∈ L.primeFactors.powerset,
        if d s ∣ g then f s * (g:ℝ)⁻¹ else 0 := by
    have he : ratio g ^ 2 = ∑ s ∈ g.primeFactors.powerset, f s := by
      rw [ratio,← prod_pow]
      conv_rhs => unfold f; rw [← prod_one_add]
      exact prod_congr rfl fun p _ => by unfold increment; ring
    rw [he,sum_mul,← sum_filter]
    apply sum_le_sum_of_subset_of_nonneg
    · intro s hs
      have hsub := mem_powerset.mp hs
      exact mem_filter.mpr ⟨mem_powerset.mpr (hsub.trans (Nat.primeFactors_mono
        (Nat.dvd_of_mem_divisors hg) hL.ne_zero)),
        (prod_dvd_prod_of_subset _ _ _ hsub).trans (Nat.prod_primeFactors_dvd _)⟩
    · exact fun s hs _ => mul_nonneg (hf s (mem_filter.mp hs).1) (by positivity)
  refine (sum_le_sum h1).trans ?_
  rw [sum_comm,prod_one_add,mul_sum]
  apply sum_le_sum
  intro s hs
  have hd : 0 < d s := prod_pos fun _ hp =>
    (Nat.prime_of_mem_primeFactors (mem_powerset.mp hs hp)).pos
  rw [← sum_filter,← mul_sum,prod_div_distrib,← Nat.cast_prod]
  exact (mul_le_mul_of_nonneg_left (multiple_weight hL hd) (hf s hs)).trans
    (le_of_eq (by unfold f d; ring))

#print axioms avg_ratio
