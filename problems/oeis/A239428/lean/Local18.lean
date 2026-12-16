import Local17
namespace A239428.Sift
open Nat hiding log
open Finset
open Real (log)

noncomputable def dropFactor (K Y : ℕ) (P : Finset ℕ) := ∏ p ∈ primes K Y \ P, euler p

theorem euler_subset {K Y : ℕ} {P : Finset ℕ} (hk : 8 ≤ K) (hy : K ≤ Y)
    (hs : P ⊆ primes K Y) :
    dropFactor K Y P * (factor K * log Y ^ 2) ≤ ∏ p ∈ P, (1+v ∅ p) := by
  have hp (p) (h : p ∈ P) : 9 ≤ p := by
    have := (prime_info.mp (hs h)).2.1
    omega
  have h₀ : 0 ≤ ∏ p ∈ P, (1+v ∅ p) := prod_nonneg fun p h =>
    add_nonneg zero_le_one (v_bounds ∅ (show 5 ≤ p by have := hp p h; omega)).1.le
  have h₁ : 1 ≤ (∏ p ∈ P, (1+v ∅ p)) * ∏ p ∈ P, euler p := by
    rw [← prod_mul_distrib]
    exact one_le_prod fun p h => by simpa using euler_local ∅ (hp p h)
  have ht : K.primesLE ⊆ Y.primesLE := fun p h =>
    mem_primesLE.mpr ⟨(mem_primesLE.mp h).1.trans hy,(mem_primesLE.mp h).2⟩
  have he := product_bound Y (by omega)
  have hf := factor_pos K
  have hd : 0 < dropFactor K Y P :=
    prod_pos fun p h => euler_pos (prime_info.mp (mem_sdiff.mp h).1).1
  have hh := mul_le_mul_of_nonneg_left h₁
    (mul_nonneg hd.le (mul_nonneg hf.le (sq_nonneg (log Y))))
  rw [← prod_sdiff ht] at he
  change log Y ^ 2 * ((∏ p ∈ primes K Y, euler p) * factor K) ≤ 1 at he
  rw [← prod_sdiff hs] at he
  unfold dropFactor at *
  linarith only [hh,mul_le_mul_of_nonneg_left he h₀]

theorem retained_sub {K Y : ℕ} {P : Finset ℕ} (hk : 8 ≤ K) (hy : K ≤ Y)
    (hs : P ⊆ primes K Y) :
    dropFactor K Y P * (factor K * log Y ^ 2) ≤ 2 * total (v ∅) P Y := by
  let F := ∏ p ∈ P, (1+v ∅ p)
  have hp : ∀ p ∈ P, 5 ≤ p := by
    intro p h
    have := (prime_info.mp (hs h)).2.1
    omega
  have hF : 0 ≤ F := by
    apply prod_nonneg
    intro p h
    have := (v_bounds ∅ (hp p h)).1
    linarith
  have hl : 0 < log Y := Real.log_pos (by exact_mod_cast (show 1 < Y by omega))
  have hv : 10 * log Y * F ≤
      (∑ D ∈ P.powerset, mass (v ∅) D * log (modulus D)) +
        10 * log Y * total (v ∅) P Y := by
    have hh : F = ∑ D ∈ P.powerset, mass (v ∅) D := prod_one_add _
    rw [hh,total,small,sum_filter,mul_sum,mul_sum,← sum_add_distrib]
    apply sum_le_sum
    intro D hd
    have hn : 0 ≤ mass (v ∅) D := prod_nonneg fun p h =>
      (v_bounds ∅ (hp p (mem_powerset.mp hd h))).1.le
    split
    · exact le_add_of_nonneg_left (mul_nonneg hn (Real.log_natCast_nonneg _))
    · rename_i h
      have hY : 0 < Y := by omega
      have hb := Real.log_le_log (show 0 < (↑(Y^10 : ℕ):ℝ) by positivity)
        (show (↑(Y^10 : ℕ):ℝ) ≤ modulus D by exact_mod_cast (le_of_not_ge h))
      rw [Nat.cast_pow,Real.log_pow] at hb
      norm_num at hb
      linarith only [mul_le_mul_of_nonneg_left hb hn]
  rw [weighted_sum (v ∅) P (fun p h => ⟨(v_bounds ∅ (hp p h)).1,hp p h⟩)] at hv
  have hc : (∑ p ∈ P, (v ∅ p / (1+v ∅ p)) * log p) ≤ 5*log Y := by
    calc
      _ = ∑ p ∈ P, 2*(log p/p) := by
        apply sum_congr rfl
        intro p h
        have ha : (5:ℝ) ≤ p := by exact_mod_cast hp p h
        have h' : (0:ℝ) < p-2 := by linarith
        simp only [v, notMem_empty, ↓reduceIte]
        field_simp
        ring
      _ ≤ _ := by
        rw [← mul_sum]
        have ht : ∑ p ∈ P, log p/p ≤ 2*log Y :=
          le_trans (sum_le_sum_of_subset_of_nonneg (hs.trans sdiff_subset)
            (fun p _ _ => div_nonneg (Real.log_natCast_nonneg _) (by positivity)))
            (prime_log_bound Y (by omega))
        linarith
  refine (euler_subset hk hy hs).trans ?_
  apply le_of_mul_le_mul_left _ hl
  have hh := mul_le_mul_of_nonneg_left hc hF
  unfold F at *
  linarith only [hv,hh]

theorem sieve_subset {K Y X : ℕ} {P A : Finset ℕ} (hk : 8 ≤ K) (hy : K ≤ Y)
    (hs : P ⊆ primes K Y) (hx : Y^40 ≤ X) (hA : A ⊆ range X)
    (ha : ∀ p ∈ P, (support A p).card + 2 ≤ p) :
    A.card * (dropFactor K Y P * (factor K * log Y ^ 2)) ≤ 4*X := by
  have hp (p) (h : p ∈ P) : 5 ≤ p := by
    have := (prime_info.mp (hs h)).2.1
    omega
  have ht : Tests (v ∅) P (test (v ∅) A) :=
    admissible_aux (fun _ h => (prime_info.mp (hs h)).1) (fun p h => v_bounds ∅ (hp p h))
      (fun p h => cost_bounds (hp p h) (by simpa using ha p h))
  have hd := sieve_bound ht (by omega : 1 ≤ Y) hx hA
    (by intro x h p _;exact if_pos (mem_image.mpr ⟨x,h,rfl⟩))
  linarith only [hd,mul_le_mul_of_nonneg_left (retained_sub hk hy hs)
    (Nat.cast_nonneg (α := ℝ) A.card)]
end A239428.Sift
