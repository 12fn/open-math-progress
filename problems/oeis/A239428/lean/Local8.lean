import General
namespace A239428.Sift
open Nat hiding log
open Finset Filter
open Real (log)

noncomputable def v4 (p : ℕ) : ℝ := 4/((p:ℝ)-4)

theorem v4_bounds {p : ℕ} (hp : 9 ≤ p) :
    0 < v4 p ∧ v4 p ≤ 1 := by
  have h : (9:ℝ) ≤ p := by exact_mod_cast hp
  unfold v4
  exact ⟨div_pos (by norm_num) (by linarith),
    (div_le_one (by linarith : (0:ℝ) < p-4)).mpr (by linarith)⟩

theorem euler4 {p : ℕ} (hp : 9 ≤ p) : 1 ≤ (1+v4 p)*euler p^2 := by
  have h : (9:ℝ) ≤ p := by exact_mod_cast hp
  have h' : (0:ℝ) < p-4 := by linarith
  unfold v4 euler
  field_simp
  linarith only [mul_nonneg (show (0:ℝ) ≤ p by positivity) (add_nonneg (sq_nonneg (2*(p:ℝ)-1)) (show 0 ≤ 2*(p:ℝ)^2 by positivity))]

theorem euler_drop {B : Finset ℕ} (hp : ∀ p ∈ B, p.Prime) :
    1 - ∑ p ∈ B, 4/(p:ℝ) ≤ ∏ p ∈ B, euler p^2 := by
  induction B using Finset.induction with
  | empty => simp
  | @insert a B ha ih =>
    have ht : ∀ p ∈ B, p.Prime := fun p h => hp _ (mem_insert_of_mem h)
    have he : (∏ p ∈ B, euler p^2) ≤ 1 := by
      apply prod_le_one (fun _ _ => sq_nonneg _)
      intro p h
      have hh : (1:ℝ) ≤ p := by exact_mod_cast (ht p h).one_lt.le
      unfold euler
      exact pow_le_one₀ (sq_nonneg _) (pow_le_one₀ (sub_nonneg.mpr (inv_le_one_of_one_le₀ hh))
        (sub_le_self _ (by positivity)))
    have h₁ := (hp a (mem_insert_self ..)).one_lt
    have h₂ : (0:ℝ) < a := by positivity
    have h₃ : 1-4/(a:ℝ) ≤ euler a^2 := by
      unfold euler
      field_simp
      nlinarith [sq_nonneg (2*(a:ℝ)-1),sq_nonneg (a:ℝ)]
    rw [prod_insert ha,sum_insert ha]
    nlinarith only [ih ht,mul_le_mul_of_nonneg_left he (show (0:ℝ) ≤ 4/a by positivity),
      mul_le_mul_of_nonneg_right h₃ (prod_nonneg (s := B) (fun p _ => sq_nonneg (euler p)))]

noncomputable def factor (K : ℕ) := ∏ p ∈ K.primesLE, euler p
theorem factor_pos (K : ℕ) : 0 < factor K :=
  prod_pos fun _ h => euler_pos (mem_primesLE.mp h).2

theorem euler_good {K Y : ℕ} {P : Finset ℕ} (hk : 8 ≤ K) (hy : K ≤ Y)
    (hs : P ⊆ primes K Y) (hb : (∑ p ∈ primes K Y \ P, 4/(p:ℝ)) ≤ 1/2) :
    (factor K)^2 * log Y ^ 4 ≤ 2 * ∏ p ∈ P, (1+v4 p) := by
  have hp (p) (h : p ∈ P) : 9 ≤ p := by
    have := (prime_info.mp (hs h)).2.1
    omega
  have h₀ : 0 ≤ ∏ p ∈ P, (1+v4 p) := prod_nonneg fun p h =>
    add_nonneg zero_le_one (v4_bounds (hp p h)).1.le
  have h₁ : 1 ≤ (∏ p ∈ P, (1+v4 p)) * ∏ p ∈ P, euler p^2 := by
    rw [← prod_mul_distrib]
    exact one_le_prod fun p h => euler4 (hp p h)
  have h₂ : (1/2:ℝ) ≤ ∏ p ∈ primes K Y \ P, euler p^2 := by
    refine le_trans ?_ (euler_drop (fun p h => (prime_info.mp (mem_sdiff.mp h).1).1))
    linarith
  have h₃ := mul_le_mul h₂ h₁ zero_le_one (prod_nonneg fun p _ => sq_nonneg (euler p))
  rw [← mul_assoc, mul_right_comm, prod_sdiff hs] at h₃
  have ht : K.primesLE ⊆ Y.primesLE := fun p h =>
    mem_primesLE.mpr ⟨(mem_primesLE.mp h).1.trans hy,(mem_primesLE.mp h).2⟩
  have he := product_bound Y (by omega)
  have hf := factor_pos K
  have hv : 0 ≤ ∏ p ∈ Y.primesLE, euler p :=
    prod_nonneg fun p h => (euler_pos (mem_primesLE.mp h).2).le
  have h₄ := pow_le_pow_left₀ (mul_nonneg (sq_nonneg (log Y)) hv) he 2
  rw [← prod_sdiff ht,mul_pow,mul_pow] at h₄
  rw [prod_pow] at h₃
  unfold primes at h₃
  unfold factor at *
  linarith only [mul_le_mul_of_nonneg_left h₄ h₀,
    mul_le_mul_of_nonneg_right h₃ (mul_nonneg (sq_nonneg (∏ p ∈ K.primesLE, euler p))
      (show 0 ≤ log Y ^ 4 by positivity))]

theorem retained4 {K Y : ℕ} {P : Finset ℕ} (hk : 8 ≤ K) (hy : K ≤ Y)
    (hs : P ⊆ primes K Y) (hb : (∑ p ∈ primes K Y \ P, 4/(p:ℝ)) ≤ 1/2) :
    (factor K)^2 * log Y ^ 4 ≤ 4 * total v4 P (Y^2) := by
  let F := ∏ p ∈ P, (1+v4 p)
  have hp (p) (h : p ∈ P) : 9 ≤ p := by
    have := (prime_info.mp (hs h)).2.1
    omega
  have hF : 0 ≤ F := prod_nonneg fun p h => add_nonneg zero_le_one (v4_bounds (hp p h)).1.le
  have hl : 0 < log Y := Real.log_pos (by exact_mod_cast (show 1 < Y by omega))
  have hv : 20 * log Y * F ≤
      (∑ D ∈ P.powerset, mass v4 D * log (modulus D)) +
        20 * log Y * total v4 P (Y^2) := by
    have hh : F = ∑ D ∈ P.powerset, mass v4 D := prod_one_add _
    rw [hh,total,small,sum_filter,mul_sum,mul_sum,← sum_add_distrib]
    apply sum_le_sum
    intro D hd
    have hn : 0 ≤ mass v4 D := prod_nonneg fun p h =>
      (v4_bounds (hp p (mem_powerset.mp hd h))).1.le
    split
    · exact le_add_of_nonneg_left (mul_nonneg hn (Real.log_natCast_nonneg _))
    · rename_i h
      have hY : 0 < Y := by omega
      have hb := Real.log_le_log (show 0 < (↑((Y^2)^10 : ℕ):ℝ) by positivity)
        (show (↑((Y^2)^10 : ℕ):ℝ) ≤ modulus D by exact_mod_cast (le_of_not_ge h))
      rw [Nat.cast_pow,Nat.cast_pow,Real.log_pow,Real.log_pow] at hb
      norm_num at hb
      linarith only [mul_le_mul_of_nonneg_left hb hn]
  rw [weighted_sum v4 P (fun p h => ⟨(v4_bounds (hp p h)).1,by have := hp p h;omega⟩)] at hv
  have hc : (∑ p ∈ P, (v4 p / (1+v4 p)) * log p) ≤ 10*log Y := by
    calc
      _ = ∑ p ∈ P, 4*(log p/p) := by
        apply sum_congr rfl
        intro p h
        have ha : (9:ℝ) ≤ p := by exact_mod_cast hp p h
        have h' : (0:ℝ) < p-4 := by linarith
        unfold v4
        field_simp
        ring
      _ ≤ _ := by
        rw [← mul_sum]
        have ht : ∑ p ∈ P, log p/p ≤ 2*log Y :=
          le_trans (sum_le_sum_of_subset_of_nonneg (hs.trans sdiff_subset)
            (fun p _ _ => div_nonneg (Real.log_natCast_nonneg _) (by positivity)))
            (prime_log_bound Y (by omega))
        linarith
  refine (euler_good hk hy hs hb).trans ?_
  apply le_of_mul_le_mul_left _ hl
  have hh := mul_le_mul_of_nonneg_left hc hF
  unfold F at *
  linarith only [hv,hh]

theorem sieve4 {K Y X : ℕ} {P A : Finset ℕ} (hk : 8 ≤ K) (hy : K ≤ Y)
    (hs : P ⊆ primes K Y) (hb : (∑ p ∈ primes K Y \ P, 4/(p:ℝ)) ≤ 1/2)
    (hx : Y^80 ≤ X) (hA : A ⊆ range X)
    (ha : ∀ p ∈ P, (support A p).card + 4 ≤ p) :
    A.card * ((factor K)^2 * log Y ^ 4) ≤ 8*X := by
  have hp (p) (h : p ∈ P) : 9 ≤ p := by
    have := (prime_info.mp (hs h)).2.1
    omega
  have ht : Tests v4 P (test v4 A) := by
    apply admissible_aux (fun _ h => (prime_info.mp (hs h)).1) (fun _ h => v4_bounds (hp _ h))
    intro p h
    apply cost_aux (v4_bounds (hp p h)).1 (by have := ha p h;omega)
    have hl : (9:ℝ) ≤ p := by exact_mod_cast hp p h
    have hu : ((support A p).card:ℝ)+4 ≤ p := by exact_mod_cast ha p h
    rw [v4, div_mul_eq_mul_div,div_le_iff₀ (by linarith : (0:ℝ) < p-4)]
    nlinarith
  have hd := sieve_bound ht (Y := Y^2) (Nat.one_le_pow 2 Y (by omega))
    (by rwa [← pow_mul]) hA (by intro x h p _;exact if_pos (mem_image.mpr ⟨x,h,rfl⟩))
  linarith only [hd,mul_le_mul_of_nonneg_left (retained4 hk hy hs hb)
    (Nat.cast_nonneg (α := ℝ) A.card)]
end A239428.Sift
