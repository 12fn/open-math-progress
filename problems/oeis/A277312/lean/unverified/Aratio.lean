import Asieve
namespace OMA.A277312
open OMA.TotientPrimePairs Finset Real Nat ArithmeticFunction

lemma ratio_mono {m n : ℕ} (hd : m ∣ n) (hn : 0 < n) : ratio m ≤ ratio n := by
  apply prod_le_prod_of_subset_of_one_le (primeFactors_mono hd hn.ne')
  · exact fun _ hp => (inv_pos.mpr (primeEulerFactor_bounds (prime_of_mem_primeFactors hp)).1).le
  · intro p hp _
    obtain ⟨h1,h2⟩ := primeEulerFactor_bounds (prime_of_mem_primeFactors hp)
    exact (one_le_inv₀ h1).mpr h2

lemma ratio_totient {n : ℕ} (_hn : 0 < n) : ratio n * (n.totient:ℝ) = n := by
  rw [totient_cast_euler, ratio, prod_inv_distrib, mul_left_comm,
    inv_mul_cancel₀ (prod_pos fun _ hp =>
      (primeEulerFactor_bounds (prime_of_mem_primeFactors hp)).1).ne', mul_one]

lemma divsum {n : ℕ} (hn : 0 < n) :
    ∑ d ∈ n.divisors, (d:ℝ)⁻¹ ≤ ratio n := by
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  calc
    _ = ∑ d ∈ n.divisors, (↑(n/d) : ℝ) / n := by
      refine sum_congr rfl fun d hd => ?_
      have hd' : (0:ℝ) < d := by exact_mod_cast Nat.pos_of_mem_divisors hd
      rw [Nat.cast_div (dvd_of_mem_divisors hd) hd'.ne']
      field_simp
    _ = ∑ d ∈ n.divisors, (d:ℝ) / n := Nat.sum_div_divisors n (fun a => (a:ℝ)/n)
    _ ≤ ∑ d ∈ n.divisors, ratio n * (d.totient:ℝ) / n := by
      refine sum_le_sum fun d hd => div_le_div_of_nonneg_right ?_ hn'.le
      calc
        _ = ratio d * (d.totient:ℝ) := (ratio_totient (Nat.pos_of_mem_divisors hd)).symm
        _ ≤ _ := mul_le_mul_of_nonneg_right (ratio_mono (dvd_of_mem_divisors hd) hn) (by positivity)
    _ = ratio n := by
      rw [← sum_div, ← mul_sum, ← Nat.cast_sum, Nat.sum_totient]
      field_simp

lemma primeCard {n : ℕ} (hn : 0 < n) :
    (n.primeFactors.card : ℝ) * Real.log 2 ≤ Real.log n := by
  have h : 2 ^ n.primeFactors.card ≤ n := calc
    _ = ∏ _p ∈ n.primeFactors, 2 := by simp
    _ ≤ ∏ p ∈ n.primeFactors, p := prod_le_prod' fun _ hp => (prime_of_mem_primeFactors hp).two_le
    _ ≤ n := Nat.le_of_dvd hn (Nat.prod_primeFactors_dvd _)
  have h' := Real.log_le_log (by positivity : (0:ℝ) < 2 ^ n.primeFactors.card)
    (show (2:ℝ) ^ n.primeFactors.card ≤ n by exact_mod_cast h)
  rwa [Real.log_pow] at h'

noncomputable def W (X : ℕ) := Real.exp 14 * (8 + Real.log (1 + Real.log X))

lemma W_large {X : ℕ} (hX : 1 ≤ X) :
    7 + Real.log (1 + Real.log X) ≤ W X := by
  have hl := Real.log_nonneg (show (1:ℝ) ≤ X by exact_mod_cast hX)
  have hl' := Real.log_nonneg (show 1 ≤ 1 + Real.log X by linarith)
  unfold W
  nlinarith [Real.add_one_le_exp 14]

lemma W_pos {X : ℕ} (hX : 1 ≤ X) : 0 < W X := by
  have hl := Real.log_nonneg (show (1:ℝ) ≤ X by exact_mod_cast hX)
  have hl' := Real.log_nonneg (show 1 ≤ 1 + Real.log X by linarith)
  linarith [W_large hX]

lemma ratio_bound {n X : ℕ} (hX : 1 ≤ X) (hn : 0 < n) (hu : n ≤ X^5) :
    ratio n ≤ W X := by
  let M := ⌈Real.log X⌉₊ + 2
  let S := n.primeFactors.filter fun p => ¬p ≤ M
  have hM : 2 ≤ M := by unfold M; omega
  have hM0 : (0:ℝ) < M := by exact_mod_cast (show 0 < M by omega)
  have hl := Real.log_nonneg (show (1:ℝ) ≤ X by exact_mod_cast hX)
  have hM' : Real.log X ≤ M := by unfold M; push_cast; linarith [Nat.le_ceil (Real.log X)]
  have hcard : (S.card:ℝ) ≤ 10 * (M:ℝ) := by
    have h := Real.log_le_log (by positivity : (0:ℝ) < n)
      (show (n:ℝ) ≤ (X:ℝ)^5 by exact_mod_cast hu)
    rw [Real.log_pow] at h
    have hle : (S.card:ℝ) ≤ n.primeFactors.card := by
      exact_mod_cast card_le_card (filter_subset _ _)
    norm_num at h
    nlinarith [primeCard hn, Real.log_two_gt_d9, Nat.cast_nonneg (α := ℝ) n.primeFactors.card]
  have ht : ∏ p ∈ S, (primeEulerFactor p)⁻¹ ≤ Real.exp 10 := by
    calc
      _ ≤ ∏ _p ∈ S, Real.exp ((M:ℝ)⁻¹) := by
        apply prod_le_prod
        · intro p hp
          exact (inv_pos.mpr (primeEulerFactor_bounds
            (prime_of_mem_primeFactors (mem_filter.mp hp).1)).1).le
        intro p hp
        have hp' : M + 1 ≤ p := Nat.lt_of_not_ge (mem_filter.mp hp).2
        have hp1 : (M:ℝ)+1 ≤ p := by exact_mod_cast hp'
        have hp0 : (0:ℝ) < p := by linarith
        have hp2 : 0 < (p:ℝ)-1 := by linarith
        calc
          _ = ((p:ℝ)-1)⁻¹ + 1 := by
            unfold primeEulerFactor; field_simp; ring
          _ ≤ (M:ℝ)⁻¹ + 1 := by gcongr; linarith
          _ ≤ _ := Real.add_one_le_exp _
      _ ≤ _ := by
        rw [prod_const, ← Real.exp_nat_mul, Real.exp_le_exp, ← div_eq_mul_inv]
        exact (div_le_iff₀ hM0).mpr hcard
  have hsmall : ∏ p ∈ n.primeFactors.filter (· ≤ M), (primeEulerFactor p)⁻¹ ≤
      Real.exp 4 * (1 + Real.log M) := by
    refine le_trans ?_ (primeEulerProduct_le hM)
    apply prod_le_prod_of_subset_of_one_le
    · intro p hp
      exact mem_primesLE.mpr ⟨(mem_filter.mp hp).2,prime_of_mem_primeFactors (mem_filter.mp hp).1⟩
    · intro p hp
      exact (inv_pos.mpr (primeEulerFactor_bounds (prime_of_mem_primeFactors (mem_filter.mp hp).1)).1).le
    · intro p hp _
      obtain ⟨h1,h2⟩ := primeEulerFactor_bounds (mem_primesLE.mp hp).2
      exact (one_le_inv₀ h1).mpr h2
  have hml : 1 + Real.log M ≤ 8 + Real.log (1 + Real.log X) := by
    have hmle : (M:ℝ) ≤ 3*(1+Real.log X) := by
      unfold M; push_cast; linarith [Nat.ceil_lt_add_one hl]
    have ht' := Real.log_le_log hM0 hmle
    rw [Real.log_mul (by norm_num) (by positivity)] at ht'
    linarith [Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 3)]
  rw [ratio, ← prod_filter_mul_prod_filter_not _ (fun p => p ≤ M)]
  have hlog := Real.log_nonneg (show (1:ℝ) ≤ M by exact_mod_cast (show 1 ≤ M by omega))
  refine (mul_le_mul hsmall ht (by exact prod_nonneg fun _ hp =>
      (inv_pos.mpr (primeEulerFactor_bounds (prime_of_mem_primeFactors (mem_filter.mp hp).1)).1).le)
      (by positivity)).trans ?_
  rw [mul_right_comm, ← Real.exp_add, show (4:ℝ)+10 = 14 by norm_num]
  exact mul_le_mul_of_nonneg_left hml (by positivity)

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/c660daf760d1c8aed5f8ff31efbf604df996df5e/proofs/oeis-a301587.R1.H2.lean#L1964-L2067
private noncomputable def weight (d : ℕ) := (d:ℝ)⁻¹
private def products (A : Finset ℕ) : ℕ → Finset ℕ
  | 0 => {1}
  | k+1 => (A ×ˢ products A k).image (fun t => t.1*t.2)

private lemma prod_mem_products {A s : Finset ℕ} {f : ℕ → ℕ} (hf : ∀ p ∈ s, f p ∈ A) :
    ∏ p ∈ s, f p ∈ products A s.card := by
  induction s using Finset.induction_on with
  | empty => simp [products]
  | @insert p s hp ih =>
    rw [card_insert_of_notMem hp,prod_insert hp,products]
    apply mem_image.mpr
    exact ⟨(f p, ∏ i ∈ s, f i), mem_product.mpr ⟨hf _ (mem_insert_self ..),
      ih (fun i hi => hf i (mem_insert_of_mem hi))⟩,rfl⟩

private lemma products_mono {A : Finset ℕ} (hA : 1 ∈ A) : Monotone (products A) := by
  apply monotone_nat_of_le_succ
  intro k x hx
  exact mem_image.mpr ⟨(1,x),mem_product.mpr ⟨hA,hx⟩,one_mul x⟩

private lemma sum_products (A : Finset ℕ) (k : ℕ) :
    (∑ d ∈ products A k, weight d) ≤ (∑ d ∈ A, weight d)^k := by
  induction k with
  | zero => simp [products,weight]
  | succ k ih =>
    unfold products
    refine (Finset.sum_image_le_of_nonneg (fun _ _ => by unfold weight; positivity)).trans ?_
    rw [Finset.sum_product, _root_.pow_succ']
    simp only [weight, Nat.cast_mul, mul_inv]
    simp_rw [← Finset.mul_sum]
    rw [← Finset.sum_mul]
    apply mul_le_mul_of_nonneg_left ih
    exact sum_nonneg fun _ _ => by positivity

def cofactors (X V R : ℕ) := (Icc 3 (X / V^1000)).filter fun m =>
  m ∈ products (insert 1 (Nat.primesLE X)) R ∧ Squarefree m ∧ m.primeFactors.card ≤ R

lemma mem_cofactors {m X V R : ℕ} (hm : 2 < m) (hs : Squarefree m)
    (hR : m.primeFactors.card ≤ R) (hV : 0 < V) (hX : m * V^1000 ≤ X) :
    m ∈ cofactors X V R := by
  refine mem_filter.mpr ⟨mem_Icc.mpr ⟨hm,(Nat.le_div_iff_mul_le (by positivity)).mpr hX⟩,?_,hs,hR⟩
  have hle := (Nat.le_mul_of_pos_right m (pow_pos hV 1000)).trans hX
  apply products_mono (mem_insert_self ..) hR
  have hmem : ∀ p ∈ m.primeFactors, id p ∈ insert 1 (Nat.primesLE X) := by
    intro p hp
    exact mem_insert_of_mem (Nat.mem_primesLE.mpr
      ⟨(Nat.le_of_mem_primeFactors hp).trans hle, prime_of_mem_primeFactors hp⟩)
  simpa [Nat.prod_primeFactors_of_squarefree hs] using prod_mem_products hmem

lemma cofactors_sum (X V R : ℕ) (hX : 2 ≤ X) :
    ∑ m ∈ cofactors X V R, (m:ℝ)⁻¹ ≤ W X ^ R := by
  let A := insert 1 (Nat.primesLE X)
  have hs : (∑ p ∈ Nat.primesLE X, (p:ℝ)⁻¹) ≤ Real.log (1+Real.log X) + 6 := by
    refine le_trans (sum_le_sum ?_) (sum_singlePrimeWeight_le hX)
    intro p hp
    have hp2 := (Nat.mem_primesLE.mp hp).2.two_le
    exact inv_anti₀ (by exact_mod_cast (show 0 < p-1 by omega) : (0:ℝ) < ↑(p-1:ℕ))
      (by exact_mod_cast Nat.sub_le p 1)
  have ha : (∑ p ∈ A, weight p) ≤ W X := by
    have h1 : 1 ∉ Nat.primesLE X := by simp [Nat.mem_primesLE, Nat.not_prime_one]
    simp only [A, sum_insert h1, weight, Nat.cast_one, inv_one]
    linarith [W_large (show 1 ≤ X by omega)]
  refine le_trans ?_ ((sum_products A R).trans (pow_le_pow_left₀
    (sum_nonneg fun _ _ => by unfold weight; positivity) ha R))
  exact sum_le_sum_of_subset_of_nonneg (fun _ hp => (mem_filter.mp hp).2.1)
    (fun _ _ _ => by positivity)

noncomputable def coMass (X V R : ℕ) : ℝ :=
  ∑ m ∈ cofactors X V R, (m:ℝ)⁻¹

lemma coMass_nonneg (X V R : ℕ) : 0 ≤ coMass X V R :=
  sum_nonneg fun _ _ => by positivity

lemma coMass_sq (X V R : ℕ) :
    coMass X V R ≤ 2^R * ∏ p ∈ Nat.primesLE X, (1 + (2:ℝ)⁻¹ * (p:ℝ)⁻¹) := by
  let A := cofactors X V R
  let w (s : Finset ℕ) := ∏ p ∈ s, (2:ℝ)⁻¹ * (p:ℝ)⁻¹
  have hf (m : ℕ) (hm : m ∈ A) : Squarefree m ∧ m.primeFactors.card ≤ R :=
    (mem_filter.mp hm).2.2
  have hi : Set.InjOn Nat.primeFactors ↑A := by
    intro i h j h' he
    rw [← Nat.prod_primeFactors_of_squarefree (hf i h).1,
      ← Nat.prod_primeFactors_of_squarefree (hf j h').1, he]
  have hs : A.image Nat.primeFactors ⊆ (Nat.primesLE X).powerset := by
    intro s h
    obtain ⟨m,hm,rfl⟩ := mem_image.mp h
    have hu : m ≤ X := (mem_Icc.mp (mem_filter.mp hm).1).2.trans (Nat.div_le_self ..)
    exact mem_powerset.mpr fun p hp =>
      Nat.mem_primesLE.mpr ⟨(le_of_mem_primeFactors hp).trans hu,prime_of_mem_primeFactors hp⟩
  rw [prod_one_add]
  calc
    coMass X V R ≤ ∑ m ∈ A, (2:ℝ)^R * w m.primeFactors := by
      apply sum_le_sum
      intro m hm
      have hh : w m.primeFactors = ((2:ℝ)^m.primeFactors.card)⁻¹ * (m:ℝ)⁻¹ := by
        unfold w
        rw [prod_mul_distrib,prod_const,inv_pow,prod_inv_distrib,← Nat.cast_prod]
        simp [Nat.prod_primeFactors_of_squarefree (hf m hm).1]
      rw [hh, ← mul_assoc, ← div_eq_mul_inv]
      apply le_mul_of_one_le_left (by positivity)
      exact (one_le_div (by positivity)).mpr (pow_le_pow_right₀ (by norm_num) (hf m hm).2)
    _ = 2^R * ∑ s ∈ A.image Nat.primeFactors, w s := by rw [sum_image hi, mul_sum]
    _ ≤ _ := mul_le_mul_of_nonneg_left (sum_le_sum_of_subset_of_nonneg hs
      fun s _ _ => prod_nonneg fun _ _ => by positivity) (by positivity)

lemma coMass_bound {X V R : ℕ} (hX : 2 ≤ X) :
    (coMass X V R)^2 ≤ ((2:ℝ)^R)^2 * (Real.exp 4 * (1 + Real.log X)) := by
  refine (pow_le_pow_left₀ (coMass_nonneg ..) (coMass_sq X V R) 2).trans ?_
  rw [mul_pow, ← prod_pow]
  apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
  refine le_trans ?_ (primeEulerProduct_le hX)
  apply prod_le_prod (fun _ _ => sq_nonneg _)
  intro p hp
  have hh := (primeEulerFactor_bounds (mem_primesLE.mp hp).2).1
  unfold primeEulerFactor at hh
  rw [← one_div (1-(p:ℝ)⁻¹), le_div_iff₀ hh]
  have h0 : 0 ≤ (p:ℝ)⁻¹ := by positivity
  nlinarith [sq_nonneg (p:ℝ)⁻¹, pow_nonneg h0 3]
