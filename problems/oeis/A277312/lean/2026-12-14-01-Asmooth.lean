import Amertens
namespace OMA.A277312
open OMA.TotientPrimePairs Finset Filter Real ArithmeticFunction

lemma subset_weight {A : Finset ℕ} {Z : ℕ} (h : ∀ n ∈ A, Squarefree n ∧
    n.primeFactors ⊆ Nat.primesLE Z) (f : ℕ → ℝ) (hf : ∀ p, 0 ≤ f p) :
    ∑ n ∈ A, ∏ p ∈ n.primeFactors, f p ≤ ∏ p ∈ Nat.primesLE Z, (1 + f p) := by
  have hi : Set.InjOn Nat.primeFactors ↑A := by
    intro m hm n hn e
    rw [← Nat.prod_primeFactors_of_squarefree (h m hm).1,
        ← Nat.prod_primeFactors_of_squarefree (h n hn).1,e]
  have hs : A.image Nat.primeFactors ⊆ (Nat.primesLE Z).powerset := by
    intro s hs
    obtain ⟨m,hm,rfl⟩ := mem_image.mp hs
    exact mem_powerset.mpr (h m hm).2
  rw [prod_one_add, ← sum_image hi (f := fun s => ∏ p ∈ s, f p)]
  exact sum_le_sum_of_subset_of_nonneg hs fun s _ _ => prod_nonneg fun p _ => hf p

lemma shifted_prod {n : ℕ} (hs : Squarefree n) (a : ℕ → ℝ) :
    (∏ p ∈ n.primeFactors, Real.exp (a p) / (p:ℝ)) =
      Real.exp (∑ p ∈ n.primeFactors, a p) / (n:ℝ) := by
  rw [prod_div_distrib,← Real.exp_sum, ← Nat.cast_prod,Nat.prod_primeFactors_of_squarefree hs]

lemma weight_prod {Z : ℕ} (hZ : 2 ≤ Z) (f : ℕ → ℝ) (hf : ∀ p, 0 ≤ f p) :
    ∏ p ∈ Nat.primesLE Z, (1 + f p) ≤ Real.exp
      (∑ p ∈ Nat.primesLE Z, (f p - (p:ℝ)⁻¹)) * (Real.exp 4 * (1 + Real.log Z)) := by
  calc
    _ ≤ ∏ p ∈ Nat.primesLE Z, Real.exp (f p) :=
      prod_le_prod (fun p _ => add_nonneg zero_le_one (hf p))
        fun p _ => by simpa [add_comm] using Real.add_one_le_exp (f p)
    _ = Real.exp (∑ p ∈ Nat.primesLE Z, (f p-(p:ℝ)⁻¹)) *
          ∏ p ∈ Nat.primesLE Z, Real.exp ((p:ℝ)⁻¹) := by
      rw [← Real.exp_sum, ← Real.exp_sum, ← Real.exp_add,sum_sub_distrib,sub_add_cancel]
    _ ≤ _ := by
      apply mul_le_mul_of_nonneg_left _ (Real.exp_pos _).le
      refine le_trans ?_ (primeEulerProduct_le hZ)
      apply prod_le_prod (fun _ _ => (Real.exp_pos _).le)
      intro p hp
      have hp' := (primeEulerFactor_bounds (Nat.mem_primesLE.mp hp).2).1
      unfold primeEulerFactor at hp'
      rw [← inv_inv (Real.exp _), ← Real.exp_neg]
      exact inv_anti₀ hp' (by linarith [Real.add_one_le_exp (-(p:ℝ)⁻¹)])

def smoothSet (X Z : ℕ) : Finset ℕ :=
  (Icc 1 X).filter fun n => Squarefree n ∧ n.primeFactors ⊆ Nat.primesLE Z

lemma smooth_step {X Z : ℕ} (hX : 1 ≤ X) {t : ℝ} (ht : t ≤ 1) :
    ((smoothSet X Z).card : ℝ) ≤ (X:ℝ) / Real.exp (t * Real.log X) *
      ∏ p ∈ Nat.primesLE Z, (1 + Real.exp (t * Real.log p) / p) := by
  let f (p : ℕ) := Real.exp (t * Real.log p) / p
  have hX0 : (0:ℝ) < X := by exact_mod_cast hX
  have hs := subset_weight (A := smoothSet X Z) (Z := Z) (fun n h => (mem_filter.mp h).2)
    f (fun p => by unfold f; positivity)
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hs
    (by positivity : 0 ≤ (X:ℝ) / Real.exp (t * Real.log X)))
  rw [mul_sum]
  conv_lhs => rw [← mul_one (((smoothSet X Z).card):ℝ), ← nsmul_eq_mul, ← sum_const]
  refine sum_le_sum fun n hn => ?_
  obtain ⟨hmem,hsq,_⟩ := mem_filter.mp hn
  obtain ⟨hn1,hnX⟩ := mem_Icc.mp hmem
  have hn0 : (0:ℝ) < n := by exact_mod_cast hn1
  have he : ∑ p ∈ n.primeFactors, Real.log p = Real.log n := by
    rw [← Real.log_prod (s := n.primeFactors) (f := fun p => (p:ℝ)) (fun p hp => (show (p:ℝ) ≠ 0 by
      exact_mod_cast (Nat.prime_of_mem_primeFactors hp).ne_zero)),← Nat.cast_prod,
      Nat.prod_primeFactors_of_squarefree hsq]
  have hl := Real.log_le_log hn0 (by exact_mod_cast hnX : (n:ℝ) ≤ X)
  dsimp [f]
  rw [shifted_prod hsq (fun p => t * Real.log p),← mul_sum,he,div_mul_div_comm,
    one_le_div (by positivity)]
  calc
    _ = Real.exp (t*Real.log X + Real.log n) := by rw [Real.exp_add,Real.exp_log hn0]
    _ ≤ Real.exp (Real.log X + t*Real.log n) := Real.exp_le_exp.mpr (by nlinarith)
    _ = _ := by rw [Real.exp_add,Real.exp_log hX0]

lemma smooth_estimate {c : ℝ} (hc : 0 < c) {X Z : ℕ} (hX : 1 ≤ X) (hZ : 2 ≤ Z) {t : ℝ}
    (ht : t ≤ 1) (htZ : t * Real.log Z = c) :
    ((smoothSet X Z).card:ℝ) ≤ (X:ℝ) / Real.exp (t * Real.log X) *
      (Real.exp ((2*c)*Real.exp c) * (Real.exp 4 * (1+Real.log Z))) := by
  have hl := Real.log_pos (by exact_mod_cast hZ : (1:ℝ) < Z)
  have ht0 : 0 < t := pos_of_mul_pos_left (by linarith : 0 < t * Real.log Z) hl.le
  refine (smooth_step hX ht).trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
  refine (weight_prod hZ (fun p => Real.exp (t * Real.log p)/p) (fun _ => by positivity)).trans ?_
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  apply Real.exp_le_exp.mpr
  calc
    _ ≤ ∑ p ∈ Nat.primesLE Z, (t * Real.exp c) * (Real.log p / p) := by
      apply sum_le_sum
      intro p hp
      obtain ⟨hpZ,hpr⟩ := Nat.mem_primesLE.mp hp
      have hp0 : (0:ℝ) < p := by exact_mod_cast hpr.pos
      let u := t * Real.log p
      have hu : 0 ≤ u := mul_nonneg ht0.le (Real.log_nonneg (by exact_mod_cast hpr.one_lt.le))
      have hu' : u ≤ c := (mul_le_mul_of_nonneg_left
        (Real.log_le_log hp0 (by exact_mod_cast hpZ : (p:ℝ) ≤ Z)) ht0.le).trans_eq htZ
      have hx := mul_le_mul_of_nonneg_left (Real.add_one_le_exp (-u)) (Real.exp_pos u).le
      rw [Real.exp_neg,mul_inv_cancel₀ (Real.exp_pos _).ne'] at hx
      have hy := mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hu') hu
      change Real.exp u / p - (p:ℝ)⁻¹ ≤ _
      field_simp
      unfold u at *
      nlinarith only [hx, hy]
    _ ≤ (t * Real.exp c) * (2 * Real.log Z) := by
      rw [← mul_sum]
      exact mul_le_mul_of_nonneg_left (sum_log_prime_div_le Z) (by positivity)
    _ = _ := by linear_combination 2 * Real.exp c * htZ

lemma log_size_top : Tendsto (fun R => Real.log (sizeR R)) atTop atTop :=
  Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop.comp size_tendsto)

lemma loglog_range (R : ℕ) :
    (5:ℝ)/2 * (R+1) ≤ Real.log (Real.log (sizeR R)) := by
  have hh := Real.log_le_log (by positivity) (log_size_low R)
  rw [Real.log_pow] at hh
  push_cast at hh
  nlinarith [Real.log_two_gt_d9,Nat.cast_nonneg (α:=ℝ) R]

lemma loglog_upper :
    ∀ᶠ R : ℕ in atTop, Real.log (Real.log (sizeR R)) ≤ 5*R := by
  filter_upwards [log_size_upper] with R hu
  have hl := Real.log_le_log (lt_of_lt_of_le (by positivity) (log_size_low R)) hu
  rw [Real.log_pow] at hl
  push_cast at hl
  nlinarith [Real.log_two_lt_d9,Nat.cast_nonneg (α:=ℝ) R]

lemma smooth_numeric {x D L M : ℝ} (hx : 0 ≤ x) (hl : 0 < L) (hd : L^4 ≤ D)
    (hm : M ≤ L^2) (hn : 0 ≤ M) : x/D*M ≤ x/L^2 := by
  calc
    _ ≤ x/L^4 * L^2 := mul_le_mul
      (div_le_div_of_nonneg_left hx (by positivity) hd) hm hn (by positivity)
    _ = _ := by field_simp

set_option maxRecDepth 4096 in
lemma smooth_small :
    ∀ᶠ R : ℕ in atTop,
      ((smoothSet (sizeR R) (levelR R ^ 1000)).card : ℝ) ≤
        (sizeR R:ℝ) / (Real.log (sizeR R))^2 := by
  let C := Real.exp (2*50 * Real.exp 50) * Real.exp 4
  filter_upwards [loglog_upper, log_size_top.eventually (eventually_ge_atTop (2*C)),
    log_size_top.eventually (eventually_ge_atTop 1)] with R hu hc h1
  let Z := levelR R ^ 1000
  let X := sizeR R
  have hv := level_ge R
  have hz : 2 ≤ Z := hv.trans (Nat.le_self_pow (by decide) _)
  have hx : 1 ≤ X := Nat.one_le_pow _ _ (by omega : 0 < levelR R)
  have he : Real.log X = (R+1:ℝ) * Real.log Z := by
    change Real.log (sizeR R) = _
    rw [(log_sizes R).2]
    unfold exponentR Z
    rw [Nat.cast_pow,Real.log_pow]
    push_cast; ring
  have h50 : 50 ≤ Real.log Z := by
    have h := Real.log_le_log (by norm_num : (0:ℝ) < 2) (by exact_mod_cast hv : (2:ℝ) ≤ levelR R)
    unfold Z; rw [Nat.cast_pow,Real.log_pow]; norm_num; linarith [Real.log_two_gt_d9]
  let t := 50 / Real.log Z
  have ht : t ≤ 1 := (div_le_one (by linarith : 0 < Real.log Z)).mpr h50
  have htZ : t * Real.log Z = 50 := div_mul_cancel₀ _ (by linarith)
  have hx0 : 0 < Real.log X := by change 0 < Real.log (sizeR R); linarith
  have htX : Real.log X ^ 4 ≤ Real.exp (t * Real.log X) := by
    apply (Real.log_le_iff_le_exp (by positivity)).mp
    rw [Real.log_pow,show t*Real.log X = (R+1:ℝ)*50 by rw [he,mul_left_comm,htZ]]
    norm_num
    change Real.log (Real.log X) ≤ _ at hu
    linarith [Nat.cast_nonneg (α:=ℝ) R]
  have hxZ : Real.log Z ≤ Real.log X := by rw [he]; nlinarith [Nat.cast_nonneg (α:=ℝ) R]
  have hm : C * (1 + Real.log Z) ≤ (Real.log X)^2 := by
    change 2*C ≤ Real.log X at hc
    have : 0 ≤ C := by unfold C; positivity
    nlinarith
  refine (smooth_estimate (by norm_num : (0:ℝ) < 50) hx hz ht htZ).trans ?_
  rw [← mul_assoc (Real.exp _) (Real.exp 4)]
  change (X:ℝ) / Real.exp (t * Real.log X) * (C * (1+Real.log Z)) ≤ X / (Real.log X)^2
  exact smooth_numeric (Nat.cast_nonneg X) hx0 htX hm
    (mul_nonneg (by unfold C; positivity) (by linarith))
