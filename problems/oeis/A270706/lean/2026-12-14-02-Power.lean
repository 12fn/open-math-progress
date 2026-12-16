import Pairs

namespace A270706

open Real Finset

lemma prod_dvd_factorial {s : Finset ℕ} (B : ℕ) (hs : ∀ p ∈ s, p.Prime) :
    (∏ p ∈ s, p^(B/p)) ∣ B.factorial := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert p s hps ih =>
    have hp := hs p (mem_insert_self ..)
    have hq : ∀ q ∈ s, q.Prime := fun q h => hs q (mem_insert_of_mem h)
    rw [prod_insert hps]
    have hc : (p^(B/p)).Coprime (∏ q ∈ s, q^(B/q)) := by
      apply Nat.Coprime.prod_right
      intro q h
      exact Nat.Coprime.pow _ _ ((Nat.coprime_primes hp (hq q h)).mpr (by
        intro e; exact hps (e.symm ▸ h)))
    refine hc.mul_dvd_of_dvd_of_dvd ?_ (ih hq)
    refine dvd_trans ?_ (Nat.factorial_dvd_factorial (Nat.mul_div_le B p))
    rw [hp.pow_dvd_iff_le_factorization (Nat.factorial_ne_zero _),
      Nat.factorization_factorial_mul hp]
    omega

lemma sum_prime_logs {s : Finset ℕ} {B : ℕ} (hB : 1 ≤ B)
    (hs : ∀ p ∈ s, p.Prime ∧ p ≤ B) :
    (∑ p ∈ s, log p / p) ≤ 2*log B := by
  have hb : (0:ℝ) < B := by exact_mod_cast hB
  have hle := (Nat.le_of_dvd (Nat.factorial_pos B)
    (prod_dvd_factorial B (s := s) (fun p h => (hs p h).1))).trans (Nat.factorial_le_pow B)
  have he : (∏ p ∈ s, (p:ℝ)^(B/p)) ≤ (B:ℝ)^B := by exact_mod_cast hle
  have hpos (p : ℕ) (h : p ∈ s) : 0 < (p:ℝ)^(B/p) := by
    have := (hs p h).1.pos
    positivity
  have hh := Real.log_le_log (prod_pos hpos) he
  rw [Real.log_prod (fun p h => (hpos p h).ne'),Real.log_pow] at hh
  apply le_of_mul_le_mul_left _ hb
  rw [mul_sum]
  calc
    _ ≤ ∑ p ∈ s, 2*log ((p:ℝ)^(B/p)) := by
      refine sum_le_sum fun p h => ?_
      obtain ⟨hp,hpB⟩ := hs p h
      have hp' : (1:ℝ) ≤ p := by exact_mod_cast hp.one_lt.le
      have hp0 : (0:ℝ) < p := by linarith
      have hl : B ≤ 2*(B/p)*p := by
        have h1 := Nat.mod_lt B hp.pos
        have h2 := Nat.div_add_mod B p
        have h3 : 1 ≤ B/p := (Nat.le_div_iff_mul_le hp.pos).mpr (by simpa)
        nlinarith
      have hl' : (B:ℝ) / p ≤ 2*(B/p:ℕ) := by
        rw [div_le_iff₀ hp0]
        exact_mod_cast hl
      rw [Real.log_pow]
      convert mul_le_mul_of_nonneg_right hl' (Real.log_nonneg hp') using 1 <;> ring
    _ ≤ _ := by rw [← mul_sum]; linarith


noncomputable def weight (B : ℕ) (s : Finset ℕ) : ℝ :=
  1 + log B + ∑ p ∈ s, log p/p

def Window (B : ℕ) (s : Finset ℕ) : Prop :=
  7 ≤ B ∧ ∀ p ∈ s, p.Prime ∧ 7 ≤ p ∧ p ≤ B

lemma log_large {p : ℕ} (hp : 7 ≤ p) : 1 ≤ log p := by
  have hp' : (7:ℝ) ≤ p := by exact_mod_cast hp
  rw [Real.le_log_iff_exp_le (by linarith : (0:ℝ) < p)]
  linarith [Real.exp_one_lt_three]

lemma weight_bounds {B : ℕ} {s : Finset ℕ} (hw : Window B s) :
    1 + log B ≤ weight B s ∧ weight B s ≤ 4*log B := by
  unfold weight
  have hb := hw.1
  constructor
  · refine le_add_of_nonneg_right (sum_nonneg fun p h => ?_)
    apply div_nonneg _ (by positivity)
    exact (by linarith [log_large (hw.2 p h).2.1])
  · have h := sum_prime_logs (B := B) (s := s) (by omega)
      (fun p h => ⟨(hw.2 p h).1,(hw.2 p h).2.2⟩)
    linarith [log_large hb]

lemma weight_step {B p : ℕ} {s : Finset ℕ} (hw : Window B (insert p s))
    (hs : Window p s) (hne : p ∉ s) :
    weight p s * (1+1/(4*(p:ℝ))) ≤ weight B (insert p s) := by
  have hp := hs.1
  have hp' : (0:ℝ) < p := by positivity
  have h := Real.log_le_log hp' (show (p:ℝ) ≤ B by
    exact_mod_cast (hw.2 p (mem_insert_self ..)).2.2)
  have he : weight p s * (1/(4*(p:ℝ))) ≤ log p/p := by
    field_simp
    linarith [(weight_bounds hs).2]
  rw [mul_add,mul_one]
  unfold weight at *
  rw [sum_insert hne]
  linarith


noncomputable def err (W L : ℝ) : ℝ := 4*(256*W/L)^128

lemma err_nonneg (W L : ℝ) : 0 ≤ err W L := by
  unfold err
  positivity

lemma err_base {W N : ℝ} (hw : 1 ≤ W) (hn : 1 ≤ N) :
    1 ≤ N * err W (1+log N) := by
  have hn0 : 0 < N := by linarith
  have hl := log_nonneg hn
  have hl' : 0 < 1 + log N := by linarith
  let t := N^((↑(128:ℕ):ℝ)⁻¹)
  have ht := Real.rpow_inv_natCast_pow hn0.le (by decide : (128:ℕ) ≠ 0)
  have ht' : 0 < t := Real.rpow_pos_of_pos hn0 _
  have hle := Real.log_le_sub_one_of_pos ht'
  have htlog : log t = (1/128)*log N := by unfold t; rw [Real.log_rpow hn0]; norm_num
  rw [htlog] at hle
  have h : 1 ≤ t * (256*W/(1+log N)) := by
    rw [← mul_div_assoc,le_div_iff₀ hl']
    nlinarith
  have h1 := one_le_pow₀ h (n := 128)
  rw [mul_pow,show t^128=N from ht] at h1
  unfold err
  linarith

lemma err_step {w W p L : ℝ} (hw : 0 ≤ w) (hp : 7 ≤ p) (hL : 0 < L)
    (h : w*(1+1/(4*p)) ≤ W) :
    (1+32/p)*err w L ≤ err W L := by
  have hp0 : 0 < p := by linarith
  have hb : 1 + 32/p ≤ (1+1/(4*p))^128 := by
    have h1 := one_add_mul_le_pow (a := 1/(4*p)) (by
      have : (0:ℝ) < 1/(4*p) := by positivity
      linarith) 128
    rw [show (↑(128:ℕ):ℝ) * (1/(4*p)) = 32/p by push_cast; ring] at h1
    exact h1
  calc
    _ ≤ (1+1/(4*p))^128*err w L := mul_le_mul_of_nonneg_right hb (err_nonneg ..)
    _ = 4*((1+1/(4*p))*(256*w/L))^128 := by unfold err; rw [mul_pow,mul_left_comm]
    _ ≤ _ := by
      apply mul_le_mul_of_nonneg_left _ (by norm_num)
      apply pow_le_pow_left₀ (by positivity)
      rw [← mul_div_assoc]
      exact div_le_div_of_nonneg_right (by linarith) hL.le


lemma err_shift {w L d : ℝ} (hd : 0 ≤ d) (hL : 256*d < L) :
    err w (L-d) ≤ 2*err w L := by
  have hL0 : 0 < L := by linarith
  have hld : 0 < L-d := by linarith
  have hh : 1 ≤ 2*((L-d)/L)^128 := by
    have h0 : d/L < 1/256 := by rw [div_lt_iff₀ hL0]; linarith
    have h1 := one_add_mul_le_pow (a := -(d/L)) (by linarith) 128
    rw [show (L-d)/L = 1 + -(d/L) by field_simp; ring]
    norm_num only [Nat.cast_ofNat] at h1
    linarith
  refine le_trans (le_mul_of_one_le_left (err_nonneg ..) hh) ?_
  rw [mul_assoc]
  apply le_of_eq
  unfold err
  rw [mul_left_comm (((L-d)/L)^128),← mul_pow,
    show (L-d)/L * (256*w/(L-d)) = 256*w/L by field_simp]

lemma error_factor {p t f F : ℝ} (hp : 7 ≤ p) (ht : 0 ≤ t) (htp : t*p ≤ 4)
    (hf : 0 ≤ f) (hF : (1+32/p)*f ≤ F) :
    (1+2*t)*f ≤ (1-t)*F ∧ (4 ≤ F → 1+f ≤ (1-t)*(1+F)) := by
  have ht7 : 7*t ≤ 4 := by nlinarith
  have ht1 : 0 < 1-t := by linarith
  have hp0 : 0 < p := by linarith
  have h : 1+2*t ≤ (1-t)*(1+32/p) := by
    field_simp
    linarith
  have h1 := (mul_le_mul_of_nonneg_right h hf).trans
    (by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left hF ht1.le :
      (1-t)*(1+32/p)*f ≤ (1-t)*F)
  refine ⟨h1,fun h4 => ?_⟩
  by_cases hh : 1 ≤ 2*f
  · nlinarith
  · nlinarith [mul_le_mul_of_nonneg_left h4 ht1.le]


lemma density_pos {s : Finset ℕ} (hs : admissible s) (n : ℕ) :
    0 < density n s := by
  apply prod_pos
  intro p h
  obtain ⟨hp,h5⟩ := hs p h
  rw [sub_pos, div_lt_one (by positivity : (0:ℝ)<p)]
  exact_mod_cast lt_of_le_of_lt (roots_bound hp h5) h5

lemma step_short {a b T t f F : ℝ} (ha : 0 ≤ a) (hab : a ≤ b)
    (hT : 0 ≤ T) (ht : 0 ≤ 1-t) (hF : 4 ≤ F)
    (hb : |b-T| ≤ T*f) (he : 1+f ≤ (1-t)*(1+F)) :
    |a - T*(1-t)| ≤ T*(1-t)*F := by
  rw [abs_le]
  constructor
  · have := mul_le_mul_of_nonneg_left hF (mul_nonneg hT ht)
    linarith [mul_nonneg hT ht]
  · linarith [(abs_le.mp hb).2,mul_le_mul_of_nonneg_left he hT]

lemma step_long {a b T p f F : ℝ} (s : Finset ℕ) (g : ℕ → ℝ)
    (hT : 0 ≤ T) (hb : |b-T| ≤ T*f)
    (hg : ∀ i ∈ s, |g i - T/p| ≤ T/p*(2*f))
    (ha : a + ∑ j ∈ s, g j = b)
    (he : (1+2*((s.card:ℝ)/p))*f ≤ (1-(s.card:ℝ)/p)*F) :
    |a - T*(1-(s.card:ℝ)/p)| ≤ T*(1-(s.card:ℝ)/p)*F := by
  have h : |∑ i ∈ s, (g i-T/p)| ≤ (s.card:ℝ)*(T/p*(2*f)) := by
    refine (Finset.abs_sum_le_sum_abs ..).trans ?_
    simpa [nsmul_eq_mul] using sum_le_sum hg
  have h1 : a - T*(1-(s.card:ℝ)/p) = b-T-∑ i ∈ s, (g i-T/p) := by
    rw [sum_sub_distrib,sum_const,nsmul_eq_mul,← ha]
    ring
  rw [h1]
  refine (abs_sub ..).trans ((add_le_add hb h).trans ?_)
  convert mul_le_mul_of_nonneg_left he hT using 1 <;> ring
end A270706

