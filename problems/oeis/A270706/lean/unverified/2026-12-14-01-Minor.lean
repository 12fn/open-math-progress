import Singular
namespace A270706.Fine
open Finset Real Filter
noncomputable section

def rad (q : ℕ) := ∏ p ∈ q.primeFactors, p

lemma rad_pos (q : ℕ) : 0 < rad q :=
  prod_pos fun _ h => (Nat.mem_primeFactors.mp h).1.pos

lemma rad_mult {a b : ℕ} (ha : 0 < a) (hb : 0 < b) (hc : a.Coprime b) :
    rad (a*b) = rad a * rad b := by
  rw [rad,Nat.primeFactors_mul ha.ne' hb.ne',prod_union hc.disjoint_primeFactors]
  rfl

lemma rad_pp {p : ℕ} (hp : p.Prime) (k : ℕ) : rad (p^(k+1)) = p := by
  simp [rad,Nat.primeFactors_prime_pow (Nat.succ_ne_zero _) hp]

lemma abundance {C ε : ℝ} (hc : 1 ≤ C) (he : 0 < ε) :
    ∃ A : ℝ, 1 ≤ A ∧ ∀ n : ℕ, 0 < n → C^n.primeFactors.card ≤ A*(n:ℝ)^ε := by
  have h := (tendsto_rpow_atTop he).comp (tendsto_natCast_atTop_atTop (R := ℝ))
  obtain ⟨T,hT⟩ := eventually_atTop.mp (h.eventually (eventually_ge_atTop C))
  refine ⟨C^T,one_le_pow₀ hc,fun n hn => ?_⟩
  have aux (s : Finset ℕ) (hs : ∀ p ∈ s, 0 < p) :
      C^s.card ≤ C^(s ∩ range T).card * ((∏ p ∈ s, p : ℕ):ℝ)^ε := by
    induction s using Finset.induction_on with
    | empty => simp
    | @insert p s hps ih =>
      have hp := hs p (mem_insert_self ..)
      specialize ih (fun r hr => hs r (mem_insert_of_mem hr))
      have hc0 : 0 ≤ C := by linarith
      rw [card_insert_of_notMem hps,pow_succ',prod_insert hps,Nat.cast_mul,
        Real.mul_rpow (by positivity) (by positivity)]
      by_cases ht : p < T
      · rw [insert_inter_of_mem (mem_range.mpr ht),
          card_insert_of_notMem (fun e => hps (mem_inter.mp e).1),pow_succ']
        have h1 : 1 ≤ (p:ℝ)^ε := Real.one_le_rpow (by exact_mod_cast hp) he.le
        apply (mul_le_mul_of_nonneg_left ih hc0).trans
        rw [←mul_assoc]
        gcongr
        exact le_mul_of_one_le_left (by positivity) h1
      rw [insert_inter_of_notMem (mt mem_range.mp ht),mul_left_comm]
      exact mul_le_mul (show C ≤ (p:ℝ)^ε from hT p (le_of_not_gt ht)) ih
        (by positivity) (by positivity)
  apply (aux n.primeFactors (fun p hp => (Nat.mem_primeFactors.mp hp).1.pos)).trans
  have hsub : (n.primeFactors ∩ range T).card ≤ T := by
    simpa using card_le_card (inter_subset_right (s₁ := n.primeFactors) (s₂ := range T))
  have hc0 : 0 ≤ C := by linarith
  have hle := Nat.le_of_dvd hn (Nat.prod_primeFactors_dvd n)
  gcongr

lemma poly_exp {ε : ℝ} (he : 0 < ε) :
    ∃ A : ℝ, 1 ≤ A ∧ ∀ k : ℕ, (k:ℝ)+1 ≤ A*(2^k:ℝ)^ε := by
  have hh := (isLittleO_pow_const_const_pow_of_one_lt (R := ℝ) 1
    (Real.one_lt_rpow (by norm_num : (1:ℝ)<2) he)).bound (by norm_num : (0:ℝ)<1)
  obtain ⟨T,hT⟩ := eventually_atTop.mp hh
  refine ⟨T+2,by linarith [Nat.cast_nonneg (α := ℝ) T],fun k => ?_⟩
  have hk : 1 ≤ (2^k:ℝ)^ε := Real.one_le_rpow (one_le_pow₀ (by norm_num)) he.le
  rcases le_or_gt T k with h|h
  · have ht := hT k h
    rw [pow_one,one_mul,Real.norm_eq_abs,Real.norm_eq_abs,Nat.abs_cast,
      abs_of_nonneg (by positivity),←Real.rpow_mul_natCast (by norm_num),mul_comm ε,
      Real.rpow_natCast_mul (by norm_num)] at ht
    nlinarith [Nat.cast_nonneg (α := ℝ) T]
  · have hh : (k:ℝ) < T := by exact_mod_cast h
    nlinarith

lemma factor_size {n : ℕ} (hn : 0 < n) {A ε : ℝ} (ha : 1 ≤ A) (he : 0 < ε)
    (hc : ∀ k : ℕ, (k:ℝ)+1 ≤ A*(2^k:ℝ)^ε) :
    (n.divisors.card:ℝ) ≤ A^n.primeFactors.card * (n:ℝ)^ε := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases h1 : n = 1
    · simp [h1]
    obtain ⟨p,k,r,hp,hd,rfl,_⟩ := top_power (show 1 < n by omega)
    have hr := Nat.pos_of_mul_pos_left hn
    have hp0 := hp.pos
    have hl := one_lt_pow₀ hp.one_lt (Nat.succ_ne_zero k)
    have hpr : p ∉ r.primeFactors :=
      fun h => hp.coprime_iff_not_dvd.mp hd (Nat.mem_primeFactors.mp h).2.1
    specialize ih r (lt_mul_of_one_lt_left hr hl) hr
    rw [Nat.primeFactors_mul (by positivity) hr.ne',Nat.primeFactors_prime_pow (by omega) hp,
      singleton_union,card_insert_of_notMem hpr,pow_succ' A,
      (hd.pow_left (k+1)).card_divisors_mul, Nat.divisors_prime_pow hp,card_map,card_range,
      Nat.cast_mul,Nat.cast_mul,Real.mul_rpow (by positivity) (by positivity),mul_mul_mul_comm A,
      Nat.cast_add _ 1,Nat.cast_one,Nat.cast_pow]
    apply mul_le_mul _ ih (by positivity) (by have : 0 < A := (by linarith);positivity)
    apply (hc (k+1)).trans
    have ht : (2:ℝ) ≤ p := by exact_mod_cast hp.two_le
    have ha' : 0 < A := by linarith
    gcongr

theorem divisor_growth {ε : ℝ} (he : 0 < ε) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ n : ℕ, 0 < n → (n.divisors.card:ℝ) ≤ C*(n:ℝ)^ε := by
  obtain ⟨A,hA,hc⟩ := poly_exp (half_pos he)
  obtain ⟨C,hC,hb⟩ := abundance hA (half_pos he)
  refine ⟨C,hC,fun n hn => ?_⟩
  apply (factor_size hn hA (half_pos he) hc).trans
  apply (mul_le_mul_of_nonneg_right (hb n hn) (by positivity : (0:ℝ) ≤ (n:ℝ)^(ε/2))).trans
  rw [mul_assoc,←Real.rpow_add (by positivity),add_halves]

lemma rad_weight (n : ℕ) {q : ℕ} (hq : 0 < q) :
    |coeffMean n q| * rad q ≤ (16:ℝ)^q.primeFactors.card := by
  induction q using Nat.strong_induction_on with
  | h q ih =>
    by_cases h1 : q = 1
    · simp [h1,rad,(coeffMean_mult n).1]
    obtain ⟨p,k,r,hp,hd,rfl,_⟩ := top_power (show 1 < q by omega)
    have hr := Nat.pos_of_mul_pos_left hq
    have hp0 := hp.pos
    have hl := one_lt_pow₀ hp.one_lt (Nat.succ_ne_zero k)
    have hpr : p ∉ r.primeFactors :=
      fun h => hp.coprime_iff_not_dvd.mp hd (Nat.mem_primeFactors.mp h).2.1
    specialize ih r (lt_mul_of_one_lt_left hr hl) hr
    rw [Nat.primeFactors_mul (by positivity) hr.ne',Nat.primeFactors_prime_pow (by omega) hp,
      singleton_union,card_insert_of_notMem hpr,pow_succ' (16:ℝ),rad_mult (by positivity) hr
      (hd.pow_left _),rad_pp hp,Nat.cast_mul,(coeffMean_mult n).2 _ _ (hd.pow_left _),
      abs_mul,mul_mul_mul_comm]
    exact mul_le_mul ((le_div_iff₀ (by positivity)).mp (coarse_bound hp n k).1)
      ih (by positivity) (by norm_num)

end
end A270706.Fine
