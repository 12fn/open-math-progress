import Repeated
namespace A270706.Sift
open Finset Real Filter
open ArithmeticFunction hiding log id
open scoped ArithmeticFunction
noncomputable section

def badOrder (m p : ℕ) := if chi p = -1 then m.factorization p else 0
def badCount (m : ℕ) := ∑ p ∈ m.primeFactors, badOrder m p
lemma bad_even {m : ℕ} (hm : m%8 = 1) : Even (badCount m) := by
  have hm0 : m ≠ 0 := by omega
  let h : ℕ →* ℤ := ⟨⟨chi,by decide⟩,chi_mul⟩
  have h1 : ∏ p ∈ m.primeFactors, p^(m.factorization p) = m := Nat.prod_factorization_pow_eq_self hm0
  apply (neg_one_pow_eq_one_iff_even (by norm_num : (-1:ℤ) ≠ 1)).mp
  rw [badCount,←prod_pow_eq_pow_sum]
  calc
    _ = ∏ p ∈ m.primeFactors, h (p^(m.factorization p)) := by
      refine prod_congr rfl fun p hp => ?_
      obtain ⟨hp,hd,_⟩ := Nat.mem_primeFactors.mp hp
      have hp2 := hp.eq_two_or_odd
      have hp1 : p%2 = 1 := hp2.resolve_left (by intro he;rw [he] at hd;omega)
      have hh : chi p = 1 ∨ chi p = -1 := by unfold chi;split_ifs <;> omega
      rw [map_pow]
      change (-1:ℤ)^(badOrder m p) = chi p ^ _
      rcases hh with h1 | h1 <;> simp [badOrder,h1]
    _ = 1 := by
      rw [←map_prod,h1]
      change chi m = _
      simp [chi,hm]

lemma log_factorization {m : ℕ} (hm : 0 < m) :
    ∑ p ∈ m.primeFactors, (m.factorization p:ℝ)*log p = log m := by
  have h : ∏ p ∈ m.primeFactors, p^(m.factorization p) = m := Nat.prod_factorization_pow_eq_self hm.ne'
  have he := congrArg (fun x : ℕ => log x) h
  have hx (p) (hp : p ∈ m.primeFactors) : (p:ℝ)^m.factorization p ≠ 0 := by
    have := (Nat.mem_primeFactors.mp hp).1.pos; positivity
  simp only [Nat.cast_prod,Nat.cast_pow,Real.log_prod hx,Real.log_pow] at he
  exact he

lemma local_tax {m t : ℕ} (ht : 1 < t)
    (h : ∀ p ∈ m.primeFactors, Inert p → t^4 < p ∧ 5 < p)
    (hr : ∀ p ∈ excess t 168, ¬p^2 ∣ m)
    {p : ℕ} (hp : p ∈ m.primeFactors) :
    (badOrder m p:ℝ) ≤ (m.factorization p:ℝ)*log p/(168*log t) +
      if p ∈ excess t 168 then fee t p else 0 := by
  obtain ⟨hp0,hd,hm⟩ := Nat.mem_primeFactors.mp hp
  have h1 : 0 < log t := Real.log_pos (by exact_mod_cast ht)
  have h2 := Real.log_nonneg (show (1:ℝ) ≤ p by exact_mod_cast hp0.pos)
  have h3 : 0 ≤ if p ∈ excess t 168 then fee t p else 0 := by
    split
    · rename_i he; exact log_scale ht le_rfl he
    · exact le_rfl
  unfold badOrder
  split
  · rename_i hc
    have hi : Inert p := ⟨hp0,by unfold chi at hc;split_ifs at hc; omega⟩
    obtain ⟨h4,h5⟩ := h p (Nat.mem_primeFactors.mpr ⟨hp0,hd,hm⟩) hi
    by_cases hle : p ≤ t^168
    · have he := excess_spec.mpr ⟨hle,hi,h5,h4⟩
      have h6 : 1 ≤ m.factorization p := (hp0.pow_dvd_iff_le_factorization hm).mp (by simpa)
      have h7 := (hp0.pow_dvd_iff_le_factorization hm).not.mp (hr p he)
      rw [if_pos he,show m.factorization p = 1 by omega,Nat.cast_one,one_mul,fee]
      linarith
    · have h4 := Real.log_le_log (by positivity : (0:ℝ) < (t:ℝ)^168)
        (show (t:ℝ)^168 ≤ p by exact_mod_cast le_of_not_ge hle)
      rw [Real.log_pow] at h4
      norm_num at h4
      apply le_add_of_le_of_nonneg _ h3
      rw [le_div_iff₀ (by positivity)]
      exact mul_le_mul_of_nonneg_left h4 (by positivity)
  · push_cast; positivity


lemma order_bound {n i t m : ℕ} (ht : 1 < t) (hm : 0 < m) (hle : m ≤ t^900)
    (he : shift n (i+1) = m)
    (h : ∀ p ∈ m.primeFactors, Inert p → t^4 < p ∧ 5 < p)
    (hr : ∀ p ∈ excess t 168, ¬p^2 ∣ m) (hh : charge n t i < 33/5) :
    badCount m ≤ 10 := by
  have hb := sum_le_sum (s := m.primeFactors) fun p hp => local_tax ht h hr hp
  rw [sum_add_distrib,←sum_div,log_factorization hm,←Nat.cast_sum,←badCount,←sum_filter] at hb
  have h1 : m.primeFactors.filter (fun p => p ∈ excess t 168) ⊆
      (excess t 168).filter (fun p : ℕ => (p:ℤ) ∣ shift n (i+1)) := by
    intro p hp
    obtain ⟨ha,hb⟩ := mem_filter.mp hp
    refine mem_filter.mpr ⟨hb,?_⟩
    rw [he]
    exact_mod_cast (Nat.mem_primeFactors.mp ha).2.1
  rw [charge,←sum_filter] at hh
  have hc := (sum_le_sum_of_subset_of_nonneg h1 (f := fee t)
    (fun p hp _ => log_scale ht le_rfl (mem_filter.mp hp).1)).trans_lt hh
  have h2 : 0 < log t := Real.log_pos (by exact_mod_cast ht)
  have h3 := Real.log_le_log (by positivity : 0 < (m:ℝ))
    (show (m:ℝ) ≤ (t:ℝ)^900 by exact_mod_cast hle)
  rw [Real.log_pow] at h3
  push_cast at h3
  have h4 : log m/(168*log t) ≤ 900/168 := by rw [div_le_iff₀ (by positivity)];linarith
  have h5 : badCount m < 12 := by exact_mod_cast (by linarith : (badCount m:ℝ) < 12)
  have h6 := shift_mod n (i+1)
  obtain ⟨v,hv⟩ := bad_even (show m%8 = 1 by omega)
  omega

lemma good_index {n t i a : ℕ} (ht : 1 < t)
    (hn : extent t ^ 4 < n) (hu : 8*n+1 ≤ t^900)
    (hi : i ∈ light n t a \ repeats n t) (hz : (shift n (i+1) : ZMod 5) ≠ 0) :
    badCount (shift n (i+1)).toNat ≤ 10 := by
  let m := (shift n (i+1)).toNat
  obtain ⟨hi,hr⟩ := mem_sdiff.mp hi
  obtain ⟨hs,hh⟩ := mem_filter.mp hi
  obtain ⟨hX,_,ha⟩ := mem_survivors.mp hs
  have hm := positive_window hn hX
  have he : shift n (i+1) = m := by unfold m;omega
  have hl : m ≤ t^900 := by
    have hh : 0 ≤ 4*((i:ℤ)+1)^3*(i+1+1) := by positivity
    unfold shift at he
    omega
  apply order_bound ht (by unfold m;omega : 0 < m) hl he _ _ hh
  · intro p hp hpi
    have hd : (p:ℤ) ∣ shift n (i+1) := by rw [he];exact_mod_cast (Nat.mem_primeFactors.mp hp).2.1
    have hx := outside ha hz hpi hd
    have hp5 : 5 ≤ p := by obtain ⟨_,h⟩ := hpi;omega
    refine ⟨hx,lt_of_le_of_ne hp5 ?_⟩
    intro e
    rw [←e] at hd
    exact hz ((ZMod.intCast_zmod_eq_zero_iff_dvd _ 5).mpr hd)
  · intro p hp hd
    apply hr
    refine mem_biUnion.mpr ⟨p,hp,mem_filter.mpr ⟨mem_range.mpr hX,?_⟩⟩
    rw [he]
    exact_mod_cast hd

end
end A270706.Sift
