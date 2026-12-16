import Aweight
namespace OMA.A277312
open Finset Filter Real ArithmeticFunction

open scoped Classical in
noncomputable def primeMass (S : ℕ → Prop) (R : ℕ) : ℝ :=
  ∑ q ∈ (Nat.primesLE (sizeR R)).filter S, 1 / (q:ℝ)

open scoped Classical in
noncomputable def occ (S : ℕ → Prop) (k : ℕ) : ℕ :=
  (k.primeFactors.filter S).card

lemma Regular.imp {P Q : ℕ → ℕ → Prop} (hp : Regular P)
    (h : ∀ᶠ R : ℕ in atTop, ∀ p, Nat.Prime p → scale p = R → P R p → Q R p) :
    Regular Q := by
  obtain ⟨s,hs,ht⟩ := hp
  refine ⟨s,hs,?_⟩
  filter_upwards [ht,h] with R h' hR p hp he Y hY hy hnot
  exact hR p hp he (h' p hp he Y hY hy hnot)

lemma Regular.imp_all {P Q : ℕ → ℕ → Prop} (hp : Regular P)
    (h : ∀ R p, Nat.Prime p → scale p = R → P R p → Q R p) : Regular Q :=
  hp.imp (Eventually.of_forall h)

lemma occ_regular (S : ℕ → ℕ → Prop) (t : ℝ) (ht : t ≤ 1) :
    Regular fun R p => ∀ k < p^2, k - carmichael k = p →
      (occ (S R) k:ℝ) * t ≤
        (Real.exp t - 1) * primeMass (S R) R + 10 * Real.log R + 1 := by
  classical
  let f (R q : ℕ) := if S R q then t else 0
  apply (additive_regular f (by intro R q; unfold f; split <;> linarith)).imp_all
  intro R p _ _ h k hk he
  have hd : drift R (f R) = (Real.exp t - 1) * primeMass (S R) R := by
    unfold drift primeMass
    rw [sum_filter,mul_sum]
    apply sum_congr rfl
    intro q hq
    unfold f
    by_cases h : S R q <;> simp [h,div_eq_mul_inv]
    ring
  have hh := h k hk he
  rw [hd] at hh
  unfold f at hh
  rw [← sum_filter,sum_const,nsmul_eq_mul] at hh
  exact hh

theorem occ_lower (S : ℕ → ℕ → Prop) :
    Regular fun R p => ∀ k < p^2, k - carmichael k = p →
      primeMass (S R) R / 2 ≤ (occ (S R) k:ℝ) + 10 * Real.log R + 1 := by
  apply (occ_regular S (-1) (by norm_num)).imp_all
  intro R p _ _ h k hk he
  have h1 : Real.exp (-1) ≤ 1/2 := by
    rw [Real.exp_neg,← one_div (Real.exp 1)]
    exact one_div_le_one_div_of_le (by norm_num) (by linarith [Real.exp_one_gt_d9])
  have h0 : 0 ≤ primeMass (S R) R := by unfold primeMass; exact sum_nonneg fun _ _ => by positivity
  linarith only [mul_le_mul_of_nonneg_right h1 h0,h k hk he]

lemma primeMass_without {P : ℕ → ℕ → Prop} (h : Summable (badWeight P)) (S : ℕ → Prop)
    (R : ℕ) :
    primeMass S R - (∑' q, badWeight P q) ≤
      primeMass (fun q => S q ∧ P (scale q) q) R := by
  classical
  rw [sub_le_iff_le_add]
  let s := Nat.primesLE (sizeR R)
  refine le_trans ?_ (add_le_add_right
    (h.sum_le_tsum s (fun q _ => by unfold badWeight; split <;> positivity)) _)
  unfold primeMass
  rw [sum_filter,sum_filter,← sum_add_distrib]
  apply sum_le_sum
  intro q hq
  have hp := (Nat.mem_primesLE.mp hq).2
  unfold badWeight
  by_cases h : P (scale q) q <;> by_cases hs : S q <;> simp [h,hs,hp]

lemma log_error {c : ℝ} (hc : 0 < c) (D : ℝ) :
    ∀ᶠ R : ℕ in atTop, 10 * Real.log R + D ≤ c * R := by
  have h := Real.isLittleO_log_id_atTop.bound (by positivity : 0 < c/20)
  filter_upwards [tendsto_natCast_atTop_atTop.eventually h,
    (tendsto_natCast_atTop_atTop (R := ℝ)).eventually (eventually_ge_atTop (2*D/c))] with R hh hl
  rw [Real.norm_eq_abs,Real.norm_eq_abs,id_eq,abs_of_nonneg (Nat.cast_nonneg R : (0:ℝ) ≤ R)] at hh
  rw [div_le_iff₀ hc] at hl
  linarith [le_abs_self (Real.log R)]

#print axioms occ_lower

open OMA.TotientPrimePairs in
lemma prime_mass_upper {X : ℕ} (hx : 2 ≤ X) :
    (∑ p ∈ Nat.primesLE X, 1 / (p:ℝ)) ≤ Real.log (1+Real.log X) + 6 := by
  refine le_trans ?_ (sum_singlePrimeWeight_le hx)
  apply sum_le_sum
  intro p hp
  have h : 0 < p-1 := by have := (Nat.mem_primesLE.mp hp).2.one_lt; omega
  rw [one_div,singlePrimeWeight]
  exact inv_anti₀ (by positivity) (by exact_mod_cast Nat.sub_le p 1)

lemma prime_mass_scale :
    ∀ᶠ R : ℕ in atTop, (∑ p ∈ Nat.primesLE (sizeR R), 1 / (p:ℝ)) ≤ 5*R + 7 := by
  filter_upwards [loglog_upper,log_size_top.eventually (eventually_ge_atTop 1),
    size_tendsto.eventually (eventually_ge_atTop 2)] with R hu hl hx
  have h := Real.log_le_log (by positivity : 0 < 1 + Real.log (sizeR R))
    (show 1+Real.log (sizeR R) ≤ 2*Real.log (sizeR R) by linarith)
  rw [Real.log_mul (by norm_num) (by linarith)] at h
  linarith [Real.log_two_lt_d9,prime_mass_upper hx]

lemma size_mono : Monotone sizeR := by
  intro a b h
  have hl : levelR a ≤ levelR b := by unfold levelR; gcongr <;> norm_num
  have ha : 1 ≤ levelR a := by have := level_ge a; omega
  unfold sizeR exponentR
  gcongr <;> omega

lemma primeMass_above (S : ℕ → Prop) (n R : ℕ) :
    primeMass S R - (∑ q ∈ Nat.primesLE (sizeR n), 1 / (q:ℝ)) ≤
      primeMass (fun q => n < scale q ∧ S q) R := by
  classical
  rw [sub_le_iff_le_add]
  let s := (Nat.primesLE (sizeR R)).filter (fun q => S q ∧ scale q ≤ n)
  have hsub : s ⊆ Nat.primesLE (sizeR n) := by
    intro q hq
    obtain ⟨hm,_,hn⟩ := mem_filter.mp hq
    have h := (scale_le q).trans (size_mono hn)
    exact Nat.mem_primesLE.mpr ⟨by omega,(Nat.mem_primesLE.mp hm).2⟩
  refine le_trans ?_ (add_le_add_right
    (sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => by positivity) _)
  unfold primeMass s
  rw [sum_filter,sum_filter,sum_filter,← sum_add_distrib]
  apply sum_le_sum
  intro q _
  rcases lt_or_ge n (scale q) with h | h
  · simp [h,h.not_ge]
  · simp [h,h.not_gt]

def child (l R : ℕ) (P : ℕ → ℕ → Prop) (q : ℕ) :=
  R / (40*l) < scale q ∧ q % l = 1 ∧ P (scale q) q

set_option maxHeartbeats 600000 in
lemma child_mass {P : ℕ → ℕ → Prop} (hP : Summable (badWeight P)) {l : ℕ} (hl : l.Prime) :
    ∀ᶠ R : ℕ in atTop, R/(l:ℝ) + 10*Real.log R + 1 ≤ primeMass (child l R P) R / 2 := by
  obtain ⟨C,hC⟩ := mertens_nat hl
  let D := ∑' q, badWeight P q
  have hl0 : (0:ℝ) < l := by exact_mod_cast hl.pos
  have htop : Tendsto (fun R : ℕ => R / (40*l)) atTop atTop := by
    apply tendsto_atTop.2
    intro x
    filter_upwards [eventually_ge_atTop (x*(40*l))] with R h
    exact (Nat.le_div_iff_mul_le (by have := hl.pos; positivity)).mpr h
  filter_upwards [size_tendsto.eventually (eventually_ge_atTop 3),
    htop.eventually prime_mass_scale,
    log_error (c := 1/(8*l)) (by positivity) (C/2+D/2+5)] with R hx hu hd
  let n := R/(40*l)
  have h1 := (div_le_div_of_nonneg_right (loglog_range R) hl0.le)
  have h2 : Real.log (Real.log (sizeR R)) / l - C ≤ primeMass (fun q => q % l = 1) R := by
    refine (hC (sizeR R) hx).trans ?_
    unfold primeMass
    rw [sum_filter,sum_filter]
    apply sum_le_sum
    intro q _
    by_cases h : q % l = 1 <;> simp [h]
  have h3 := primeMass_without hP (fun q => q % l = 1) R
  have h4 := primeMass_above (fun q => q % l = 1 ∧ P (scale q) q) n R
  have h5 : 5*(n:ℝ) ≤ (R:ℝ)/(8*l) := by
    rw [le_div_iff₀ (by positivity),show 5*(n:ℝ)*(8*l) = n*(40*l:ℝ) by ring]
    exact_mod_cast Nat.div_mul_le_self R (40*l)
  change (∑ q ∈ Nat.primesLE (sizeR n), 1 / (q:ℝ)) ≤ 5*(n:ℝ)+7 at hu
  change _ ≤ primeMass (fun q => n < scale q ∧ q%l = 1 ∧ P (scale q) q) R / 2
  unfold D at hd
  have hn : 0 ≤ (R:ℝ)/l := by positivity
  have hh : (5:ℝ)/2 * (R+1) / l ≥ 5/2 * ((R:ℝ) / l) := by field_simp; linarith
  rw [one_div,inv_mul_eq_div] at hd
  rw [show (R:ℝ)/(8*l) = (R:ℝ)/l/8 by ring] at hd h5
  linarith only [h1,h2,h3,h4,h5,hu,hd,hn,hh]

#print axioms child_mass
