import Asmooth
namespace OMA.A277312
open OMA.TotientPrimePairs Finset Filter Real ArithmeticFunction

def cnt (l n : ℕ) := (n.primeFactors.filter fun p => p % l = 1).card

def few (X V R l : ℕ) := (Icc 3 (X/V^1000)).filter fun m =>
  Squarefree m ∧ l * cnt l m < R

noncomputable def fewMass (X V R l : ℕ) : ℝ :=
  ∑ m ∈ few X V R l, (m:ℝ)⁻¹

noncomputable def wt (l p : ℕ) := Real.exp (if p % l = 1 then -1 else 0) / p

lemma few_bound {X V R l : ℕ} (hl : l.Prime) :
    fewMass X V R l ≤ Real.exp (R/(l:ℝ)) * ∏ p ∈ Nat.primesLE X, (1 + wt l p) := by
  have hl0 : (0:ℝ) < l := by exact_mod_cast hl.pos
  have hm : ∀ m ∈ few X V R l, Squarefree m ∧ m.primeFactors ⊆ Nat.primesLE X := by
    intro m hm
    have hu := (mem_Icc.mp (mem_filter.mp hm).1).2.trans (Nat.div_le_self ..)
    exact ⟨(mem_filter.mp hm).2.1,fun p hp =>
      Nat.mem_primesLE.mpr ⟨(Nat.le_of_mem_primeFactors hp).trans hu,Nat.prime_of_mem_primeFactors hp⟩⟩
  refine le_trans ?_ (mul_le_mul_of_nonneg_left
    (subset_weight hm (wt l) (fun p => by unfold wt; positivity)) (Real.exp_pos _).le)
  rw [mul_sum]
  refine sum_le_sum fun m h => ?_
  have hc := (mem_filter.mp h).2.2
  have hr : (cnt l m:ℝ) ≤ R/(l:ℝ) := by
    rw [le_div_iff₀ hl0,mul_comm]
    exact_mod_cast hc.le
  unfold wt
  rw [shifted_prod (hm m h).1 (fun p => if p%l = 1 then -1 else 0),
    ← sum_filter,sum_const,nsmul_eq_mul,mul_neg_one,← mul_div_assoc,← Real.exp_add]
  rw [← one_div (m:ℝ)]
  exact div_le_div_of_nonneg_right (Real.one_le_exp_iff.mpr (sub_nonneg.mpr hr)) (by positivity)

lemma wt_diff (l X : ℕ) :
    (∑ p ∈ Nat.primesLE X, (wt l p - (p:ℝ)⁻¹)) ≤
    -(1/2:ℝ) * ∑ p ∈ (Nat.primesLE X).filter (fun p => p%l=1), (1:ℝ)/p := by
  rw [sum_filter,mul_sum]
  apply sum_le_sum
  intro p hp
  have hp0 : (0:ℝ) < p := by exact_mod_cast (Nat.mem_primesLE.mp hp).2.pos
  unfold wt
  split
  · have h : Real.exp (-1) ≤ 1/2 := by
      rw [Real.exp_neg,← one_div (Real.exp 1)]
      exact one_div_le_one_div_of_le (by norm_num) (by linarith [Real.exp_one_gt_d9])
    field_simp
    linarith
  · simp

lemma mertens_nat {l : ℕ} (hl : l.Prime) :
    ∃ C : ℝ, ∀ X : ℕ, 3 ≤ X → Real.log (Real.log X) / l - C ≤
      ∑ p ∈ (Nat.primesLE X).filter (fun p => p%l=1), (1:ℝ)/p := by
  obtain ⟨C,hC⟩ := Erdos980Mertens.mertens_ap_lower hl
  refine ⟨C,fun X hx => ?_⟩
  have h := hC X (by exact_mod_cast hx)
  rw [Nat.floor_natCast] at h
  refine le_trans ?_ h
  have hl1 := hl.one_lt
  have hlg : 0 ≤ Real.log (Real.log X) := by
    apply Real.log_nonneg
    rw [Real.le_log_iff_exp_le (by positivity)]
    linarith [Real.exp_one_lt_d9,show (3:ℝ) ≤ X by exact_mod_cast hx]
  rw [div_mul_eq_mul_div,one_mul]
  gcongr
  · exact_mod_cast (show 0 < l-1 by omega)
  · exact Nat.sub_le l 1

lemma few_exp {l : ℕ} (hl : l.Prime) :
    ∃ D : ℝ, ∀ᶠ R : ℕ in atTop, ∀ V : ℕ,
      fewMass (sizeR R) V R l ≤
        Real.exp (D - (R:ℝ)/(4*l)) * Real.log (sizeR R) := by
  obtain ⟨C,hC⟩ := mertens_nat hl
  refine ⟨C/2+5, ?_⟩
  filter_upwards [size_tendsto.eventually (eventually_ge_atTop 3),
    log_size_top.eventually (eventually_ge_atTop 1)] with R hx hlog V
  let X := sizeR R
  have ht := le_trans (few_bound (X := X) (V := V) (R := R) hl)
    (mul_le_mul_of_nonneg_left (weight_prod (show 2 ≤ X by omega) (wt l)
      (fun p => by unfold wt; positivity)) (Real.exp_pos _).le)
  refine ht.trans ?_
  rw [← mul_assoc, ← Real.exp_add]
  have h1 : (R:ℝ) / l + (∑ p ∈ Nat.primesLE X, (wt l p - (p:ℝ)⁻¹)) ≤
      C/2 - R/(4*l:ℝ) := by
    have h2 := hC X hx
    have h3 := wt_diff l X
    have h4 : (5:ℝ)/2 * (R+1) / l ≤ Real.log (Real.log X) / l :=
      div_le_div_of_nonneg_right (loglog_range R) (by positivity)
    have hl' : (0:ℝ) < l := by exact_mod_cast hl.pos
    have h5 : (R:ℝ)/l - 1/2 * ((5:ℝ)/2 * (R+1) / l) ≤ - (R/(4*l:ℝ)) := by
      field_simp; linarith
    linarith only [h2,h3,h4,h5]
  have h2 : Real.exp 4 * (1 + Real.log X) ≤ Real.exp 5 * Real.log X := by
    rw [show (5:ℝ) = 4+1 by norm_num,Real.exp_add,mul_assoc]
    apply mul_le_mul_of_nonneg_left _ (Real.exp_pos _).le
    change 1 ≤ Real.log X at hlog
    nlinarith [Real.exp_one_gt_d9]
  refine (mul_le_mul (Real.exp_le_exp.mpr h1) h2
    (mul_nonneg (Real.exp_pos _).le (by change 1 ≤ Real.log X at hlog; linarith))
    (Real.exp_pos _).le).trans ?_
  rw [← mul_assoc, ← Real.exp_add, sub_add_eq_add_sub]

lemma W_linear :
    ∀ᶠ R : ℕ in atTop, W (sizeR R) ≤ (14 * Real.exp 14) * R := by
  filter_upwards [loglog_upper, log_size_top.eventually (eventually_ge_atTop 1),
    eventually_ge_atTop 1] with R h h1 hR
  have hl := Real.log_le_log (by positivity : 0 < 1 + Real.log (sizeR R))
    (show 1 + Real.log (sizeR R) ≤ 2*Real.log (sizeR R) by linarith)
  rw [Real.log_mul (by norm_num) (by linarith)] at hl
  unfold W
  rw [mul_comm 14 (Real.exp 14),mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (Real.exp_pos _).le
  linarith [Real.log_two_lt_d9,show (1:ℝ) ≤ R by exact_mod_cast hR]

lemma W_exp_pow (k : ℕ) {l : ℕ} (hl : l.Prime) (D C : ℝ) (hc : 0 < C) :
    ∀ᶠ R : ℕ in atTop, C * W (sizeR R) ^ k * Real.exp (D - (R:ℝ)/(4*l)) ≤ 1 := by
  let r := Real.exp (1/(4*l:ℝ))
  have h0 : (0:ℝ) < l := by exact_mod_cast hl.pos
  have hr : 1 < r := Real.one_lt_exp_iff.mpr (by positivity)
  have h := (isLittleO_pow_const_const_pow_of_one_lt (R := ℝ) k hr).const_mul_left
    (C * (14 * Real.exp 14)^k * Real.exp D)
  filter_upwards [W_linear,h.bound (by norm_num : (0:ℝ) < 1),
    size_tendsto.eventually (eventually_ge_atTop 1)] with R hw hR hx
  rw [Real.norm_eq_abs,Real.norm_eq_abs,one_mul,abs_of_pos (pow_pos (lt_trans zero_lt_one hr) _)] at hR
  have ha := (le_abs_self _).trans hR
  rw [Real.exp_sub,← mul_div_assoc,div_le_one (Real.exp_pos _)]
  have he : Real.exp (R/(4*l:ℝ)) = r^R := by
    unfold r; rw [← Real.exp_nat_mul,mul_one_div]
  rw [he]
  have := W_pos hx
  calc
    _ ≤ C * (14 * Real.exp 14 * R)^k * Real.exp D := by gcongr
    _ = C * (14 * Real.exp 14)^k * Real.exp D * (R:ℝ)^k := by ring
    _ ≤ _ := ha

lemma W_exp {l : ℕ} (hl : l.Prime) (D C : ℝ) (hc : 0 < C) :
    ∀ᶠ R : ℕ in atTop, C * W (sizeR R) ^ 5 * Real.exp (D - (R:ℝ)/(4*l)) ≤ 1 := W_exp_pow 5 hl D C hc
