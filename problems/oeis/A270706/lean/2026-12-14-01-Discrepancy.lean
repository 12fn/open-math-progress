import Fourth
namespace A270706.Level
open Finset Real Filter Moment
set_option exponentiation.threshold 5000
noncomputable section
open scoped Classical

def moduli (Q : ℕ) := (Icc 1 Q).filter Good

lemma mem_moduli {q Q : ℕ} : q ∈ moduli Q ↔ Good q ∧ q ≤ Q := by
  rw [moduli,mem_filter,mem_Icc]
  exact ⟨fun h => ⟨h.2,h.1.2⟩, fun h => ⟨⟨h.1.pos,h.2⟩,h.1⟩⟩

def amount (E : Finset ℕ) (X Q : ℕ) :=
  ∑ q ∈ moduli Q, |∑ n ∈ E, resid X q n|

lemma amount_four {Q t : ℕ} (hq : 0 < Q) (ht : Tau (Q^2) t)
    {E : Finset ℕ} (he : E ⊆ range (Q^4)) (X : ℕ) :
    amount E X Q ^ 4 ≤ 144*(Q:ℝ)^6*t^16*E.card^3 := by
  let f := fun q => ∑ n ∈ E, resid X q n
  let a := (moduli Q).filter (fun q => 0 ≤ f q)
  let b := (moduli Q).filter (fun q => ¬0 ≤ f q)
  have e : amount E X Q = (∑ q ∈ a, f q) - ∑ q ∈ b, f q := by
    unfold amount
    rw [←sum_filter_add_sum_filter_not _ (fun q => 0 ≤ f q),sub_eq_add_neg,←sum_neg_distrib]
    exact congrArg₂ (· + ·) (sum_congr rfl fun _ h => abs_of_nonneg (mem_filter.mp h).2)
      (sum_congr rfl fun _ h => abs_of_neg (not_le.mp (mem_filter.mp h).2))

  have ha := over_set hq ht (v := a) (fun q h => mem_moduli.mp (mem_filter.mp h).1) he X
  have hb := over_set hq ht (v := b) (fun q h => mem_moduli.mp (mem_filter.mp h).1) he X
  have alg (x y : ℝ) : (x-y)^4 ≤ 8*(x^4+y^4) := by
    nlinarith [sq_nonneg ((x+y)*(x-y)),sq_nonneg ((x+y)*(x+y)),sq_nonneg (x^2-y^2)]
  rw [e]
  apply (alg _ _).trans
  apply (mul_le_mul_of_nonneg_left (add_le_add ha hb) (by norm_num : (0:ℝ) ≤ 8)).trans
  exact le_of_eq (by ring)

def err (E : Finset ℕ) (X d : ℕ) :=
  |∑ n ∈ E, (incidences n d X 0 - (X:ℝ)* (rootsAt n d).card /d)|

def total (E : Finset ℕ) (X Q : ℕ) := ∑ d ∈ moduli Q, err E X d

lemma decomp {d : ℕ} (hd : 0 < d) (X n : ℕ) :
    incidences n d X 0 - (X:ℝ)*(rootsAt n d).card /d =
      ∑ q ∈ d.divisors, (q:ℝ) * resid X q n /d := by
  have hh : ∑ q ∈ d.divisors, signedSegment n q X 0 = d * incidences n d X 0 := by
    unfold signedSegment incidences hitShift
    rw [sum_comm,mul_sum]
    refine sum_congr rfl fun i _ => ?_
    rw [ram_div hd]
    split <;> simp
  rw [←sum_div]
  have ed (q : ℕ) (h : q ∈ d.divisors) : (q:ℝ)*resid X q n =
      signedSegment n q X 0 - X * primitiveAF n q := by
    have h1 := Nat.pos_of_mem_divisors h
    rw [resid,mul_div_cancel₀ _ (by positivity)]
  rw [sum_congr rfl ed,sum_sub_distrib,hh,←mul_sum,prim_sum,sub_div,
    mul_div_cancel_left₀ _ (by positivity)]

lemma err_bound {d : ℕ} (hd : Good d) (X : ℕ) (E : Finset ℕ) :
    err E X d ≤ ∑ z ∈ d.divisorsAntidiagonal,
      (if Good z.1 then |∑ n ∈ E, resid X z.1 n| else 0) * (1/(z.2:ℝ)) := by
  simp only [err,decomp hd.pos]
  rw [sum_comm,Nat.sum_divisorsAntidiagonal (fun a b =>
    (if Good a then |∑ n ∈ E, resid X a n| else 0) * (1/(b:ℝ)))]
  apply (abs_sum_le_sum_abs ..).trans
  refine sum_le_sum fun q h => le_of_eq ?_
  have hi := (Nat.mem_divisors.mp h).1
  have h1 := Nat.pos_of_mem_divisors h
  have h2 := Nat.div_pos (Nat.le_of_dvd hd.pos hi) h1
  have eq : (d:ℝ) = (q:ℝ)*(d/q:ℕ) := by exact_mod_cast (Nat.mul_div_cancel' hi).symm
  rw [if_pos (hd.down hi),←sum_div,←mul_sum,eq,mul_div_mul_left _ _ (by positivity),
    abs_div,abs_of_nonneg (show 0 ≤ ((d/q:ℕ):ℝ) by positivity),mul_one_div]


lemma total_le (E : Finset ℕ) (X Q : ℕ) :
    total E X Q ≤ amount E X Q * (1+log Q) := by
  let g := fun q => if Good q then |∑ n ∈ E, resid X q n| else 0
  have h0 (q) : 0 ≤ g q := by unfold g; split <;> positivity
  have hh (d) : 0 ≤ ∑ z ∈ Nat.divisorsAntidiagonal d, g z.1 * (1/(z.2:ℝ)) :=
    sum_nonneg fun z _ => mul_nonneg (h0 _) (by positivity)
  apply (sum_le_sum (s := moduli Q) fun d hd => err_bound (mem_moduli.mp hd).1 X E).trans
  apply (sum_le_sum_of_subset_of_nonneg (filter_subset Good (Icc 1 Q)) (fun d _ _ => hh d)).trans
  rw [hyperbola_sum Q (fun d e => g d * (1/(e:ℝ))),amount,moduli,sum_filter,sum_mul]
  apply sum_le_sum
  intro q _
  rw [←mul_sum]
  exact mul_le_mul_of_nonneg_left (sum_recip
    (Icc_subset_Icc le_rfl (Nat.div_le_self Q q))) (h0 _)

theorem discrepancy {Q t : ℕ} (hq : 0 < Q) (ht : Tau (Q^2) t)
    {E : Finset ℕ} (he : E ⊆ range (Q^4)) (X : ℕ) :
    total E X Q ^ 4 ≤ 144*(Q:ℝ)^6*t^16*E.card^3*(1+log Q)^4 := by
  have h0 : 0 ≤ total E X Q := sum_nonneg (fun _ _ => abs_nonneg _)
  apply (pow_le_pow_left₀ h0 (total_le E X Q) 4).trans
  rw [mul_pow]
  exact mul_le_mul_of_nonneg_right (amount_four hq ht he X) (by positivity)

end
end A270706.Level
