import SmoothCost
namespace A262954.Window
open Finset Sift DivSum LogBound Local
open Arc (char2 kernelL series series_pos series_abs series_diff)
open Wide (shallow)
open Spectrum (bits)
open scoped Classical
noncomputable section
variable {c n M R T U d a i b L H A X W q V k j m s h p r e Y Z g D x y P Q : ℕ} {u v t z ε δ : ℝ}

theorem stock_update (hp : p.Prime) : stock p = stock (p-1)*p^4 := by
  have he : allP p = insert p (allP (p-1)) := by
    ext q
    simp only [mem_allP,mem_insert]
    by_cases h : q=p
    · subst q;simp [hp]
    have := hp.pos
    simp only [h,false_or]; constructor <;> rintro ⟨hh,hl⟩ <;> exact ⟨hh,by omega⟩
  have h : p∉allP (p-1) := by rw [mem_allP];have := hp.pos;omega
  unfold stock Local.pack
  rw [he,prod_insert h,mul_comm]

theorem stock_coprime (hp : p.Prime) : (stock (p-1)).Coprime (p^4) := by
  unfold stock Local.pack
  apply Nat.Coprime.prod_left
  intro q hq
  obtain ⟨hh,hl⟩ := mem_allP.mp hq
  exact Nat.Coprime.pow _ _ ((Nat.coprime_primes hh hp).mpr (by have := hp.pos;omega))

theorem stock_same (hp : ¬p.Prime) : stock p = stock (p-1) := by
  have he : allP p = allP (p-1) := by
    ext q
    rw [mem_allP,mem_allP]
    have h : q.Prime → q≠p := by rintro h rfl;contradiction
    constructor <;> rintro ⟨hh,hl⟩ <;> exact ⟨hh,by have := h hh;omega⟩
  rw [stock,stock,he]

def partialAt (n D d p : ℕ) :=
  ∑ k ∈ range 4, stepB n (p^(k+1))*series (D/(d*p^(k+1)))

theorem stage_prime (hp : p.Prime) (n D : ℕ) :
    stage n D p - stage n D (p-1) =
      ∑ d ∈ (stock (p-1)).divisors, stepB n d * partialAt n D d p := by
  rw [stage,stage,stock_update hp,divisor_product (stock_coprime hp),← sum_sub_distrib]
  refine sum_congr rfl fun d hd => ?_
  rw [Nat.sum_divisors_prime_pow hp,sum_range_succ',pow_zero,mul_one,add_sub_cancel_right,
    partialAt,mul_sum]
  refine sum_congr rfl fun k hk => ?_
  have hc := Nat.Coprime.of_dvd (Nat.mem_divisors.mp hd).1
    (pow_dvd_pow p (show k+1≤4 from mem_range.mp hk)) (stock_coprime hp)
  rw [step_mul hc,mul_assoc]

def recent (Z Y d : ℕ) := {p ∈ Ioc Z Y | p.Prime ∧ d∣stock (p-1)}

theorem stage_one (hp : p≤D) (n : ℕ) :
    stage n D p - stage n D (p-1) =
      ∑ d ∈ (stock D).divisors, stepB n d *
        (if p.Prime ∧ d∣stock (p-1) then partialAt n D d p else 0) := by
  by_cases h : p.Prime
  · have he : (stock (p-1)).divisors =
      (stock D).divisors.filter (fun d => p.Prime ∧ d∣stock (p-1)) := by
      ext d
      simp [mem_filter,Nat.mem_divisors,(stock_pos D).ne',(stock_pos (p-1)).ne',
        h,and_true,true_and]
      exact fun hd => hd.trans (stock_dvd (by omega))
    simp_rw [mul_ite,mul_zero,← sum_filter,stage_prime h,he]
  simp [stage,stock_same h,h]

theorem stage_range (hy : Z≤Y) (hD : Y≤D) (n : ℕ) :
    stage n D Y - stage n D Z =
      ∑ d ∈ (stock D).divisors, stepB n d * ∑ p ∈ recent Z Y d,partialAt n D d p := by
  have h : stage n D Y-stage n D Z = ∑ p ∈ Ioc Z Y, (stage n D p - stage n D (p-1)) := by
    induction Y,hy using Nat.le_induction with
    | base => simp
    | succ y hy ih =>
      rw [sum_Ioc_succ_top hy, Nat.add_sub_cancel,← ih (by omega)]
      ring
  rw [h,sum_congr rfl (fun p hp => stage_one ((mem_Ioc.mp hp).2.trans hD) n),sum_comm]
  exact sum_congr rfl fun d _ => by rw [recent,sum_filter,← mul_sum]

end
end A262954.Window
