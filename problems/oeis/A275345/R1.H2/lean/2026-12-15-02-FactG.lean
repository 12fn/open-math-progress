import SlopeG
import NewtonG
namespace Granvik
open Polynomial OMA.S_oeis_a275345
noncomputable section

lemma linear_diff {c a : ℤ} {f g : ℕ → ℤ}
    (h : ∀ i, c * f i = (a+i) * g i) (k i : ℕ) :
    c * (fwdDiff 1)^[k+1] f i =
      (a+i+(k+1 : ℕ)) * (fwdDiff 1)^[k+1] g i + (k+1 : ℕ) * (fwdDiff 1)^[k] g i := by
  induction k generalizing i with
  | zero =>
    simp only [zero_add,Function.iterate_one,Function.iterate_zero_apply,
      fwdDiff,mul_sub,h,Nat.cast_add,Nat.cast_one]
    ring
  | succ k ih =>
    rw [Function.iterate_succ_apply' (fwdDiff 1) (k+1) f,
      Function.iterate_succ_apply' (fwdDiff 1) (k+1) g]
    simp only [fwdDiff,mul_sub]
    have hx : (fwdDiff 1)^[k+1] g i =
        (fwdDiff 1)^[k] g (i+1) - (fwdDiff 1)^[k] g i := by
      rw [Function.iterate_succ_apply']; rfl
    rw [ih (i+1), ih i]
    push_cast
    rw [hx]
    ring

lemma ladder_fact (s : Multiset ℕ) (k : ℕ) :
    (k.factorial : ℤ) ∣ (denominator s : ℤ) * ladder s k := by
  induction s using Multiset.induction_on generalizing k with
  | empty =>
    cases k with
    | zero => simp
    | succ k => rw [ladder_end _ (by simp),mul_zero]; exact dvd_zero _
  | cons a s ih =>
    induction a generalizing k with
    | zero =>
      have h : counts (0 ::ₘ s) = counts s := by ext i; simp [counts_cons]
      simpa [ladder,denominator,h] using ih k
    | succ a hi =>
      cases k with
      | zero => simp
      | succ k =>
        have he : ((a : ℤ)+1) * ladder ((a+1) ::ₘ s) (k+1) =
            ((a : ℤ)+1+(k+1 : ℕ)) * ladder (a ::ₘ s) (k+1) +
              (k+1 : ℕ) * ladder (a ::ₘ s) k := by
          simpa [ladder] using linear_diff (c := (a : ℤ)+1) (a := (a : ℤ)+1)
            (f := counts ((a+1) ::ₘ s)) (g := counts (a ::ₘ s))
            (fun i => by rw [fraction_step]; ring) k 0
        have hd : (denominator ((a+1) ::ₘ s) : ℤ) =
            (denominator (a ::ₘ s) : ℤ) * ((a : ℤ)+1) := by
          simp [denominator,Nat.factorial_succ]
          ring
        rw [hd, mul_assoc, he, mul_add]
        apply dvd_add
        · rw [mul_left_comm]
          exact dvd_mul_of_dvd_right (hi (k+1)) _
        · rw [Nat.factorial_succ, Nat.cast_mul, mul_left_comm]
          exact mul_dvd_mul (dvd_refl _) (hi k)


lemma gen_closed (d : ℕ) (f : ℕ → ℤ) :
    gen d f = ∑ k ∈ Finset.range (d+1),
      C ((fwdDiff 1)^[k] f 0) * X^k * (1-X)^(d-k) := by
  induction d generalizing f with
  | zero => simp [gen]
  | succ d ih =>
    rw [gen,Finset.sum_range_succ',ih,Finset.mul_sum, add_comm]
    simp only [pow_zero,Function.iterate_zero_apply,mul_one,Nat.sub_zero, Nat.succ_sub_succ]
    congr 1
    · refine Finset.sum_congr rfl fun k _ => ?_
      rw [Function.iterate_succ_apply,pow_succ]
      ring
    · ring

def shifted (s : Multiset ℕ) : ℤ[X] :=
  C (denominator s : ℤ) * (radix s).comp (X+1)

lemma shifted_zero {s : Multiset ℕ} (hs : 0 < s.sum) :
    (shifted s).coeff 0 = -(s.sum.factorial : ℤ) := by
  rw [shifted, coeff_zero_eq_eval_zero,eval_mul,eval_C,eval_comp,eval_add,eval_X,
    eval_one,zero_add,mul_comm,radix_at_one hs]

lemma shifted_formula (s : Multiset ℕ) :
    shifted s = C (denominator s : ℤ)*(-X)^s.sum -
      ∑ k ∈ Finset.range (s.sum+1),
        (C ((denominator s : ℤ) * ladder s k) *
          ((X+1)^2 * (X+1)^k * (-1)^(s.sum-k))) * X^(s.sum-k) := by
  rw [shifted,radix,gen_closed]
  simp only [sub_comp,mul_comp,pow_comp,one_comp,X_comp,sum_comp,C_comp,
    show (1 : ℤ[X])-(X+1) = -X by ring, mul_sub, Finset.mul_sum]
  congr 1
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [map_mul, ladder,show (-X : ℤ[X])^(s.sum-k) = (-1)^(s.sum-k)* X^(s.sum-k) by
    rw [← mul_pow]; simp]
  ring

lemma shifted_dvd (s : Multiset ℕ) (i : ℕ) :
    ((s.sum-i).factorial : ℤ) ∣ (shifted s).coeff i := by
  rw [shifted_formula, coeff_sub,finsetSum_coeff]
  apply dvd_sub
  · by_cases hi : s.sum ≤ i
    · simp [Nat.sub_eq_zero_of_le hi]
    rw [show (-X : ℤ[X])^s.sum = (-1)^s.sum * X^s.sum by rw [← mul_pow];simp,
      ← mul_assoc, coeff_mul_X_pow',if_neg hi]
    exact dvd_zero _
  apply Finset.dvd_sum
  intro k hk
  rw [coeff_mul_X_pow']
  split_ifs with h
  · rw [coeff_C_mul]
    have hdiv := Nat.factorial_dvd_factorial (by omega : s.sum-i ≤ k)
    exact dvd_mul_of_dvd_left (dvd_trans (by exact_mod_cast hdiv) (ladder_fact s k)) _
  · exact dvd_zero _

end
end Granvik
