import NormBound
namespace Granvik
open Polynomial OMA.S_oeis_a275345
noncomputable section

lemma ladder_zero (s : Multiset ℕ) : ladder s 0 = 1 := by
  simp [ladder,counts,sigPolyVal_one]

lemma ladder_step (a : ℕ) (s : Multiset ℕ) (k : ℕ) :
    ((a : ℤ)+1) * ladder ((a+1) ::ₘ s) (k+1) =
      ((a : ℤ)+1+(k+1 : ℕ)) * ladder (a ::ₘ s) (k+1) +
        (k+1 : ℕ) * ladder (a ::ₘ s) k := by
  simpa [ladder] using linear_diff (c := (a : ℤ)+1) (a := (a : ℤ)+1)
    (f := counts ((a+1) ::ₘ s)) (g := counts (a ::ₘ s))
    (fun i => by rw [fraction_step]; ring) k 0

lemma ladder_nn (s : Multiset ℕ) (k : ℕ) : 0 ≤ ladder s k := by
  induction s using Multiset.induction_on generalizing k with
  | empty =>
    cases k with
    | zero => rw [ladder_zero]; decide
    | succ k => rw [ladder_end _ (by simp)]
  | cons a s ih =>
    induction a generalizing k with
    | zero =>
      have hh : counts (0 ::ₘ s) = counts s := by ext i; simp [counts_cons]
      simpa [ladder,hh] using ih k
    | succ a hi =>
      cases k with
      | zero => rw [ladder_zero]; decide
      | succ k =>
        apply nonneg_of_mul_nonneg_right _ (show 0 < (a : ℤ)+1 by positivity)
        rw [ladder_step]
        exact add_nonneg (mul_nonneg (by positivity) (hi _)) (mul_nonneg (by positivity) (hi _))

lemma ladder_ratio (s : Multiset ℕ) (k : ℕ) (hk : k < s.sum) :
    ladder s k ≤ (s.sum : ℤ) * ladder s (k+1) := by
  induction s using Multiset.induction_on generalizing k with
  | empty => simp at hk
  | cons a s ih =>
    induction a generalizing k with
    | zero =>
      have hh : counts (0 ::ₘ s) = counts s := by ext i; simp [counts_cons]
      simp at hk
      simpa [ladder,hh] using ih k hk
    | succ a hi =>
      have hd : ((a+1) ::ₘ s).sum = (a ::ₘ s).sum + 1 := by simp;omega
      have hnn := ladder_nn (a ::ₘ s) (k+1)
      have hlow : ((k : ℤ)+1)*ladder (a ::ₘ s) k ≤
          ((a : ℤ)+1)*ladder ((a+1) ::ₘ s) (k+1) := by
        rw [ladder_step,Nat.cast_add_one]
        exact le_add_of_nonneg_left (by positivity)
      have hup : ((a : ℤ)+1) * ladder ((a+1) ::ₘ s) k ≤
          ((k : ℤ)+1)*((a ::ₘ s).sum+1 : ℤ)*ladder (a ::ₘ s) k := by
        have hle : (a : ℤ) ≤ (a ::ₘ s).sum := by
          exact_mod_cast Multiset.le_sum_of_mem (Multiset.mem_cons_self a s)
        cases k with
        | zero => simp only [ladder_zero,Nat.cast_zero,zero_add,one_mul,mul_one];omega
        | succ k =>
          rw [ladder_step,Nat.cast_add_one]
          rw [hd] at hk
          have hl := hi k (by omega)
          have hn := ladder_nn (a ::ₘ s) (k+1)
          linarith [mul_le_mul_of_nonneg_right hle hn,
            mul_le_mul_of_nonneg_left hl (show 0 ≤ (k : ℤ)+1 by positivity)]
      apply le_of_mul_le_mul_left _ (show 0 < (a : ℤ)+1 by positivity)
      rw [hd,Nat.cast_add_one]
      refine hup.trans ?_
      linarith [mul_le_mul_of_nonneg_left hlow (show 0 ≤ ((a ::ₘ s).sum : ℤ)+1 by positivity)]


lemma ladder_estimate (s : Multiset ℕ) {k : ℕ} (hk : k ≤ s.sum) :
    (ladder s k : ℝ) ≤ (s.sum : ℝ)^(s.sum-k) * (ladder s s.sum : ℝ) := by
  induction hk using Nat.decreasingInduction with
  | self => simp
  | of_succ k hk ih =>
    have he : (ladder s k : ℝ) ≤ (s.sum : ℝ) * (ladder s (k+1) : ℝ) := by
      rw [← Int.cast_natCast (R := ℝ) s.sum,← Int.cast_mul,Int.cast_le]
      exact ladder_ratio s k hk
    apply he.trans
    rw [show s.sum-k = (s.sum-(k+1))+1 by omega,pow_succ',mul_assoc]
    exact mul_le_mul_of_nonneg_left ih (by positivity)

lemma ladder_big (s : Multiset ℕ) : 1 ≤ (ladder s s.sum : ℝ) := by
  have he : 1 ≤ ladder s s.sum := by
    have := ladder_top s
    have := ladder_nn s s.sum
    omega
  exact_mod_cast he

lemma root_series {s : Multiset ℕ} {w : ℂ} (hw : w ≠ 0)
    (he : aeval w (radix s) = 0) :
    let z := (1-w)/w
    z^s.sum * (1+z)^2 =
      ∑ k ∈ Finset.range (s.sum+1), (ladder s k : ℂ) * z^(s.sum-k) := by
  dsimp only
  rw [show 1+(1-w)/w = w⁻¹ by field_simp;ring]
  rw [radix,gen_closed,map_sub,map_mul,map_pow,map_pow,map_sub,map_one,aeval_X,
    map_sum,sub_eq_zero] at he
  rw [div_pow,he,Finset.mul_sum,Finset.sum_div,Finset.sum_mul]
  refine Finset.sum_congr rfl fun k hk => ?_
  have hle := Finset.mem_range.mp hk
  simp only [map_mul, map_pow, map_sub, map_one, aeval_X,aeval_C,algebraMap_int_eq,
    Int.coe_castRingHom,ladder,div_pow]
  rw [show w^s.sum = w^k*w^(s.sum-k) by rw [← pow_add,Nat.add_sub_of_le (by omega)]]
  field_simp

end
end Granvik
