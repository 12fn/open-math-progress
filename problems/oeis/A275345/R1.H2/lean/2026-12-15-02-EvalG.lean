import NewtonG
import Conjugate
namespace Granvik
open Polynomial OMA.S_oeis_a275345
noncomputable section

def tower (c : ℕ → ℤ) (a r : ℕ) (z : ℂ) : ℂ :=
  ∑ k ∈ Finset.range (r+1),
    (c k : ℂ) * ((a+k).choose k : ℂ) * z^(r-k)

lemma head_eval (s : Multiset ℕ) (a : ℕ) (w : ℂ) (hw : w ≠ 0) :
    aeval w (gen (a ::ₘ s).sum (counts (a ::ₘ s))) =
    w^s.sum * tower (ladder s) a s.sum ((1-w)/w) := by
  rw [head_formula, map_sum, tower, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro k hk
  have hk' := Finset.mem_range.mp hk
  simp only [map_mul, map_pow, map_sub, map_one, aeval_X, aeval_C,
    algebraMap_int_eq, Int.coe_castRingHom, Int.cast_natCast, div_pow]
  have h : w^s.sum = w^k * w^(s.sum-k) := by rw [← pow_add,Nat.add_sub_of_le (by omega)]
  rw [h]
  field_simp

lemma MatchAt.equation {s t : Multiset ℕ} {a b : ℕ} {u : ℝ}
    (h : MatchAt (a ::ₘ s) (b ::ₘ t) u) (hl : t.sum ≤ s.sum) :
    ∃ z : ℂ, z ≠ 0 ∧ ‖z‖ ≤ 2 ∧ ‖1+z‖ ≤ 1 ∧
      tower (ladder s) a s.sum z = (1+z)^(s.sum-t.sum) * tower (ladder t) b t.sum z := by
  obtain ⟨w,hw,hw1,he⟩ := h.outside
  have hw0 : w ≠ 0 := by intro hz; norm_num [hz] at hw
  have ht : 1+(1-w)/w = w⁻¹ := by field_simp; ring
  have h1 : ‖1+(1-w)/w‖ ≤ 1 := by rw [ht,norm_inv]; exact inv_le_one_of_one_le₀ hw
  refine ⟨_,div_ne_zero (sub_ne_zero.mpr (Ne.symm hw1)) hw0,?_,h1,?_⟩
  · have hnorm := norm_sub_le (1+(1-w)/w) 1
    rw [add_sub_cancel_left, norm_one] at hnorm
    linarith
  rw [head_eval s a w hw0, head_eval t b w hw0] at he
  apply mul_left_cancel₀ (pow_ne_zero s.sum hw0)
  rw [he,ht,← mul_assoc,inv_pow,← div_eq_mul_inv,
    show w^s.sum / w^(s.sum-t.sum) = w^t.sum by
      rw [div_eq_iff (pow_ne_zero _ hw0), ← pow_add, Nat.add_sub_of_le hl]]



lemma tower_cut {c : ℕ → ℤ} {r m : ℕ} (a : ℕ) (z : ℂ) (hm : m ≤ r)
    (hv : ∀ k, m < k → k ≤ r → c k = 0) :
    tower c a r z = z^(r-m) * tower c a m z := by
  rw [tower, tower, Finset.mul_sum]
  rw [← Finset.sum_subset (Finset.range_mono (Nat.succ_le_succ hm))
    (f := fun k => (c k : ℂ) * ((a+k).choose k : ℂ) * z^(r-k)) (by
      intro k hk hn
      simp only [Finset.mem_range] at hk hn
      simp [hv k (by omega) (by omega)])]
  refine Finset.sum_congr rfl fun k hk => ?_
  have := Finset.mem_range.mp hk
  rw [show r-k = (r-m)+(m-k) by omega, pow_add]
  ring

lemma tower_sub (c d : ℕ → ℤ) (a r : ℕ) (z : ℂ) :
    tower (c-d) a r z = tower c a r z - tower d a r z := by
  simp [tower,sub_mul,Finset.sum_sub_distrib]

end
end Granvik
