import Ishift
namespace OMA.A277312
open Finset Filter Real ArithmeticFunction OMA.S_oeis_a277312


noncomputable def primeRank (X : ℕ) := mass (Nat.primesLE X)

lemma rank_nonneg (X : ℕ) : 0 ≤ primeRank X := mass_nonneg _

lemma rank_mono : Monotone primeRank := by
  intro X Y h
  apply mass_mono
  intro p hp
  obtain ⟨h1,h2⟩ := Nat.mem_primesLE.mp hp
  exact Nat.mem_primesLE.mpr ⟨h1.trans h,h2⟩

lemma rank_upper {p : ℕ} (hp : p.Prime) :
    primeRank p ≤ Real.log (Real.log p) + 10 := by
  have h0 := Real.log_le_log (by norm_num : (0:ℝ) < 2)
    (show (2:ℝ) ≤ p by exact_mod_cast hp.two_le)
  have h1 : 0 < Real.log p := by linarith [Real.log_two_gt_d9]
  have hh := Real.log_le_log (by positivity : 0 < 1 + Real.log p)
    (show 1 + Real.log p ≤ 3*Real.log p by linarith [Real.log_two_gt_d9])
  rw [Real.log_mul (by norm_num) h1.ne'] at hh
  exact (prime_mass_upper hp.two_le).trans (by linarith [Real.log_le_sub_one_of_pos (show (0:ℝ)<3 by norm_num)])

lemma rank_triangle (X : ℕ) :
    primeRank X ^ 2 ≤ 2 * ∑ q ∈ Nat.primesLE X, primeRank q / q := by
  let S := Nat.primesLE X
  let f := fun q r : ℕ => if r ≤ q then (1/(r:ℝ)) / q else 0
  have hh (q : ℕ) (hq : q ∈ S) : primeRank q / q = ∑ r ∈ S, f q r := by
    have he : S.filter (· ≤ q) = Nat.primesLE q := by
      ext r
      rw [mem_filter,Nat.mem_primesLE,Nat.mem_primesLE]
      have h1 := (Nat.mem_primesLE.mp hq).1
      exact ⟨fun h => ⟨h.2,h.1.2⟩,fun h => ⟨⟨h.1.trans h1,h.2⟩,h.1⟩⟩
    unfold f
    rw [← sum_filter,he,primeRank,mass,sum_div]
  rw [sum_congr rfl hh,two_mul,sum_comm (f:=f)]
  rw [primeRank,sq,mass,sum_mul]
  refine le_trans (b:=∑ q ∈ S, ∑ r ∈ S, (f q r + f r q)) ?_ (le_of_eq ?_)
  · apply sum_le_sum
    intro q _
    rw [mul_sum]
    apply sum_le_sum
    intro r _
    unfold f
    rcases le_total r q with h|h
    · rw [if_pos h]
      refine le_trans (le_of_eq (by ring)) (le_add_of_nonneg_right ?_)
      split <;> positivity
    · rw [if_pos h]
      refine le_trans (le_of_eq (by ring)) (le_add_of_nonneg_left ?_)
      split <;> positivity
  · simp only [sum_add_distrib]
    rw [sum_comm (f:=f)]
#print axioms rank_triangle

end OMA.A277312
