import FactorAt
namespace Granvik
open Polynomial OMA.S_oeis_a275345
noncomputable section

variable {s t : Multiset ℕ} {u : ℝ} {p : ℕ} [Fact p.Prime]

lemma fact_ge_div (n : ℕ) : n/p ≤ n.factorial.factorization p := by
  rw [Nat.factorization_factorial (Fact.out : p.Prime)
    (show Nat.log p n < Nat.log p n + 2 by omega)]
  have h := Finset.single_le_sum (s := Finset.Ico 1 (Nat.log p n + 2))
    (f := fun k => n / p^k) (fun i _ => Nat.zero_le _)
    (show 1 ∈ Finset.Ico 1 (Nat.log p n + 2) by simp)
  simpa only [pow_one] using h

lemma MatchAt.norm_small_prime (h : MatchAt s t u) (hp : p ≤ 4*(minpoly ℤ u).natDegree) :
    padicValInt p ((minpoly ℤ u).eval 1) ≤
      (Nat.log 2 s.sum+1) * (4*(minpoly ℤ u).natDegree).factorial.factorization p := by
  let g := (minpoly ℤ u).natDegree
  have hp2 := (Fact.out : p.Prime).two_le
  have hl : g/(p-1) ≤ (4*g).factorial.factorization p := by
    apply le_trans _ (fact_ge_div _)
    rw [Nat.le_div_iff_mul_le (by omega : 0 < p)]
    have := Nat.div_mul_le_self g (p-1)
    have hw := Nat.mul_le_mul_left (g/(p-1)) (show p ≤ 4*(p-1) by omega)
    linarith
  have hu : 1 ≤ (4*g).factorial.factorization p :=
    le_trans ((Nat.le_div_iff_mul_le (by omega : 0 < p)).mpr (by simpa using hp)) (fact_ge_div _)
  apply h.norm_eval_bound.trans
  rw [add_mul,one_mul,add_comm (Nat.log 2 s.sum * _)]
  apply Nat.add_le_add hl
  exact (Nat.log_anti_left (by decide : 1 < 2) hp2).trans (Nat.le_mul_of_pos_right _ hu)

def normBound (d g : ℕ) :=
  (4*g).factorial^(Nat.log 2 d+1) * d.descFactorial (backLength d g)

lemma normBound_pos (d g : ℕ) : 0 < normBound d g :=
  Nat.mul_pos (pow_pos (Nat.factorial_pos _) _) (Nat.descFactorial_pos.mpr (min_le_left _ _))

lemma MatchAt.eval_one_ne (h : MatchAt s t u) :
    (minpoly ℤ u).eval 1 ≠ 0 := by
  have hd := h.degree_bounds
  have ht := radix_at_one (s := s) (by omega)
  obtain ⟨R,hr⟩ := h.left_dvd
  intro hz
  rw [hr,eval_mul,hz,zero_mul,zero_mul] at ht
  exact (show (s.sum.factorial : ℤ) ≠ 0 by positivity) (neg_eq_zero.mp ht.symm)

lemma MatchAt.norm_divides (h : MatchAt s t u) :
    ((minpoly ℤ u).eval 1).natAbs ∣ normBound s.sum (minpoly ℤ u).natDegree := by
  rw [← Nat.factorization_le_iff_dvd (Int.natAbs_ne_zero.mpr h.eval_one_ne) (normBound_pos _ _).ne']
  intro q
  by_cases hq : q.Prime
  · let _ : Fact q.Prime := ⟨hq⟩
    rw [normBound, Nat.factorization_mul (by positivity)
      (Nat.descFactorial_pos.mpr (show backLength s.sum (minpoly ℤ u).natDegree ≤ s.sum from min_le_left _ _)).ne', Finsupp.add_apply,
      Nat.factorization_pow, Finsupp.smul_apply,smul_eq_mul,Nat.factorization_def _ hq]
    rcases le_or_gt q (4*(minpoly ℤ u).natDegree) with hl|hl
    · exact (h.norm_small_prime hl).trans (Nat.le_add_right _ _)
    · rw [Nat.factorization_def (s.sum.descFactorial _) hq]
      exact (h.norm_large_prime hl).trans (Nat.le_add_left _ _)
  · rw [Nat.factorization_eq_zero_of_not_prime _ hq]
    exact Nat.zero_le _

end
end Granvik
