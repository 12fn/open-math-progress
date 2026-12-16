import SelectG
namespace Granvik
open Polynomial OMA.S_oeis_a275345
noncomputable section

variable {p i d K : ℕ} [Fact p.Prime]

lemma falling_v (hi : i ≤ d) :
    padicValNat p (d.descFactorial i) ≤ i / (p-1) + Nat.log p d := by
  have hp := (Fact.out : p.Prime)
  rw [Nat.descFactorial_eq_factorial_mul_choose, padicValNat.mul
    (Nat.factorial_ne_zero _) (Nat.choose_pos hi).ne',
    ← Nat.factorization_def _ hp,← Nat.factorization_def _ hp]
  exact Nat.add_le_add (Nat.factorization_factorial_le_div_pred hp _) Nat.factorization_choose_le_log

variable {s t : Multiset ℕ} {u : ℝ}

lemma MatchAt.norm_index (h : MatchAt s t u) (hK : 0 < K) :
    ∃ i ≤ s.sum, K*padicValInt p ((minpoly ℤ u).eval 1) + i ≤
      (minpoly ℤ u).natDegree + K*padicValNat p (s.sum.descFactorial i) := by
  have hm : (X+1 : ℤ[X]).Monic := by simpa using monic_X_add_C (1 : ℤ)
  have hd : (X+1 : ℤ[X]).natDegree = 1 := by simpa using natDegree_X_add_C (1 : ℤ)
  have hq : (minpoly ℤ u).comp (X+1) ∣ shifted s := by
    obtain ⟨r,hr⟩ := h.left_dvd
    rw [shifted,hr,mul_comp]
    exact dvd_mul_of_dvd_right (dvd_mul_right _ _) _
  have hdeg := h.degree_bounds
  have hv := select_factor (p := p)
    ((minpoly.monic h.integral).comp hm (by omega)) hq
    (shifted_zero (by omega)) (shifted_dvd s) hK
  rwa [coeff_zero_eq_eval_zero,eval_comp,eval_add,eval_X,eval_one,zero_add,
    natDegree_comp,hd,mul_one] at hv

lemma MatchAt.norm_eval_bound (h : MatchAt s t u) :
    padicValInt p ((minpoly ℤ u).eval 1) ≤
      (minpoly ℤ u).natDegree / (p-1) + Nat.log p s.sum := by
  have hp := (Fact.out : p.Prime).two_le
  obtain ⟨i,hi,he⟩ := h.norm_index (p := p) (show 0 < p-1 by omega)
  have hle := Nat.mul_le_mul_left (p-1) (falling_v (p := p) hi)
  rw [Nat.mul_add] at hle
  have hl := Nat.mul_div_le i (p-1)
  have hineq : (p-1) * (padicValInt p ((minpoly ℤ u).eval 1) - Nat.log p s.sum) ≤
      (minpoly ℤ u).natDegree := by
    rw [Nat.mul_sub]
    omega
  have := (Nat.le_div_iff_mul_le (by omega : 0 < p-1)).mpr
    (by rwa [mul_comm] : (padicValInt p ((minpoly ℤ u).eval 1) - Nat.log p s.sum) *
      (p-1) ≤ (minpoly ℤ u).natDegree)
  omega


lemma falling_mono {i j d : ℕ} (hi : i ≤ j) (hj : j ≤ d) :
    padicValNat p (d.descFactorial i) ≤ padicValNat p (d.descFactorial j) := by
  have hv := Nat.factorial_dvd_factorial (Nat.sub_le_sub_left hi d)
  have h1 : d.descFactorial i ∣ d.descFactorial j := by
    apply (mul_dvd_mul_iff_left (Nat.factorial_ne_zero (d-j))).mp
    rw [Nat.factorial_mul_descFactorial hj, ← Nat.factorial_mul_descFactorial (hi.trans hj)]
    exact mul_dvd_mul_right hv _
  rw [← Nat.factorization_def _ (Fact.out : p.Prime),
      ← Nat.factorization_def _ (Fact.out : p.Prime)]
  exact Nat.factorization_le_iff_dvd (Nat.descFactorial_pos.mpr (hi.trans hj)).ne'
    (Nat.descFactorial_pos.mpr hj).ne' |>.mpr h1 |> fun hh => hh p

def backLength (d g : ℕ) : ℕ := min d (4*g*Nat.log 2 d)

lemma MatchAt.norm_large_prime (h : MatchAt s t u) (hp : 4*(minpoly ℤ u).natDegree < p) :
    padicValInt p ((minpoly ℤ u).eval 1) ≤
    padicValNat p (s.sum.descFactorial (backLength s.sum (minpoly ℤ u).natDegree)) := by
  let g := (minpoly ℤ u).natDegree
  let d := s.sum
  have hg : 2 ≤ g := h.degree_bounds.1
  let w := padicValInt p ((minpoly ℤ u).eval 1)
  by_cases hz : w = 0
  · rw [show padicValInt p ((minpoly ℤ u).eval 1) = 0 from hz]
    exact Nat.zero_le _
  obtain ⟨i,hi,he⟩ := h.norm_index (p := p) (show 0 < 2*g by omega)
  change 2*g*w+i ≤ g+2*g*padicValNat p (d.descFactorial i) at he
  have hw : w ≤ padicValNat p (d.descFactorial i) := by
    by_contra! hh
    have hh' := Nat.mul_le_mul_left (2*g) (show padicValNat p (d.descFactorial i)+1 ≤ w from hh)
    rw [Nat.mul_add,Nat.mul_one] at hh'
    omega
  have hlow := Nat.mul_le_mul_left (2*g) (show 1 ≤ w by omega)
  rw [Nat.mul_one] at hlow
  have hbig := Nat.mul_le_mul_left (4*g) (falling_v (p := p) hi)
  rw [Nat.mul_add] at hbig
  have ht := (Nat.mul_le_mul_right (i/(p-1)) (show 4*g ≤ p-1 by omega)).trans
    (Nat.mul_div_le i (p-1))
  have hii : i ≤ 4*g*Nat.log p d := by
    change 4*g*padicValNat p (d.descFactorial i) ≤ 4*g*(i/(p-1))+4*g*Nat.log p d at hbig
    linarith
  apply hw.trans
  apply falling_mono _ (min_le_left _ _)
  exact le_min hi (hii.trans (Nat.mul_le_mul_left _
    (Nat.log_anti_left (by decide : 1 < 2) (Fact.out : p.Prime).two_le)))

end
end Granvik
