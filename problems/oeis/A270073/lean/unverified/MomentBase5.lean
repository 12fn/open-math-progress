import StepMain5
namespace FourSquareRefinement.Moment
open Polynomial Finset
variable {F : Type*} [Field F] [Fintype F] [DecidableEq F] {p : ℕ} {f : F[X]} {x a b c d : F}

noncomputable def χ (x : F) : ℝ := quadraticChar F x

lemma chi_mul (x y : F) : χ (x*y)=χ x*χ y := by unfold χ;rw [map_mul,Int.cast_mul]

lemma chi_zero : χ (0:F)=0 := by simp [χ]
lemma cases' (x : F) : χ x=0 ∨ χ x=1 ∨ χ x= -1 := by
  by_cases hx : x=0
  · exact .inl (hx ▸ chi_zero)
  rcases quadraticChar_dichotomy hx with h|h <;> simp [χ,h]

lemma abs_le (x : F) : |χ x|≤1 := by
  rcases cases' x with h|h|h <;> rw [h] <;> norm_num

lemma chi_eq_zero : χ x=0 ↔ x=0 := by unfold χ;rw [Int.cast_eq_zero,quadraticChar_eq_zero_iff]

lemma sum_estimate (f : F[X]) (hn : f≠0) :
    (∑ x : F, χ (f.eval x))+Fintype.card F ≤
      2*((univ.filter (fun x => χ (f.eval x)=1)).card:ℝ)+f.natDegree := by
  let S := univ.filter (fun x => χ (f.eval x)=1)
  let T := univ.filter (fun x => f.eval x=0)
  have ht : T.card≤f.natDegree := by
    apply (card_le_card (t:=f.roots.toFinset) ?_).trans
    · exact (Multiset.toFinset_card_le _).trans (card_roots' _)
    intro x hx
    rw [Multiset.mem_toFinset,mem_roots hn]
    exact (mem_filter.mp hx).2
  have hu : (∑ x : F, (χ (f.eval x)+1)) ≤
      ∑ x : F, ((if χ (f.eval x)=1 then (2:ℝ) else 0)+(if f.eval x=0 then 1 else 0)) := by
    apply sum_le_sum
    intro x _
    by_cases hx : f.eval x=0
    · simp [hx,chi_zero]
    rcases cases' (f.eval x) with h|h|h
    · exact (hx (chi_eq_zero.mp h)).elim
    · simp [hx,h];norm_num
    norm_num [hx,h]
  rw [sum_add_distrib,sum_const,card_univ,nsmul_eq_mul,mul_one,sum_add_distrib,
    ← sum_filter,← sum_filter,sum_const,sum_const,nsmul_eq_mul,nsmul_eq_mul,mul_one] at hu
  change _ ≤ 2*(S.card:ℝ)+_
  change _ ≤ (S.card:ℝ)*2+T.card at hu
  linarith [show (T.card:ℝ)≤f.natDegree by exact_mod_cast ht]

end FourSquareRefinement.Moment
