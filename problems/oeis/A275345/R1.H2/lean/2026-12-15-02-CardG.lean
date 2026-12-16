import ArchG
namespace Granvik
open Polynomial OMA.S_oeis_a275345
noncomputable section


variable {s t : Multiset ℕ} {u : ℝ}

lemma divisor_card (hs : ∀ e ∈ s, 1 ≤ e) : 2^s.card ≤ sigPolyVal s 2 := by
  induction s using Multiset.induction_on with
  | empty => simp [sigPolyVal]
  | cons a s ih =>
    have ha := hs _ (Multiset.mem_cons_self _ _)
    rw [Multiset.card_cons,pow_succ,mul_comm]
    refine Nat.mul_le_mul (show 2 ≤ a+1 by omega) (ih (fun e he => hs _ (Multiset.mem_cons_of_mem he))) |>.trans ?_
    · simp [sigPolyVal,Nat.choose_succ_self_right]

lemma MatchAt.card_radius (h : MatchAt s t u) :
    2^s.card ≤ 5 * radiusBound s.sum (minpoly ℤ u).natDegree ^ 3 := by
  have hu := h.hu
  have hv : u ≤ 4/5 := by
    by_contra! hh
    have he := HR_strictMono h.hs h.sn (by norm_num : (0:ℝ) ≤ 4/5) hh h.hv
    exact (HR_four_fifths_gt_one h.hs h.sn).not_ge (he.le.trans h.es.le)
  have hs := (summable_sigPolyVal_norm s hu.le h.hv).le_tsum 2 (fun j _ => by positivity)
  rw [tsum_sigPolyVal_of_HR_eq_one h.hs h.sn hu h.hv h.es,
    ← one_div, le_div_iff₀ (mul_pos hu (sub_pos.mpr h.hv))] at hs
  have hlt : (sigPolyVal s 2 : ℝ) * u^3 ≤ 5 := by
    nlinarith [mul_nonneg (show 0 ≤ (sigPolyVal s 2 : ℝ)*u^3 by positivity)
      (show 0 ≤ 4-5*u by linarith)]
  have hh := pow_le_pow_left₀ zero_le_one h.radius_bound 3
  rw [one_pow,mul_pow] at hh
  have he := (le_mul_of_one_le_right (Nat.cast_nonneg (α := ℝ) (sigPolyVal s 2)) hh)
  rw [← mul_assoc] at he
  have hz := he.trans (mul_le_mul_of_nonneg_right hlt (by positivity))
  exact (divisor_card h.hs).trans (by exact_mod_cast hz)

lemma radius_pow {d g : ℕ} (hd : 1 ≤ d) (hg : g ≤ d) :
    radiusBound d g ≤ 2^(1+27*g*(Nat.log 2 d+1)^2) := by
  let L := Nat.log 2 d+1
  have hl : 1 ≤ L := Nat.succ_pos _
  have hl' : 1 ≤ 4*d := by omega
  have h4 : 4*d ≤ 2^(3*L) := by
    calc
      4*d ≤ 2^2*2^L := Nat.mul_le_mul_left 4 (Nat.lt_pow_succ_log_self (by decide) d).le
      _ ≤ _ := by rw [← pow_add]; exact Nat.pow_le_pow_right (by decide) (by omega)
  have h1 : (4*g).factorial^L ≤ (4*d)^(4*g*L) := by
    rw [pow_mul]
    exact Nat.pow_le_pow_left ((Nat.factorial_le_pow _).trans
      (Nat.pow_le_pow_left (by omega) _)) _
  have h2 : d.descFactorial (backLength d g) ≤ (4*d)^(4*g*L) := by
    apply (Nat.descFactorial_le_pow _ _).trans
    apply (Nat.pow_le_pow_left (by omega : d ≤ 4*d) _).trans
    exact Nat.pow_le_pow_right hl' ((min_le_right _ _).trans
      (Nat.mul_le_mul_left _ (Nat.le_succ _)))
  have h3 : (4*d)^(g-1) ≤ (4*d)^(g*L) :=
    Nat.pow_le_pow_right hl' ((Nat.sub_le _ _).trans (Nat.le_mul_of_pos_right _ hl))
  have hh := Nat.mul_le_mul h3 (Nat.mul_le_mul h1 h2)
  rw [← pow_add,← pow_add] at hh
  have hh' := hh.trans (Nat.pow_le_pow_left h4 _)
  rw [← pow_mul, show 3*L*(g*L+(4*g*L+4*g*L)) = 27*g*L^2 by ring] at hh'
  rw [radiusBound,normBound,pow_add (2 : ℕ) 1,pow_one,two_mul]
  exact Nat.add_le_add (Nat.one_le_pow _ _ (by decide)) hh'

lemma MatchAt.card_limit (h : MatchAt s t u) :
    s.card ≤ 6 + 81*(minpoly ℤ u).natDegree*(Nat.log 2 s.sum+1)^2 := by
  have hd := h.degree_bounds
  have hg := radius_pow (d := s.sum) (g := (minpoly ℤ u).natDegree) (by omega) (by omega)
  have he := h.card_radius.trans (Nat.mul_le_mul (by decide : 5 ≤ 2^3)
    (Nat.pow_le_pow_left hg _))
  rw [← pow_mul,← pow_add,Nat.pow_le_pow_iff_right (by decide : 1 < 2)] at he
  exact he.trans (le_of_eq (by ring))

end
end Granvik
