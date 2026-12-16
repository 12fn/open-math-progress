import TailOrder
namespace Granvik
open Polynomial OMA.S_oeis_a275345
noncomputable section


variable {s t : Multiset ℕ} {a b j : ℕ} {u : ℝ}

lemma three_pair_order {x y z w : ℝ} (he : x+3=y+z) (hx : 9 ≤ x)
    (hy : 4 ≤ y) (hz : 5 ≤ z) (hw : 1 ≤ w) :
    (1+x/w)*(1+1/w)^3 ≤ (1+y/w)*((1+(z-1)/w)*(1+1/w)) := by
  rw [pow_succ,← mul_assoc,← mul_assoc]
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  have hp : 4*(x-2) ≤ y*(z-1) := by
    nlinarith [mul_nonneg (show 0 ≤ y-4 by linarith) (show 0 ≤ z-5 by linarith)]
  field_simp
  linarith [mul_le_mul_of_nonneg_right hp (by positivity : 0 ≤ w),
    mul_nonneg (show 0 ≤ 2*x-9 by linarith) (show 0 ≤ w-1 by linarith),
    congrArg (fun r : ℝ => r*w^2) he]

lemma MatchAt.single_long_tail (h : MatchAt (a ::ₘ s) (b ::ₘ t) u) (hs : s.sum=3)
    (hl : 5 ≤ t.sum) (hu : t.sum ≤ 13) : t = {t.sum} := by
  have he := h.hd
  rw [Multiset.sum_cons,Multiset.sum_cons,hs] at he
  have hd := h.large_weight
  rw [Multiset.sum_cons,hs] at hd
  have hc := h.flip.multi
  rw [Multiset.card_cons] at hc
  by_cases ht : t.card = 1
  · obtain ⟨i,rfl⟩ := Multiset.card_eq_one.mp ht
    simp
  obtain ⟨j,hj,hgt⟩ := h.growth_cross
  rw [growth_cons,growth_cons] at hgt
  have hr := growth_max s j
  rw [hs] at hr
  have hm := tail_two_lower (s := t) (fun i hi => h.ht _ (Multiset.mem_cons_of_mem hi))
    (by omega) hj
  rw [Nat.cast_sub (by omega), Nat.cast_one] at hm
  exfalso
  apply hgt.not_ge
  apply (mul_le_mul_of_nonneg_left hr (by positivity : 0 ≤ 1+(a:ℝ)/j)).trans
  apply le_trans _ (mul_le_mul_of_nonneg_left hm (by positivity))
  exact three_pair_order (by exact_mod_cast he)
    (by exact_mod_cast (show 9 ≤ a by omega)) (by exact_mod_cast (show 4 ≤ b by omega))
    (by exact_mod_cast hl) (by exact_mod_cast hj)

lemma MatchAt.three_limit (h : MatchAt (a ::ₘ s) (b ::ₘ t) u) (hs : s.sum=3)
    (hu : t.sum ≤ 13) (hd : 47 ≤ a+3) : t.sum ≤ 7 := by
  by_contra! hl
  have he := h.hd
  rw [Multiset.sum_cons,Multiset.sum_cons,hs] at he
  obtain ⟨j,hj,hgt⟩ := h.growth_cross
  have hr := growth_upper (a ::ₘ s) j hj
  rw [growth_cons a 1,Nat.cast_one,div_one,Multiset.sum_cons,hs,Nat.cast_add,
    Nat.cast_ofNat] at hr
  have hh := growth_max s 1
  rw [hs] at hh
  norm_num at hh
  have ht := growth_min t j
  rw [growth_cons b] at hgt
  have hlt := lt_of_le_of_lt (mul_le_mul_of_nonneg_left ht
    (show 0 ≤ 1+(b:ℝ)/j by positivity)) (hgt.trans_le hr)
  have ha : (a:ℝ)+3=b+(t.sum:ℝ) := by exact_mod_cast he
  have hb : 8 ≤ (b:ℝ) := by exact_mod_cast (show 8 ≤ b by omega)
  have hc : 8 ≤ (t.sum:ℝ) := by exact_mod_cast hl
  have hd' : 47 ≤ (a:ℝ)+3 := by exact_mod_cast hd
  field_simp at hlt
  linarith [congrArg (fun x : ℝ => x*j) ha,
    mul_le_mul_of_nonneg_left hh (show 0 ≤ 1+(a:ℝ) by positivity),
    mul_nonneg (sub_nonneg.mpr hb) (sub_nonneg.mpr hc)]

end
end Granvik
