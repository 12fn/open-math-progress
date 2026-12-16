import GapFive
open Finset OMA.S_oeis_a268298
namespace A268298

lemma gap_five_mag {g : ℕ} (hg : 19 ≤ g) :
    |G (5*g) (3*g)| ≤ (mag (5*g*(3*g)) (g-1) : ℤ) := by
  rw [G_F (by omega) (by omega),F,abs_mul]
  simp only [abs_pow,abs_neg,abs_one,one_pow,one_mul,Int.abs_natCast]
  norm_cast
  rw [mag,show g-1-1=g-2 by omega]
  apply (gap_five_compare hg).trans
  exact Nat.choose_le_choose _ ((Nat.le_div_iff_mul_le (by omega : 0 < g-1)).mpr
    ((Nat.mul_le_mul_left (15*g) (Nat.sub_le g 1)).trans_eq (by ring)))

theorem gap_five {M g : ℕ} (h3 : ¬3 ∣ M) (heq : 5*g*g=M) (hg : 19 ≤ g)
    (h1 : ∀ x : ℕ, x ∣ M → x < 5*g → x ≤ g)
    (h2 : ∀ x : ℕ, x ∣ M → x < g → 5*x ≤ g) : a M ≠ 1 := by
  have hm : 0 < M := by rw [← heq];positivity
  suffices a (3^0*M) ≠ 1 by simpa using this
  refine pair_exclude (k:=0) (D:=5*g) (T:=3*g) (Q:=g) hm h3 heq ((mul_comm g _).trans heq)
    (Or.inr ⟨rfl,rfl⟩) (min_eq_right (by norm_num;omega)) (by omega) (by omega)
    (by omega) (gap_five_mag hg) (by nlinarith) ?_
  intro x y hxy hx hx'
  have hd : x ∣ M := ⟨y,hxy.symm⟩
  have hy : y ∣ M := ⟨x,hxy.symm.trans (mul_comm _ _)⟩
  rcases lt_or_gt_of_ne hx with h|h
  · have := h2 x hd (lt_of_le_of_ne (h1 x hd h) hx')
    omega
  have hh : y < g := by
    by_contra! hn
    exact (Nat.mul_lt_mul_of_lt_of_le h hn (by omega : 0 < y)).ne (heq.trans hxy.symm)
  have := h2 y hy hh
  norm_num
  omega
#print axioms gap_five

lemma gap_negative {q g : ℕ} (hg : 0 < g) (hq : 7 ≤ q) :
    8*g^2 ≤ 3*g*(q*g) ∧
    (∑ i ∈ Ico 1 (g+1), mag (3*g*(q*g)) i) < mag (3*g*(q*g)) (3*g) := by
  have h9 : 9*g^2 ≤ 3*g*(q*g) := by nlinarith [Nat.mul_le_mul_right (g^2) hq]
  refine ⟨by omega,?_⟩
  by_cases h : q=7
  · subst q
    rw [sum_Ico_succ_top (by omega : 1 ≤ g)]
    have ht := mag_total hg h9
    rw [mag_prod hg (show 3*g*(7*g)=g*(21*g) by ring)] at ht ⊢
    rw [mag_prod (by omega : 0 < 3*g) rfl]
    have := gap_seven_compare hg
    omega
  have h8 : 8*g ≤ q*g := Nat.mul_le_mul_right _ (by omega)
  have hc : g ≤ cutoff (3*g) (q*g) := by unfold cutoff;split_ifs <;> omega
  apply lt_of_le_of_lt _ (cutoff_estimate (by omega : 3 ≤ 3*g) (by omega : 3*(3*g) ≤ 2*(q*g))).2
  exact sum_le_sum_of_subset_of_nonneg (Ico_subset_Ico_right (by omega)) (fun _ _ _ => Nat.zero_le _)

theorem gap_seven {M q g : ℕ} (ho : Odd M) (h3 : ¬3 ∣ M)
    (heq : q*g*g=M) (hg : 0 < g) (hq : 7 ≤ q)
    (hgap : ∀ x : ℕ, x ∣ M → x < q*g → x ≤ g) : a M ≠ 1 := by
  intro he
  have he' : a (3^0*M)=1 := by simpa using he
  have h7 := Nat.mul_le_mul_right g hq
  have h := gap_negative hg hq
  obtain ⟨x,y,hx,hy,hxy,hn,hb⟩ := opposing_exists8 h3 he' (by omega : 1 < q*g) hg heq
    (min_eq_left (by norm_num;omega)) (show 3^(0+1)*M=3*g*(q*g) by rw [← heq];ring)
    (by omega) (by omega) h.1 h.2
  have hs := cross_sign ho (by decide : Odd 3) (dvd_refl _) h3 hx (by omega : 1 < q*g) hxy heq hn
  have hlt : x < q*g := by
    by_contra! hh
    have : g < y := by omega
    exact (Nat.mul_lt_mul_of_le_of_lt hh this (by omega : 0 < x)).ne (heq.trans hxy.symm)
  exact (hgap x ⟨y,hxy.symm⟩ hlt).not_gt (lt_of_lt_of_le hb (min_le_right _ _))
#print axioms gap_seven
