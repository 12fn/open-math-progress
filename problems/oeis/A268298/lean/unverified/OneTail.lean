import TwiceRange
open Finset OMA.S_oeis_a268298
namespace A268298

lemma one_tail {α : Type*} [DecidableEq α] {P B : ℕ} (S : Finset α)
    (z : α → ℕ) (w : α → ℤ) {i j : α} (hi : i ∈ S) (hj : j ∈ S) (hne : i ≠ j)
    (hinj : Set.InjOn z ↑S) (hpos : ∀ a ∈ S, 0 < z a)
    (hb : 0 < B) (hs : 9*B^2 ≤ P) (hi' : 2*|w i| ≤ |w j|)
    (hj' : 4*(mag P B:ℤ) ≤ |w j|)
    (hsmall : ∀ a ∈ S, a ≠ i → a ≠ j → z a ≤ B ∧ |w a| ≤ (mag P (z a) : ℤ)) :
    ∑ a ∈ S, w a ≠ 0 := by
  let T := (S.erase j).erase i
  have hsub : T ⊆ S := (erase_subset _ _).trans (erase_subset _ _)
  have hT (a : α) (ha : a ∈ T) := hsmall a (hsub ha) (mem_erase.mp ha).1
    (mem_erase.mp (mem_erase.mp ha).2).1
  have hS : T.image z ⊆ Ico 1 (B+1) := by
    intro y hy
    obtain ⟨a,ha,rfl⟩ := mem_image.mp hy
    have hh := (hT a ha).1
    exact mem_Ico.mpr ⟨hpos a (hsub ha),by omega⟩
  have h1 := sum_le_sum_of_subset_of_nonneg (f := mag P) hS (fun _ _ _ => Nat.zero_le _)
  rw [sum_image (hinj.mono hsub),sum_Ico_succ_top hb] at h1
  have h2 := mag_total hb hs
  have h3 : |∑ a ∈ T, w a| < 2*(mag P B:ℤ) := by
    apply lt_of_le_of_lt (abs_sum_le_sum_abs w T)
    apply lt_of_le_of_lt (sum_le_sum (s:=T) (fun a ha => (hT a ha).2))
    exact_mod_cast h1.trans_lt (show _ < 2*mag P B by rw [two_mul];exact Nat.add_lt_add_right h2 _)
  intro he
  rw [← sum_erase_add _ _ hj,← sum_erase_add _ _ (mem_erase.mpr ⟨hne,hi⟩)] at he
  change (∑ a ∈ T,w a) + w i + w j = 0 at he
  have h4 := abs_add_le (∑ a ∈ T,w a) (w i)
  rw [eq_neg_of_add_eq_zero_left he,abs_neg] at h4
  omega

lemma twice_peak {p D : ℕ} (hd : 15 ≤ D) (hp : 2*D < p) (hu : p ≤ 4*D) :
    2*|G (2*D) p| ≤ (↑((2*p).choose (D-1)):ℤ) := by
  have h := twice_range hd hp.le hu
  have h1 : (2*D).choose (p-1) ≤ 1 := by
    rcases eq_or_ne (2*D) (p-1) with h|h
    · rw [← h,Nat.choose_self]
    rw [Nat.choose_eq_zero_of_lt (by omega : 2*D < p-1)];omega
  have h2 := Nat.choose_pos (by omega : 2*D-1 ≤ p)
  rw [G,if_neg (by omega : p ≠ 1),if_neg (by omega : 2*D ≠ 1),sub_zero,add_zero,B]
  have hh := abs_sub (F (2*D) p) (F p (2*D))
  simp only [F,abs_mul,abs_pow,abs_neg,abs_one,one_pow,one_mul,Int.abs_natCast] at hh ⊢
  omega

lemma even_tail_small {p d x y t c : ℕ} (hp : p.Prime) (hd : 0 < d)
    (ht : 3 ≤ t) (hc : t*d=3*c) (hxy : x*y=2*d*p)
    (hx : x ≠ p) (hx' : x ≠ 2*p) : min (t*y) x ≤ 2*c := by
  rcases prime_cofactor_pair hp hxy with ⟨hpx,_⟩|⟨_,hxl⟩
  · obtain ⟨a,rfl⟩ := hpx
    have heq : y*a=2*d := by apply Nat.mul_right_cancel hp.pos;rw [← hxy];ring
    have ha : 3 ≤ a := by
      by_contra! hn
      interval_cases a
      · rw [mul_zero] at heq;omega
      · rw [mul_one] at hx;contradiction
      exact hx' (mul_comm _ _)
    apply le_trans (min_le_left _ _)
    have hy : 3*y ≤ 2*d := by nlinarith
    nlinarith [Nat.mul_le_mul_left t hy]
  exact le_trans (min_le_right _ _) ((Nat.le_of_dvd (by omega) hxl).trans (by nlinarith))
#print axioms twice_peak
