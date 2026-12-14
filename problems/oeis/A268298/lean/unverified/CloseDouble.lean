import CentralDouble
open Finset OMA.S_oeis_a268298
namespace A268298

lemma near_central_ratio {u i : ℕ} (hu : 384 ≤ u) (hi : u ≤ i+3) (hi' : i < u) :
    9*(2*u).choose (i+1) ≤ 10*(2*u).choose i := by
  apply (Nat.mul_le_mul_right_iff (by omega : 0 < i+1)).mp
  rw [mul_assoc,Nat.choose_succ_right_eq]
  nlinarith only [Nat.mul_le_mul_left ((2*u).choose i) (by omega : 9*(2*u-i) ≤ 10*(i+1))]

lemma near_central_size {u q : ℕ} (hu : 384 ≤ u) (hq : u<q) :
    2*((2*u).choose u+1) ≤ (2*q).choose (u-1) := by
  have h1 := near_central_ratio hu (by omega : u ≤ u-1+3) (by omega)
  have h2 := near_central_ratio hu (by omega : u ≤ u-2+3) (by omega)
  have h3 := near_central_ratio hu (by omega : u ≤ u-3+3) (by omega)
  have h4 := Nat.choose_le_middle 1 (2*u)
  rw [Nat.choose_one_right,show 2*u/2=u by omega] at h4
  rw [show u-1+1=u by omega] at h1
  rw [show u-2+1=u-1 by omega] at h2
  rw [show u-3+1=u-2 by omega] at h3
  apply le_trans _ (Nat.choose_le_choose _ (show 2*u+1+1 ≤ 2*q by omega))
  have h5 := Nat.choose_succ_succ' (2*u+1) (u-2)
  have h6 := Nat.choose_succ_succ' (2*u) (u-3)
  have h7 := Nat.choose_succ_succ' (2*u) (u-2)
  rw [show u-2+1=u-1 by omega] at h5 h7
  rw [show u-3+1=u-2 by omega] at h6
  omega
#print axioms near_central_size

lemma twice_peak_all {q u : ℕ} (hu : 384 ≤ u) (hq : u < q) (hq' : q ≤ 4*u) :
    2*|G (2*u) q| ≤ (↑((2*q).choose (u-1)):ℤ) := by
  by_cases h : 2*u < q
  · exact twice_peak (by omega) h hq'
  by_cases hh : q=2*u
  · rw [hh,G,B,sub_self,if_neg (by omega : 2*u ≠ 1)];simp
  have h1 := Nat.choose_le_middle (q-1) (2*u)
  rw [show 2*u/2=u by omega] at h1
  have h2 : q.choose (2*u-1) ≤ 1 := by
    rcases eq_or_lt_of_le (by omega : q ≤ 2*u-1) with hq|hq
    · rw [← hq,Nat.choose_self]
    rw [Nat.choose_eq_zero_of_lt hq];omega
  rw [G,if_neg (by omega : q ≠ 1),if_neg (by omega : 2*u ≠ 1),sub_zero,add_zero,B]
  have h3 := abs_sub (F (2*u) q) (F q (2*u))
  simp only [F,abs_mul,abs_pow,abs_neg,abs_one,one_pow,one_mul,Int.abs_natCast] at h3 ⊢
  have := near_central_size hu hq
  omega
#print axioms twice_peak_all
