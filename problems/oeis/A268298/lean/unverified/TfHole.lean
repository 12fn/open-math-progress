import TfBase
open Finset OMA.S_oeis_a268298
namespace A268298

open Filter MeasureTheory Topology Set ArithmeticFunction

lemma tf_choose_cmp {a b n : ℕ} (hab : a≤b) (hb : b≤n/2) :
    n.choose a ≤ n.choose b := by
  induction b,hab using Nat.le_induction with
  | base => exact le_rfl
  | succ b _ ih =>
    exact (ih (by omega)).trans (Nat.choose_le_succ_of_lt_half_left (by omega))

lemma tf_choose_between {a b n : ℕ} (hab : a≤b) (hn : b+a≤n) :
    n.choose a ≤ n.choose b := by
  by_cases h : b≤n/2
  · exact tf_choose_cmp hab h
  rw [←Nat.choose_symm (by omega : b≤n)]
  exact tf_choose_cmp (by omega) (by omega)

lemma tf_abs_F (n m : ℕ) : |F n m|=(n.choose (m-1):ℤ) := by
  simp [F,abs_mul,abs_pow]

lemma tf_hole {n m r : ℕ} (hr : 2≤r) (hm : r+2≤ m) (hn : m≤n) :
    |G n m| ≤ (n.choose r:ℤ)+1 ∨ (n.choose (r+1):ℤ) ≤ |G n m| := by
  rw [G,B,if_neg (by omega : m≠1),if_neg (by omega : n≠1),sub_zero,add_zero]
  by_cases he : m=n
  · left;rw [he,sub_self,abs_zero];positivity
  by_cases ht : n-m+1≤r
  · left
    have hu : m.choose (n-1) ≤ 1 := by
      rcases (show n-1=m ∨ m<n-1 by omega) with h|h
      · rw [h,Nat.choose_self]
      · rw [Nat.choose_eq_zero_of_lt h];omega
    have hv : n.choose (m-1) ≤ n.choose r := by
      rw [←Nat.choose_symm (by omega : m-1≤n)]
      exact tf_choose_between (by omega) (by omega)
    refine (abs_sub _ _).trans ?_
    rw [tf_abs_F,tf_abs_F]
    exact_mod_cast Nat.add_le_add hv hu
  · right
    rw [show F m n=0 by rw [F,Nat.choose_eq_zero_of_lt (by omega : m<n-1)];simp,
      sub_zero,tf_abs_F]
    exact_mod_cast tf_choose_between (by omega : r+1≤ m-1) (by omega : m-1+(r+1)≤n)

lemma tf_hole_max {a b r : ℕ} (hr : 2≤r) (hm : r+2≤ min a b) :
    |G a b| ≤ ((max a b).choose r:ℤ)+1 ∨ ((max a b).choose (r+1):ℤ) ≤ |G a b| := by
  rcases le_total a b with h|h
  · rw [max_eq_right h,G_swap,abs_neg]
    exact tf_hole hr (by omega) h
  · rw [max_eq_left h]
    exact tf_hole hr (by omega) h
