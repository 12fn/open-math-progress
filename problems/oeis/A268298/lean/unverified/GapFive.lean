import OddBand
open Finset OMA.S_oeis_a268298
namespace A268298

lemma five_adjacent {g : ℕ} (hg : 2 ≤ g) :
    (5*g).choose (3*g-1) ≤ 4*(5*g).choose (2*g-1) := by
  have h (j : ℕ) (hj : 2*g-1 ≤ j) : (5*g).choose (j+1) ≤ 2*(5*g).choose j := by
    apply (Nat.mul_le_mul_right_iff (by omega : 0 < j+1)).mp
    rw [Nat.choose_succ_right_eq]
    nlinarith [Nat.mul_le_mul_left ((5*g).choose j) (by omega : 5*g-j ≤ 2*(j+1))]
  rw [← Nat.choose_symm (by omega : 3*g-1 ≤ 5*g),show 5*g-(3*g-1)=2*g+1 by omega]
  have h1 := h (2*g-1) le_rfl
  rw [Nat.sub_add_cancel (by omega : 1 ≤ 2*g)] at h1
  have h2 := h (2*g) (by omega)
  omega

lemma fifteen_adjacent {g : ℕ} (hg : 4 ≤ g) :
    (15*g).choose (g-1) ≤ 20*(15*g).choose (g-2) := by
  apply (Nat.mul_le_mul_right_iff (by omega : 0 < g-1)).mp
  have h := Nat.choose_succ_right_eq (15*g) (g-2)
  rw [show g-2+1=g-1 by omega] at h
  rw [h]
  nlinarith [Nat.mul_le_mul_left ((15*g).choose (g-2)) (by omega : 15*g-(g-2) ≤ 20*(g-1))]

set_option maxRecDepth 5000 in
lemma gap_five_compare {g : ℕ} (hg : 19 ≤ g) :
    (5*g).choose (3*g-1) ≤ (15*g).choose (g-2) := by
  by_cases h : 56 ≤ g
  · have h1 : 80*(5*g).choose (2*g-1) < (15*g).choose (1*g-1) :=
      weighted_pair (l:=39) (u:=29) h (by decide) (by decide) (by decide)
        (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide)
    rw [one_mul] at h1
    have h2 := five_adjacent (by omega : 2 ≤ g)
    have h3 := fifteen_adjacent (by omega : 4 ≤ g)
    omega
  have ht : ∀ z : Fin 56, 19 ≤ z.val →
      shortC (5*z.val) (3*z.val-1) ≤ shortC (15*z.val) (z.val-2) := by decide +kernel
  rw [choose_short,choose_short]
  exact ht ⟨g,by omega⟩ hg
#print axioms gap_five_compare

lemma gap_seven_compare {g : ℕ} (hg : 0 < g) :
    3*(21*g).choose (g-1) < (7*g).choose (3*g-1) := by
  by_cases h : 12 ≤ g
  · simpa only [one_mul] using weighted_pair (N:=7) (K:=3) (M:=21) (J:=1)
      (l:=119) (u:=56) (W:=3) h (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide)
  have ht : ∀ z : Fin 12, 0 < z.val →
      3*shortC (21*z.val) (z.val-1) < shortC (7*z.val) (3*z.val-1) := by decide +kernel
  rw [choose_short,choose_short]
  exact ht ⟨g,by omega⟩ hg
#print axioms gap_seven_compare
