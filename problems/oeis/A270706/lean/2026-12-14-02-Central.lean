import AxisBound
namespace A270706
namespace Curve
open Finset
noncomputable section

abbrev side (σ : ℤ) (X : ℕ) := pointsIn (start σ X) X

def center (X : ℕ) := side 1 X ∪ side (-1) X

lemma sides_disjoint (X : ℕ) : Disjoint (side 1 X) (side (-1) X) := by
  apply disjoint_left.mpr
  intro x hx hy
  obtain ⟨i,_,rfl⟩ := (loc_mem (Or.inl rfl) _ _).mp hx
  obtain ⟨j,_,hj⟩ := (loc_mem (Or.inr rfl) _ _).mp hy
  simp [loc] at hj
  omega

lemma center_bound {X : ℕ} {x : ℤ} (hx : x ∈ center X) :
    x ≠ 0 ∧ -(X:ℤ) ≤ x ∧ x ≤ X := by
  rcases mem_union.mp hx with h|h
  · obtain ⟨i,hi,rfl⟩ := (loc_mem (Or.inl rfl) _ _).mp h
    have := mem_range.mp hi
    simp only [loc,one_mul]; omega
  · obtain ⟨i,hi,rfl⟩ := (loc_mem (Or.inr rfl) _ _).mp h
    have := mem_range.mp hi
    simp only [loc,neg_one_mul]; omega

lemma center_window {n X : ℕ} (hn : 3*X^4 ≤ n) {x : ℤ} (hx : x ∈ center X) :
    (4*(X:ℤ)^2)^2 < shift n x := by
  rcases mem_union.mp hx with h|h
  · obtain ⟨i,hi,rfl⟩ := (loc_mem (Or.inl rfl) _ _).mp h
    exact window (Or.inl rfl) hn (mem_range.mp hi)
  · obtain ⟨i,hi,rfl⟩ := (loc_mem (Or.inr rfl) _ _).mp h
    exact window (Or.inr rfl) hn (mem_range.mp hi)

lemma center_active {n X : ℕ} (hn : 3*X^4 ≤ n) : center X ⊆ active n := by
  intro x hx
  obtain ⟨hne,h1,h2⟩ := center_bound hx
  have ht := Nat.le_self_pow (by decide : 4 ≠ 0) X
  exact mem_filter.mpr ⟨mem_Icc.mpr (by omega),hne,
    (sq_nonneg _).trans_lt (center_window hn hx)⟩

lemma center_cut {n X T : ℕ} (hn : 3*X^4 ≤ n) (ht : T < X^2) {x : ℤ}
    (hx : x ∈ center X) : T + bend x < cutoff n := by
  obtain ⟨_,hl,hu⟩ := center_bound hx
  have hh : x^2 ≤ (X:ℤ)^2 := by
    nlinarith [mul_nonneg (sub_nonneg.mpr hu) (show 0 ≤ (X:ℤ)+x by omega)]
  have ht' : X ≤ X^2 := Nat.le_self_pow (by decide) _
  have ht'' : (X:ℤ) ≤ (X:ℤ)^2 := by exact_mod_cast ht'
  have he : bend x ≤ 3*X^2 := by
    unfold bend
    have hv : 2*x^2+x ≤ 3*(X:ℤ)^2 := by linarith
    have : 2*x^2+x ≤ ((3*X^2:ℕ):ℤ) := by exact_mod_cast hv
    omega
  have he' : 4*X^2 ≤ cutoff n := by
    rw [cutoff,Nat.le_sqrt]; nlinarith
  omega

lemma center_axis {n X L : ℕ} (hn : 3*X^4 ≤ n) (hl : 10*L^6 ≤ X) (hL : 0 < L) :
    (∑ x ∈ center X, axisCount (shift n x).toNat) ≤ 6*((X/L:ℕ)+1:ℤ) := by
  rw [center,sum_union (sides_disjoint X),side,side,axis_sum (Or.inl rfl),axis_sum (Or.inr rfl)]
  have h1 := axial_bound (Or.inl rfl) hn hl hL
  have h2 := axial_bound (Or.inr rfl) hn hl hL
  omega

def plainSum (n X : ℕ) := ∑ x ∈ center X, total (shift n x).toNat

theorem plain_bound {n X L : ℕ} (hn : 3*X^4 ≤ n) (hl : 10*L^6 ≤ X) (hL : 0 < L)
    (hf : ¬DoubleRep n) : 0 ≤ plainSum n X ∧ plainSum n X ≤ 2+6*((X/L:ℕ)+1:ℤ) := by
  constructor
  · refine sum_nonneg fun x hx => ?_
    have h := (mem_filter.mp (center_active hn hx)).2.2
    have := shift_mod n x
    rw [←half_card (show (shift n x).toNat % 8 = 1 by omega)]
    positivity
  have hh := score_subset (center_active hn)
  have h := (score_four n).not.mpr hf
  rw [score_eq] at h hh
  rw [sum_sub_distrib] at hh
  have := center_axis hn hl hL
  unfold plainSum
  omega

end
end Curve
end A270706
