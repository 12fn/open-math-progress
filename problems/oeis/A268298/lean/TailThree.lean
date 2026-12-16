import DoubleRatio
open Finset OMA.S_oeis_a268298
namespace A268298

lemma mag_four_steps {j P : ℕ} (hj : 0 < j) (h : 8*(j+4)^2 ≤ P) :
    81*mag P j ≤ 16*mag P (j+4) := by
  have h1 := mag_step8 hj (P:=P) (by nlinarith)
  have h2 := mag_step8 (by omega : 0 < j+1) (P:=P) (by nlinarith)
  have h3 := mag_step8 (by omega : 0 < j+2) (P:=P) (by nlinarith)
  have h4 := mag_step8 (by omega : 0 < j+3) h
  linear_combination 27*h1+18*h2+12*h3+8*h4

lemma small_remainder {α : Type*} [DecidableEq α] {P b u : ℕ} (S : Finset α)
    (z : α → ℕ) (w : α → ℤ)
    (hP : 8*u^2 ≤ P) (hb : 0 < b) (hb' : b+5 ≤ u) (hbP : 9*b^2 ≤ P)
    (hne : S.Nonempty) (hinj : Set.InjOn z ↑S) (hpos : ∀ i ∈ S, 0 < z i)
    (hmag : ∀ i ∈ S, |w i| = (mag P (z i) : ℤ)) (hu : ∀ i ∈ S, z i ≤ b) :
    let E := (∑ i ∈ S,w i).natAbs
    0 < E ∧ 2*E ≤ mag P u ∧ E ≤ 2*mag P b := by
  have hne' := signed_sparse S z w hne hinj hpos (fun i hi =>
    (Nat.mul_le_mul_left 9 (Nat.pow_le_pow_left (hu i hi) 2)).trans hbP) hmag
  refine ⟨Int.natAbs_pos.mpr hne',?_,?_⟩
  · have h := small_sum_le (r:=u-4) S z w hinj hpos hmag
      (fun i hi => by have := hu i hi;omega)
    have h1 := mag_total8 (by omega : 0 < u-4) (P:=P)
      ((Nat.mul_le_mul_left 8 (Nat.pow_le_pow_left (Nat.sub_le u 4) 2)).trans hP)
    have h2 := mag_four_steps (by omega : 0 < u-4) (P:=P)
      (by rwa [Nat.sub_add_cancel (by omega : 4 ≤ u)])
    rw [Nat.sub_add_cancel (by omega : 4 ≤ u)] at h2
    omega
  have h := small_sum_le (r:=b+1) S z w hinj hpos hmag
    (fun i hi => Nat.lt_succ_of_le (hu i hi))
  rw [sum_Ico_succ_top (show 1 ≤ b from hb)] at h
  have := mag_total hb hbP
  omega
#print axioms small_remainder
