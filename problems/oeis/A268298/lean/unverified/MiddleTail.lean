import MiddleCommon
open Finset OMA.S_oeis_a268298
namespace A268298

lemma small_sum_le {α : Type*} {P r : ℕ} (S : Finset α)
    (z : α → ℕ) (w : α → ℤ)
    (hinj : Set.InjOn z ↑S) (hpos : ∀ i ∈ S, 0 < z i)
    (hmag : ∀ i ∈ S, |w i| = (mag P (z i) : ℤ))
    (hu : ∀ i ∈ S, z i < r) :
    (∑ i ∈ S, w i).natAbs ≤ ∑ i ∈ Ico 1 r, mag P i := by
  have hs : S.image z ⊆ Ico 1 r := by
    intro a ha
    obtain ⟨i,hi,rfl⟩ := mem_image.mp ha
    exact mem_Ico.mpr ⟨hpos i hi,hu i hi⟩
  have hh := sum_le_sum_of_subset_of_nonneg (f:=mag P) hs (fun _ _ _ => Nat.zero_le _)
  rw [sum_image hinj] at hh
  have h := abs_sum_le_sum_abs w S
  rw [sum_congr rfl hmag,← Nat.cast_sum,← Int.natCast_natAbs] at h
  exact le_trans (by exact_mod_cast h) hh

lemma middle_tail_lt {α : Type*} [DecidableEq α] {p q : ℕ} (S : Finset α)
    (z : α → ℕ) (w : α → ℤ)
    (hp : 1152 ≤ p) (hq : 3*p < q) (hne : S.Nonempty)
    (hinj : Set.InjOn z ↑S) (hpos : ∀ i ∈ S, 0 < z i)
    (hmag : ∀ i ∈ S, |w i| = (mag (3*(p*q)) (z i) : ℤ))
    (hu : ∀ i ∈ S, z i ≤ p/384) :
    (∑ i ∈ S,w i) + ↑(A p q) - ↑(B' p q) ≠ 0 := by
  let P := 3*(p*q)
  let R := (∑ i ∈ S,w i).natAbs
  have hs : 9*p^2 ≤ P := by dsimp [P];nlinarith
  have hh {x : ℕ} (hx : x ≤ p) : 9*x^2 ≤ P :=
    (Nat.mul_le_mul_left 9 (Nat.pow_le_pow_left hx _)).trans hs
  have hne' := signed_sparse S z w hne hinj hpos
    (fun i hi => hh ((hu i hi).trans (by omega))) hmag
  have hr : 0 < R := Int.natAbs_pos.mpr hne'
  have h1 : R < mag P (p-1) := by
    apply lt_of_le_of_lt _ (mag_total (by omega : 0 < p-1) (hh (by omega)))
    exact small_sum_le S z w hinj hpos hmag (fun i hi => by have := hu i hi;omega)
  have h2 := mag_double (by omega : 0 < p-1) (P:=P) (by rwa [Nat.sub_add_cancel (by omega : 1 ≤ p)])
  rw [Nat.sub_add_cancel (by omega : 1 ≤ p),
    mag_prod (by omega : 0 < p) (show P=p*(3*q) by dsimp [P];ring)] at h2
  have h3 : 2*R ≤ A p q := by unfold A;omega
  have h5 := mag_total (by omega : 0 < p/384) (hh (by omega))
  have h6 : R ≤ 2*mag P (p/384) := by
    have hsum := small_sum_le (r:=p/384+1) S z w hinj hpos hmag
      (fun i hi => Nat.lt_succ_of_le (hu i hi))
    change R ≤ ∑ i ∈ Ico 1 (p/384+1), mag P i at hsum
    rw [sum_Ico_succ_top (by omega : 1 ≤ p/384)] at hsum
    omega
  intro he
  exact middle_arith hp hq hr (by unfold R;omega) h3 h6
#print axioms middle_tail_lt
