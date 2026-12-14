import J81
namespace A239428.Partial
open OMA.S_oeis_a239428 Finset Sift
open Coarse Spread Frequency Filter
open Triple (order)
open _root_.Nat hiding log
open Real (log)
open scoped Classical
noncomputable section
variable {k b x y z n m t j r d p w X Y H N D C L M : ℕ} {A U : Finset ℕ}

theorem unremoved :
    ∀ᶠ N : ℕ in atTop, N ≤ 16*(order N)^2*(missed N 0).card := by
  filter_upwards [dichotomy,eventually_gt_atTop 0] with N h hn
  rcases h 0 with h|h
  · have he : short N 0 = ∅ := by
      ext
      simp [short]
    rw [he,card_empty,mul_zero] at h
    omega
  exact h

theorem grid (hN : 640 ≤ order N)
    (hm : N ≤ 16*(order N)^2*(missed N 0).card)
    (hh : (order N)^2 ≤ H) (hd : H ∣ N) :
    2*N ≤ 2^124*(H*(cells N H 0).card) := by
  have hp : N ≠ 0 := fun h => by simp [h,order] at hN
  let k := order N/80
  have hk : 8 ≤ k := by unfold k;omega
  have hx : (2^k)^80 ≤ N := by
    rw [← pow_mul]
    exact (Nat.pow_le_pow_right (by decide) (Nat.div_mul_le_self ..)).trans
      (Nat.pow_log_le_self 2 hp)
  exact many_cells hk hx (by unfold k;omega)
    ((Nat.pow_le_pow_left (Nat.div_le_self _ _) 2).trans hh) hd hm

theorem lower_family :
    ∀ᶠ X : ℕ in atTop, ∀ M Y : ℕ, 0 < M → 2^23 ≤ Y → 2*Y ≤ X →
      2^132*(order Y+2)^2*M*(order X)^2 ≤ Y →
      X ≤ 2^132*(order Y+2)^2*(goodTotals X M).card := by
  obtain ⟨B,hB⟩ := eventually_atTop.mp (unremoved.and
    (Triple.order_tends.eventually (eventually_ge_atTop 640)))
  filter_upwards [eventually_ge_atTop (2*B),
    Triple.order_tends.eventually (eventually_ge_atTop 1)] with X hX hx
  intro M Y hm hy hy' ht
  let H := (order X)^2
  let N := X/H*H
  have hp : 0 < H := by unfold H;positivity
  have h : 4*H ≤ Y := by
    apply le_trans _ ht
    apply Nat.mul_le_mul_right
    have hd : 1 ≤ (order Y+2)^2 := by exact Nat.one_le_pow _ _ (by omega)
    exact le_trans (by decide : 4 ≤ 2^132)
      ((Nat.le_mul_of_pos_right _ hd).trans (Nat.le_mul_of_pos_right _ hm))
  have hu : N ≤ X := Nat.div_mul_le_self X H
  have hv : X < N+H := by
    unfold N
    rw [← Nat.succ_mul]
    exact (Nat.div_lt_iff_lt_mul hp).mp (Nat.lt_succ_self _)
  obtain ⟨hc,he⟩ := hB N (by omega)
  have hg := grid he hc (Nat.pow_le_pow_left (Nat.log_mono_right hu) 2) (dvd_mul_left H _)
  exact high_count (by omega : 0 < N) hu (by omega) (by omega) (by omega)
    hp ((show X ≤ 2*N by omega).trans hg) hy ht

end
end A239428.Partial
