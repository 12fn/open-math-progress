import J63
namespace A239428.Spread
open OMA.S_oeis_a239428 Finset Sift
open Coarse
open Triple (order)
open _root_.Nat hiding log
open Real (log)
open scoped Classical
noncomputable section
variable {k b x y z n m t j r d p w X Y H N D C : ℕ} {A U : Finset ℕ}

theorem height_spread (hk : 3 ≤ k) (hx : x ≤ r*H) (hh : k^2 ≤ H) :
    (height x)^2*k^2 ≤ 5000*ceiling (r*H) k *
      ((entries H r).card+(blocks H 1 r).card*(H/k)) := by
  have hs : (intervalCount x).primesLE ⊆ (ceiling (r*H) k).primesLE := by
    intro p hp
    obtain ⟨he,hp⟩ := mem_primesLE.mp hp
    apply mem_primesLE.mpr
    exact ⟨he.trans ((Nat.sub_le _ _).trans
      ((Nat.monotone_primeCounting (Nat.mul_le_mul_left 2 hx)).trans (Nat.le_add_right ..))),hp⟩
  have hw : k ≤ H/k := (Nat.le_div_iff_mul_le (by omega)).mpr (by rwa [← sq])
  have he := spread hk (Nat.le_add_left _ _) hw hs
    (fun _ hp _ hi => level_cover hx hp hi)
  rw [primesLE_card_eq_primeCounting] at he
  exact he.trans (Nat.mul_le_mul_left _ (window_card ..))

theorem height_bound (hk : 3 ≤ k) (hn : (2^k)^80 ≤ r*H)
    (hx : x ≤ r*H) (hh : k^2 ≤ H) :
    (height x*k^2)^2 ≤ 35000*(r*H) *
      (k*(entries H r).card+H*(blocks H 1 r).card) := by
  let U := (entries H r).card+(blocks H 1 r).card*(H/k)
  have hu : k*U ≤ k*(entries H r).card+H*(blocks H 1 r).card := by
    rw [show k*U = k*(entries H r).card+k*(H/k)*(blocks H 1 r).card by unfold U;ring]
    exact Nat.add_le_add_left (Nat.mul_le_mul_right _ (Nat.mul_div_le H k)) _
  calc
    _ = height x ^ 2 * k^2 * k^2 := by ring
    _ ≤ 5000 * ceiling (r*H) k * U * k^2 :=
      Nat.mul_le_mul_right _ (height_spread hk hx hh)
    _ = 5000 * (ceiling (r*H) k*k) * (k*U) := by ring
    _ ≤ 5000 * (7*(r*H)) * (k*(entries H r).card+H*(blocks H 1 r).card) :=
      Nat.mul_le_mul (Nat.mul_le_mul_left _ (ceiling_bound hk hn)) hu
    _ = _ := by ring

end
end A239428.Spread
