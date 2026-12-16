import J69
namespace A239428.Partial
open OMA.S_oeis_a239428 Finset Sift
open Coarse Spread Frequency Filter
open Triple (order)
open _root_.Nat hiding log
open Real (log)
open scoped Classical
noncomputable section
variable {k b x y z n m t j r d p w X Y H N D C L M : ℕ} {A U : Finset ℕ}

theorem distribute (hk : 3 ≤ k) (hn : (2^k)^80 ≤ N) (hh : k^2 ≤ H)
    (hs : ∀ j ∈ A, 0 < j ∧ j*H ≤ N)
    (hu : U ⊆ (ceiling N k).primesLE)
    (hw : ∀ p ∈ U, ∀ i < H/k, p+i ∈ windows H A (H/k))
    (hm : N ≤ 310000*(U.card*k^2)) :
    N ≤ 2^124*(H*A.card) := by
  have ha : k ≤ H/k := (Nat.le_div_iff_mul_le (by omega)).mpr (by rwa [← sq])
  have he := spread hk (Nat.le_add_left _ _) ha hu hw
  let V := (entries H A).card+A.card*(H/k)
  have ht : U.card^2 * k^2 ≤ 5000*ceiling N k * V :=
    he.trans (Nat.mul_le_mul_left _ (window_card ..))
  have hv : k*V ≤ k*(entries H A).card+H*A.card := by
    rw [show k*V = k*(entries H A).card+k*(H/k)*A.card by unfold V;ring]
    exact Nat.add_le_add_left (Nat.mul_le_mul_right _ (Nat.mul_div_le H k)) _
  have hp : 0 < N := lt_of_lt_of_le (by positivity) hn
  apply Spread.combine hp _ (entries_bound hs hk ((Nat.pow_le_pow_right (by positivity)
      (by decide : 40 ≤ 80)).trans hn) ((Nat.le_self_pow (by decide) k).trans hh))
  apply le_of_mul_le_mul_left _ hp
  calc
    _ ≤ (310000*(U.card*k^2))^2 := by rw [← sq];gcongr
    _ = 310000^2*(U.card^2 * k^2) * k^2 := by ring
    _ ≤ 310000^2*(5000*ceiling N k*V)*k^2 := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ ht)
    _ = 310000^2*5000*(ceiling N k*k)*(k*V) := by ring
    _ ≤ 310000^2*5000*(7*N)*(k*(entries H A).card+H*A.card) :=
      Nat.mul_le_mul (Nat.mul_le_mul_left _ (ceiling_bound hk hn)) hv
    _ = _ := by unfold toll;ring

end
end A239428.Partial
