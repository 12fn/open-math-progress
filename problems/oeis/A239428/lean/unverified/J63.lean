import J62
namespace A239428.Spread
open OMA.S_oeis_a239428 Finset Sift
open Coarse
open Triple (order)
open _root_.Nat hiding log
open Real (log)
open scoped Classical
noncomputable section
variable {k b x y z n m t j r d p w X Y H N D C : ℕ} {A U : Finset ℕ}

theorem level_cover (hx : x ≤ r*H) (hp : p ∈ (intervalCount x).primesLE)
    (hi : y < w) : p+y ∈ windows H r w := by
  induction r generalizing x with
  | zero =>
    rw [zero_mul] at hx
    have : x=0 := by omega
    rw [this,show intervalCount 0 = 0 by decide] at hp
    rw [show (0:ℕ).primesLE = ∅ by decide] at hp
    simp at hp
  | succ r ih =>
    have hu : windows H r w ⊆ windows H (r+1) w := by
      intro z hz
      obtain ⟨j,hj,h⟩ := mem_biUnion.mp hz
      exact mem_biUnion.mpr ⟨j,extend H 1 r hj,h⟩
    rcases le_or_gt x (r*H) with h|h
    · exact hu (ih h hp)
    obtain ⟨he,hp⟩ := mem_primesLE.mp hp
    rcases le_or_gt p (intervalCount (r*H)) with hl|hl
    · exact hu (ih le_rfl (mem_primesLE.mpr ⟨hl,hp⟩))
    obtain ⟨z,hz,he'⟩ := cross h.le hl he
    rw [Nat.succ_mul r H] at hx
    have hm : r+1 ∈ blocks H 1 (r+1) := by
      apply mem_prefix.mpr
      have hh := mem_Ioc.mp hz
      refine ⟨by omega,le_rfl,z,Cyclic.single_pack (he'.symm ▸ hp),?_⟩
      rw [Nat.succ_mul r H,one_mul]
      omega
    refine mem_biUnion.mpr ⟨r+1,hm,?_⟩
    rw [Nat.add_sub_cancel,events_card]
    have ht := increase h.le hx
    exact mem_Ioc.mpr (by omega)

def ceiling (N k : ℕ) := primeCounting (2*N) + (2^k)^40

theorem ceiling_bound (hk : 3 ≤ k) (hx : (2^k)^80 ≤ N) : ceiling N k*k ≤ 7*N := by
  have hh : (2^k)^40 ≤ N := (Nat.pow_le_pow_right (by positivity) (by decide : 40 ≤ 80)).trans hx
  have hm : (2^k)^40*k ≤ N := by
    apply (Nat.mul_le_mul_left _ (enough_power k)).trans
    rw [← pow_add]
    exact hx
  have ht := count_bound hk (show (2^k)^40 ≤ 2*N by omega)
  rw [ceiling,add_mul]
  omega

end
end A239428.Spread
