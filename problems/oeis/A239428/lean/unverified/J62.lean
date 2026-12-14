import J61
namespace A239428.Spread
open OMA.S_oeis_a239428 Finset Sift
open Coarse
open Triple (order)
open _root_.Nat hiding log
open Real (log)
open scoped Classical
noncomputable section
variable {k b x y z n m t j r d p w X Y H N D C : ℕ} {A U : Finset ℕ}

def neighborhoods (H r : ℕ) :=
  (blocks H 1 r).biUnion fun j => Ioc (2*((j-1)*H)) (2*((j-1)*H)+3*H)

theorem neighborhood_card (H r : ℕ) :
    (neighborhoods H r).card ≤ (blocks H 1 r).card * (3*H) := by
  unfold neighborhoods
  apply card_biUnion_le.trans
  simp

theorem covered (hp : p ∈ entries H r) (hi : x < H) :
    p+x ∈ neighborhoods H r := by
  obtain ⟨j,hj,hp⟩ := mem_biUnion.mp hp
  have ht := event_info.mp hp
  have he : j*H = (j-1)*H+H := by
    rw [← Nat.succ_mul (j-1),show (j-1).succ=j by have := (mem_prefix.mp hj).1; omega]
  exact mem_biUnion.mpr ⟨j,hj,mem_Ioc.mpr (by omega)⟩

theorem entries_bound (hk : 3 ≤ k) (hx : (2^k)^40 ≤ r*H) (hh : k ≤ H) :
    (k*(entries H r).card)^2 ≤ 30000*(r*H)*(H*(blocks H 1 r).card) := by
  have ht := spread hk (show (2^k)^40 ≤ 2*(r*H) by omega) hh
    (entries_sub H r) (fun _ hp _ hi => covered hp hi)
  rw [mul_pow,mul_comm (k^2)]
  apply ht.trans
  refine (Nat.mul_le_mul_left _ (neighborhood_card H r)).trans ?_
  exact le_of_eq (by ring)

def windows (H r w : ℕ) :=
  (blocks H 1 r).biUnion fun j =>
    Ioc (intervalCount ((j-1)*H)) (intervalCount ((j-1)*H)+(events H j).card+w)

theorem window_card (H r w : ℕ) :
    (windows H r w).card ≤ (entries H r).card + (blocks H 1 r).card*w := by
  unfold windows
  apply card_biUnion_le.trans
  simp only [Nat.card_Ioc,add_assoc,Nat.add_sub_cancel_left,sum_add_distrib,entries_card,
    sum_const,smul_eq_mul]
  exact le_rfl

end
end A239428.Spread
