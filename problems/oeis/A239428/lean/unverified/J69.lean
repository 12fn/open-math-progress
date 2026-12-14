import J68
namespace A239428.Partial
open OMA.S_oeis_a239428 Finset Sift
open Coarse Spread Frequency Filter
open Triple (order)
open _root_.Nat hiding log
open Real (log)
open scoped Classical
noncomputable section
variable {k b x y z n m t j r d p w X Y H N D C L M : ℕ} {A U : Finset ℕ}

def entries (H : ℕ) (A : Finset ℕ) := A.biUnion (events H)

theorem entries_card (H : ℕ) (A : Finset ℕ) :
    (entries H A).card = ∑ j ∈ A, (events H j).card := by
  apply card_biUnion
  intro i _ j _ h
  rcases lt_or_gt_of_ne h with h|h
  · exact event_disjoint h
  exact (event_disjoint h).symm

theorem entries_sub (hs : ∀ j ∈ A, j*H ≤ N) : entries H A ⊆ (2*N).primesLE := by
  intro p hp
  obtain ⟨j,hj,hp⟩ := mem_biUnion.mp hp
  have h := hs j hj
  have he := (event_info.mp hp).2
  exact mem_primesLE.mpr ⟨he.1.trans (Nat.mul_le_mul_left _ h),he.2⟩

def neighborhoods (H : ℕ) (A : Finset ℕ) :=
  A.biUnion fun j => Ioc (2*((j-1)*H)) (2*((j-1)*H)+3*H)

theorem neighborhood_card (H : ℕ) (A : Finset ℕ) :
    (neighborhoods H A).card ≤ A.card * (3*H) := by
  unfold neighborhoods
  apply card_biUnion_le.trans
  simp

theorem covered (hs : ∀ j ∈ A, 0 < j) (hp : p ∈ entries H A) (hi : x < H) :
    p+x ∈ neighborhoods H A := by
  obtain ⟨j,hj,hp⟩ := mem_biUnion.mp hp
  have ht := event_info.mp hp
  have he : j*H = (j-1)*H+H := by
    rw [← Nat.succ_mul (j-1),show (j-1).succ=j by have := hs j hj; omega]
  exact mem_biUnion.mpr ⟨j,hj,mem_Ioc.mpr (by omega)⟩

theorem entries_bound (hs : ∀ j ∈ A, 0 < j ∧ j*H ≤ N) (hk : 3 ≤ k) (hx : (2^k)^40 ≤ N) (hh : k ≤ H) :
    (k*(entries H A).card)^2 ≤ 30000*(N)*(H*A.card) := by
  have ht := spread hk (show (2^k)^40 ≤ 2*(N) by omega) hh
    (entries_sub (fun _ h => (hs _ h).2)) (fun _ hp _ hi => covered (fun _ h => (hs _ h).1) hp hi)
  rw [mul_pow,mul_comm (k^2)]
  apply ht.trans
  refine (Nat.mul_le_mul_left _ (neighborhood_card H A)).trans ?_
  exact le_of_eq (by ring)

def windows (H : ℕ) (A : Finset ℕ) (w : ℕ) :=
  A.biUnion fun j =>
    Ioc (intervalCount ((j-1)*H)) (intervalCount ((j-1)*H)+(events H j).card+w)

theorem window_card (H : ℕ) (A : Finset ℕ) (w : ℕ) :
    (windows H A w).card ≤ (entries H A).card + A.card*w := by
  unfold windows
  apply card_biUnion_le.trans
  simp only [Nat.card_Ioc,add_assoc,Nat.add_sub_cancel_left,sum_add_distrib,entries_card,
    sum_const,smul_eq_mul]
  exact le_rfl


end
end A239428.Partial
