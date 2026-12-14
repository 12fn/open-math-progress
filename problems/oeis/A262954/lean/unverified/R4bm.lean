import R4bl
open OMA.S_oeis_a262954
namespace A262954
namespace Moments
open Finset Sift
open SplitSieve hiding scale
open Straight hiding pool scale
open RedLog (pool mem_pool pool_sub scale factors rate negRate mu)
open A262954.Uniform (roots roots_ok)
open scoped Classical
noncomputable section
variable {n i p q j k K J r H M X Y b W N : ℕ} {S T d e : Finset ℕ} {t u : ℝ}
variable {c : ℕ × ℕ} {F G : ℕ → ℕ} {a : Input} {U : ℕ → ℕ}

def bucket (S : Finset ℕ) (U : ℕ → ℕ) (v : ℕ) := S.filter fun p => U p = v
def profile (U : ℕ → ℕ) (d : Finset ℕ) (v : ℕ) := (bucket d U v).card
def bump (v : ℕ) (F : ℕ → ℕ) (b : ℕ) := F b + if v = b then 1 else 0

def profiles (N : ℕ) : ℕ → Finset (ℕ → ℕ)
  | 0 => {0}
  | k+1 => ((range N) ×ˢ profiles N k).image fun u => bump u.1 u.2

theorem profile_count (N k : ℕ) : (profiles N k).card ≤ N^k := by
  induction k with
  | zero => simp [profiles]
  | succ k ih =>
    rw [profiles,pow_succ']
    apply card_image_le.trans
    rw [card_product,card_range]
    exact Nat.mul_le_mul_left _ ih

theorem profile_insert (hp : p ∉ d) (U : ℕ → ℕ) :
    profile U (insert p d) = bump (U p) (profile U d) := by
  funext v
  simp only [profile,bucket,bump,filter_insert]
  split
  · rw [card_insert_of_notMem (by simp [hp])]
  simp

theorem profile_mem (hu : ∀ p ∈ d, U p < N) : profile U d ∈ profiles N d.card := by
  induction d using Finset.induction_on with
  | empty =>
    rw [card_empty,profiles,mem_singleton]
    funext v
    simp [profile,bucket]
  | @insert p d hp ih =>
    rw [card_insert_of_notMem hp,profile_insert hp,profiles]
    exact mem_image.mpr ⟨(U p,profile U d),mem_product.mpr
      ⟨mem_range.mpr (hu p (mem_insert_self ..)),ih (fun q hq => hu q (mem_insert_of_mem hq))⟩,rfl⟩

theorem profile_sum (hu : ∀ p ∈ d, U p < N) (f : ℕ → ℕ) :
    ∑ v ∈ range N, profile U d v * f v = ∑ p ∈ d, f (U p) := by
  rw [← sum_fiberwise_of_maps_to (show ∀ p ∈ d, U p ∈ range N
    from fun p hp => mem_range.mpr (hu p hp))]
  refine sum_congr rfl fun v _ => ?_
  have he : ∀ p ∈ bucket d U v, f (U p) = f v := fun p hp => congrArg f (mem_filter.mp hp).2
  unfold bucket at he
  rw [sum_congr rfl he,sum_const,smul_eq_mul]
  rfl


theorem profile_card (hu : ∀ p ∈ d, U p < N) :
    ∑ v ∈ range N, profile U d v = d.card := by
  simpa using profile_sum hu (fun _ => 1)

def base (n J : ℕ) := mesh n J * bits n + 2

theorem base_pos (n J : ℕ) : 1 ≤ base n J := by unfold base; omega

theorem slot_lt (hd : d ⊆ ground n) (J k : ℕ) :
    ∀ p ∈ d, slot n J k p < base n J := fun p hp => Nat.lt_succ_of_le (slot_le (hd hp) J k)

def group (S : Finset ℕ) (U F : ℕ → ℕ) :=
  S.powerset.filter fun d => profile U d = F

theorem group_mem : d ∈ group S U F ↔ d ⊆ S ∧ profile U d = F := by simp [group]

theorem same_cell (hd : d ∈ cell n J k b) (he : e ⊆ ground n)
    (hp : profile (slot n J k) e = profile (slot n J k) d) :
    e ∈ cell n J k b := by
  obtain ⟨hd,hb⟩ := mem_filter.mp hd
  obtain ⟨hd,hk⟩ := mem_filter.mp hd
  have h₁ := slot_lt (mem_powerset.mp hd) J k
  have h₂ := slot_lt he J k
  refine mem_filter.mpr ⟨mem_filter.mpr ⟨mem_powerset.mpr he,?_⟩,?_⟩
  · rw [← profile_card h₂,hp,profile_card h₁,hk]
  rw [bin,← profile_sum h₂ (fun j => j),hp,profile_sum h₁]
  exact hb

def shapes (n J k b : ℕ) :=
  (cell n J k b).image (profile (slot n J k))

theorem shapes_le (hk : k ≤ J) (n b : ℕ) : (shapes n J k b).card ≤ base n J ^ J := by
  have he : shapes n J k b ⊆ profiles (base n J) k := by
    intro F h
    obtain ⟨d,hd,rfl⟩ := mem_image.mp h
    obtain ⟨hs,he⟩ := mem_filter.mp (mem_filter.mp hd).1
    have h := profile_mem (slot_lt (mem_powerset.mp hs) J k)
    rwa [he] at h
  exact (card_le_card he).trans ((profile_count ..).trans
    (Nat.pow_le_pow_right (base_pos n J) hk))

theorem fiber_group (h : F ∈ shapes n J k b) :
    (cell n J k b).filter (fun d => profile (slot n J k) d = F) =
      group (ground n) (slot n J k) F := by
  obtain ⟨d,hd,rfl⟩ := mem_image.mp h
  ext e
  rw [mem_filter,group_mem]
  exact ⟨fun h => ⟨mem_powerset.mp (mem_filter.mp (mem_filter.mp h.1).1).1,h.2⟩,
    fun h => ⟨same_cell hd h.1 h.2,h.2⟩⟩

end
end Moments


end A262954
