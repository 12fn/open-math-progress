import Pivot
namespace A262954.LongLine
open Finset Sift SplitSieve Bilinear Straight Joint Tight
open scoped Classical
noncomputable section
variable {P S B E : Finset ℕ} {k n X Z Y K L H D j m i p q r s d M R A : ℕ}
variable {u v t h b δ z l w : ℝ} {a f : ℕ → ℝ} {c : ℕ}
open MainWeight (root Fine)
open Bands (leftEnd rightEnd modSet span' threshold)
open Divide (Test fieldP inP log_root prime_or top)


theorem band2494 (hz : 500000 ≤ z) (hp : ∀ p ∈ P, p.Prime) :
    ∑ p ∈ band P z 2494 4012, rate p ≤ 725/1000 := by
  have ht : charge 2494 ((4012-2494)/16) 16 ≤ 725/1000 := by decide +kernel
  have h := (charge_bound (by norm_num : (0:ℚ) < 2494)
    (by norm_num : (0:ℚ) < (4012-2494)/16) hz hp 16).trans (Rat.cast_le.mpr ht)
  norm_num at h ⊢
  exact h

theorem band2983 (hz : 500000 ≤ z) (hp : ∀ p ∈ P, p.Prime) :
    ∑ p ∈ band P z 2983 4012, rate p ≤ 449/1000 := by
  have ht : charge 2983 ((4012-2983)/16) 16 ≤ 449/1000 := by decide +kernel
  have h := (charge_bound (by norm_num : (0:ℚ) < 2983)
    (by norm_num : (0:ℚ) < (4012-2983)/16) hz hp 16).trans (Rat.cast_le.mpr ht)
  norm_num at h ⊢
  exact h

theorem band1662 (hz : 500000 ≤ z) (hp : ∀ p ∈ P, p.Prime) :
    ∑ p ∈ band P z 1662 2007, rate p ≤ 285/1000 := by
  have ht : charge 1662 ((2007-1662)/16) 16 ≤ 285/1000 := by decide +kernel
  have h := (charge_bound (by norm_num : (0:ℚ) < 1662)
    (by norm_num : (0:ℚ) < (2007-1662)/16) hz hp 16).trans (Rat.cast_le.mpr ht)
  norm_num at h ⊢
  exact h

theorem band1246 (hz : 500000 ≤ z) (hp : ∀ p ∈ P, p.Prime) :
    ∑ p ∈ band P z 1246 1338, rate p ≤ 108/1000 := by
  have ht : charge 1246 ((1338-1246)/16) 16 ≤ 108/1000 := by decide +kernel
  have h := (charge_bound (by norm_num : (0:ℚ) < 1246)
    (by norm_num : (0:ℚ) < (1338-1246)/16) hz hp 16).trans (Rat.cast_le.mpr ht)
  norm_num at h ⊢
  exact h

theorem band997 (hz : 500000 ≤ z) (hp : ∀ p ∈ P, p.Prime) :
    ∑ p ∈ band P z 997 1005, rate p ≤ 13/1000 := by
  have ht : charge 997 ((1005-997)/16) 16 ≤ 13/1000 := by decide +kernel
  have h := (charge_bound (by norm_num : (0:ℚ) < 997)
    (by norm_num : (0:ℚ) < (1005-997)/16) hz hp 16).trans (Rat.cast_le.mpr ht)
  norm_num at h ⊢
  exact h


def broad (P : Finset ℕ) (z : ℝ) :=
  (band P z 2494 4012 ∪ band P z 1246 1338) ∪ band P z 997 1005
def narrow (P : Finset ℕ) (z : ℝ) :=
  (band P z 2983 4012 ∪ band P z 1662 2007) ∪ band P z 1246 1338 ∪ band P z 997 1005

theorem broad_le (hz : 500000 ≤ z) (hp : ∀ p ∈ P, p.Prime) :
    ∑ p ∈ broad P z, rate p ≤ 0.96 := by
  unfold broad
  apply (union_rate ..).trans
  apply (add_le_add (union_rate ..) (band997 hz hp)).trans
  linarith only [band2494 hz hp,band1246 hz hp]

theorem narrow_le (hz : 500000 ≤ z) (hp : ∀ p ∈ P, p.Prime) :
    ∑ p ∈ narrow P z, rate p ≤ 0.96 := by
  unfold narrow
  apply (union_rate ..).trans
  apply (add_le_add (union_rate ..) (band997 hz hp)).trans
  apply (add_le_add_left (add_le_add_left (union_rate ..) _) _).trans
  linarith only [band2983 hz hp,band1662 hz hp,band1246 hz hp]

def aim (z t : ℝ) := 4010*z ≤ t ∧ t ≤ 4990*z

def slot (z t : ℝ) :=
  (2495*z < t ∧ t < 4010*z) ∨ (1663*z < t ∧ t < 2006*z) ∨
  (1247*z < t ∧ t < 1337*z) ∨ (998*z < t ∧ t < 1003*z)

theorem miss_slots (hz : 0 < z) (ht : 0 < t) (hu : t ≤ 4990*z)
    (hv : 10000*z ≤ L*t) (h : ∀ k : ℕ, 1 ≤ k → k ≤ L → ¬aim z (k*t)) : slot z t := by
  let k := ⌈4010*z/t⌉₊
  have hk : 0 < k := Nat.ceil_pos.mpr (by positivity)
  have hk' : k ≤ L := Nat.ceil_le.mpr ((div_le_iff₀ ht).mpr (by linarith))
  have hi : 4010*z ≤ k*t := (div_le_iff₀ ht).mp (Nat.le_ceil _)
  have hh : (k:ℝ) < 4010*z/t+1 := Nat.ceil_lt_add_one (by positivity)
  rw [← sub_lt_iff_lt_add,lt_div_iff₀ ht,sub_mul,one_mul] at hh
  have he : 4990*z < k*t := lt_of_not_ge fun he => h k hk hk' ⟨hi,he⟩
  have hb : k < 6 := by
    by_contra! h₁
    have h₂ : (6:ℝ) ≤ k := by exact_mod_cast h₁
    nlinarith
  unfold slot
  interval_cases k <;> norm_num at he hh
  · linarith
  · left;constructor <;> linarith
  · right;left;constructor <;> linarith
  · right;right;left;constructor <;> linarith
  · right;right;right;constructor <;> linarith




theorem avoid (hz : 0 < z) (hv : v ≤ z) {Hot : ℝ → Prop}
    (hh : ∀ t, Hot t → slot z t)
    (ha : ∀ t u, Hot t → Hot u → ¬ aim z (t+u))
    (hp : ∀ p ∈ P, p.Prime) (hl : 500000 ≤ z) :
    ∃ S : Finset ℕ, (∑ p ∈ S, rate p) ≤ 0.96 ∧
      ∀ t, Hot t → ∀ p ∈ P, t ≤ Real.log p → Real.log p ≤ t+v → p ∈ S := by
  by_cases h : ∃ u, Hot u ∧ 1663*z < u ∧ u < 2006*z
  · obtain ⟨u,hu,hu₁,hu₂⟩ := h
    refine ⟨narrow P z,narrow_le hl hp,?_⟩
    intro t ht p hpp ht₁ ht₂
    simp only [narrow,mem_union,Tight.band,mem_filter,hpp,true_and]
    rcases hh t ht with h|h|h|h
    · left;left;left
      have h₁ : 2983*z < t := lt_of_not_ge fun h' =>
        ha t u ht hu ⟨by linarith,by linarith⟩
      constructor <;> linarith
    · left;left;right;constructor <;> linarith
    · left;right;constructor <;> linarith
    · right;constructor <;> linarith
  refine ⟨broad P z,broad_le hl hp,?_⟩
  intro t ht p hpp ht₁ ht₂
  simp only [broad,mem_union,Tight.band,mem_filter,hpp,true_and]
  rcases hh t ht with he|he|he|he
  · left;left;constructor <;> linarith
  · exact (h ⟨t,ht,he⟩).elim
  · left;right;constructor <;> linarith
  · right;constructor <;> linarith

end
end A262954.LongLine
