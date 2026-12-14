import R6ao
open OMA.S_oeis_a262954
namespace A262954
namespace Tight
open Finset Sift SplitSieve Bilinear Straight Joint
open scoped Classical
noncomputable section
variable {P S B E : Finset ℕ} {k n X Z Y K L H D j m i p q r s d M R A : ℕ}
variable {u v t h b δ z l : ℝ} {a f : ℕ → ℝ}

def broad (P : Finset ℕ) (z : ℝ) :=
  (band P z 2747 4505 ∪ band P z 1373 1502) ∪ band P z 1099 1127
def narrow (P : Finset ℕ) (z : ℝ) :=
  (band P z 3242 4505 ∪ band P z 1831 2253) ∪ band P z 1373 1502 ∪ band P z 1099 1127

theorem broad_le (hz : 500000 ≤ z) (hp : ∀ p ∈ P, p.Prime) :
    ∑ p ∈ broad P z, rate p ≤ 0.987 := by
  unfold broad
  apply (union_rate ..).trans
  apply (add_le_add (union_rate ..) (band1099 hz hp)).trans
  linarith only [band2747 hz hp,band1373 hz hp]

theorem narrow_le (hz : 500000 ≤ z) (hp : ∀ p ∈ P, p.Prime) :
    ∑ p ∈ narrow P z, rate p ≤ 0.987 := by
  unfold narrow
  apply (union_rate ..).trans
  apply (add_le_add (union_rate ..) (band1099 hz hp)).trans
  apply (add_le_add_left (add_le_add_left (union_rate ..) _) _).trans
  linarith only [band3242 hz hp,band1831 hz hp,band1373 hz hp]

def aim (z t : ℝ) := 4501*z ≤ t ∧ t ≤ 5499*z

def slot (z t : ℝ) :=
  (2749*z < t ∧ t < 4501*z) ∨ (1832*z < t ∧ t < 2251*z) ∨
  (1374*z < t ∧ t < 1501*z) ∨ (1099*z < t ∧ t < 1126*z)

theorem miss_slots (hz : 0 < z) (ht : 0 < t) (hu : t ≤ 5300*z)
    (hv : 10000*z ≤ L*t) (h : ∀ k : ℕ, 1 ≤ k → k ≤ L → ¬aim z (k*t)) : slot z t := by
  let k := ⌈4501*z/t⌉₊
  have hk : 0 < k := Nat.ceil_pos.mpr (by positivity)
  have hk' : k ≤ L := Nat.ceil_le.mpr ((div_le_iff₀ ht).mpr (by linarith))
  have hi : 4501*z ≤ k*t := (div_le_iff₀ ht).mp (Nat.le_ceil _)
  have hh : (k:ℝ) < 4501*z/t+1 := Nat.ceil_lt_add_one (by positivity)
  rw [← sub_lt_iff_lt_add,lt_div_iff₀ ht,sub_mul,one_mul] at hh
  have he : 5499*z < k*t := lt_of_not_ge fun he => h k hk hk' ⟨hi,he⟩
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

end
end Tight
namespace Tight
open Finset Sift SplitSieve Bilinear Straight Joint
open scoped Classical
noncomputable section
variable {P S B E : Finset ℕ} {k n X Z Y K L H D j m i p q r s d M R A : ℕ}
variable {u v t h b δ z l : ℝ} {a f : ℕ → ℝ}

def inCell (B : Finset ℕ) (t v : ℝ) := ∀ p ∈ B, t ≤ Real.log p ∧ Real.log p ≤ t+v


theorem avoid (hz : 0 < z) (hv : v ≤ z) {Hot : ℝ → Prop}
    (hh : ∀ t, Hot t → slot z t)
    (ha : ∀ t u, Hot t → Hot u → ¬ aim z (t+u))
    (hp : ∀ p ∈ P, p.Prime) (hl : 500000 ≤ z) :
    ∃ S : Finset ℕ, (∑ p ∈ S, rate p) ≤ 0.987 ∧
      ∀ t, Hot t → ∀ p ∈ P, t ≤ Real.log p → Real.log p ≤ t+v → p ∈ S := by
  by_cases h : ∃ u, Hot u ∧ 1832*z < u ∧ u < 2251*z
  · obtain ⟨u,hu,hu₁,hu₂⟩ := h
    refine ⟨narrow P z,narrow_le hl hp,?_⟩
    intro t ht p hpp ht₁ ht₂
    simp only [narrow,mem_union,band,mem_filter,hpp,true_and]
    rcases hh t ht with h|h|h|h
    · left;left;left
      have h₁ : 3242*z < t := lt_of_not_ge fun h' =>
        ha t u ht hu ⟨by linarith,by linarith⟩
      constructor <;> linarith
    · left;left;right;constructor <;> linarith
    · left;right;constructor <;> linarith
    · right;constructor <;> linarith
  refine ⟨broad P z,broad_le hl hp,?_⟩
  intro t ht p hpp ht₁ ht₂
  simp only [broad,mem_union,band,mem_filter,hpp,true_and]
  rcases hh t ht with he|he|he|he
  · left;left;constructor <;> linarith
  · exact (h ⟨t,ht,he⟩).elim
  · left;right;constructor <;> linarith
  · right;constructor <;> linarith

end
end Tight

end A262954
