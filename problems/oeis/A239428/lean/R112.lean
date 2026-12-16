import R111
namespace A239428.Scale
open OMA.S_oeis_a239428 Triple Lag

def abrupt (n : ℕ) : Prop :=
  (∃ i ≤ order n, 211*F n i < 100*F n (i+1)) ∧
  (127 ≤ order n → ∃ i ≤ order n, 3*F n i + 2^i < F n (i+1))

theorem obstruction {i : ℕ} (hi : 53 ≤ i) (ha : a i ≤ 1) :
    ∃ n > 1000001, abrupt n ∧
      (∀ d ≤ n, (ordered (n-d)).card ≤ 2*(d+1) + Fan.profile n d) ∧
      (∀ D, (pool n D).card ≤ 2) ∧
      ∀ d, 1 ≤ d → d + 53 ≤ n → 2 * (opposite n d).card < (same n d).card := by
  let T : Set ℕ := {v | ∃ k ≥ 53, (ordered k).card = v}
  have hm : (ordered i).card ∈ T := ⟨i,hi,rfl⟩
  let s := sInf T
  have hs : s ≤ 2 := (Nat.sInf_le hm).trans (ordered_small ha)
  have hmin : ∀ j ≥ 53, s ≤ (ordered j).card :=
    fun j hj => Nat.sInf_le (show (ordered j).card ∈ T from ⟨j,hj,rfl⟩)
  have hex : ∃ k, 53 ≤ k ∧ (ordered k).card = s := Nat.sInf_mem ⟨_,hm⟩
  let n := Nat.find hex
  have hn : 53 ≤ n ∧ (ordered n).card = s := Nat.find_spec hex
  have hbad : a n ≤ 1 := le_of_not_gt fun h => (ordered_large h).not_ge (hn.2.le.trans hs)
  have hl : 1000001 < n := lt_of_not_ge fun h => hbad.not_gt (Seg.through_million hn.1 h)
  refine ⟨n,hl,⟨ratio211_jump hl hbad,fun h => triple_jump h hbad⟩,?_,
    fun D => (Finset.card_le_card (pool_sub n D)).trans (hn.2.le.trans hs),?_⟩
  · intro d hd
    exact (Fan.upper hd).trans (Nat.add_le_add_right
      ((Nat.mul_le_mul_left _ (hn.2.le.trans hs)).trans_eq (mul_comm _ _)) _)
  intro d hd hu
  have hc : (ordered (n-d)).card ≠ s :=
    fun h => Nat.find_min hex (show n-d < n by omega) ⟨by omega,h⟩
  have h₁ := hmin (n-d) (by omega)
  have h₂ := hmin (n+d) (by omega)
  have h₃ := lag_diff (by omega : d ≤ n)
  omega

theorem criterion
    (h : ∀ n > 1000001, abrupt n →
      (∃ d ≤ n, 2*(d+1)+Fan.profile n d < (ordered (n-d)).card) ∨
      (∃ D, 2 < (pool n D).card) ∨
      ∃ d, 1 ≤ d ∧ d+53 ≤ n ∧ (same n d).card ≤ 2 * (opposite n d).card) :
    (∀ n : ℕ, 9 < n → 0 < a n) ∧
    (∀ n : ℕ, 1 ≤ n → (a n = 1 ↔ n ∈ ([8, 10, 11, 26, 33, 50, 52] : List ℕ))) := by
  apply reduction.mpr
  intro i hi
  by_contra! ha
  obtain ⟨n,hn,hj,hf,h₁,h₂⟩ := obstruction hi ha
  rcases h n hn hj with ⟨d,hd,he⟩ | ⟨D,hD⟩ | ⟨d,hd,hu,he⟩
  · exact he.not_ge (hf d hd)
  · exact hD.not_ge (h₁ D)
  · exact he.not_gt (h₂ d hd hu)

end A239428.Scale
