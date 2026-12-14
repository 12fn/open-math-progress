import R67
namespace A239428.Fall
open OMA.S_oeis_a239428 A239428.Ramp
open Finset

theorem criterion (h : ∀ m ≥ 1000001, 4+(ends m).card < (ordered m).card) :
    (∀ n : ℕ, 9 < n → 0 < a n) ∧
    (∀ n : ℕ, 1 ≤ n → (a n = 1 ↔ n ∈ ([8, 10, 11, 26, 33, 50, 52] : List ℕ))) := by
  apply reduction.mpr
  intro n hn
  rcases le_or_gt n 1000001 with hi|hi
  · exact Seg.through_million hn hi
  by_contra! hh
  have ht := ends_cover (n-1)
  rw [Nat.sub_add_cancel (by omega)] at ht
  have := ordered_small hh
  have := h (n-1) (by omega)
  omega

theorem big_end {m D : ℕ} (hd : 0 < D)
    (hc : (ordered m).card + D*(ordered (m+1)).card ≤ D*(ordered m).card) :
    ∃ i < 2*D, (ordered m).card ≤ (2*D)^2 * (ends (m+i)).card := by
  let d := 2*D
  have hh : 0 < d := by unfold d;omega
  obtain ⟨i,hi,he⟩ := exists_max_image (range d) (fun j => (ends (m+j)).card)
    (by simp [hh.ne'])
  have ht := sum_le_card_nsmul (range d) _ _ he
  rw [card_range,smul_eq_mul] at ht
  have hu := fall m d
  have hv := long_bound m d
  change ∃ i < d, (ordered m).card ≤ d^2 * (ends (m+i)).card
  refine ⟨i,mem_range.mp hi,?_⟩
  have he : d*(ordered (m+1)).card + 2*(ordered m).card ≤ d*(ordered m).card :=
    by unfold d;linarith only [hc]
  linarith only [he,hv,Nat.mul_le_mul_left d hu,Nat.mul_le_mul_left d ht,
    Nat.zero_le (long m d).card]
end A239428.Fall
