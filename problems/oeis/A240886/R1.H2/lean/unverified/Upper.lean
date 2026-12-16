import Score
namespace TernaryBound
open Finset OMA.S_oeis_a240886 OMA.R_oeis_a240886_R1

def rough (l : List ℕ) (n : ℕ) :=
  if avoided l n then (Nat.digits 3 n).sum else 0

lemma segment_eq {l : List ℕ} {w d a : ℕ} (hl : ∀ p ∈ l, 2 ≤ p)
    (h : a + 2^d ≤ 3^w) :
    segment l w d a = ∑ i ∈ range (2^d), rough l (a+i) := by
  rw [segment, score_eq]
  apply sum_congr rfl
  intro i hi
  rw [mem_range] at hi
  simp only [sum_trits w (a+i) (by omega), test_survivors hl hi, rough]

lemma s_le {w n : ℕ} (h : n < 3^w) : (Nat.digits 3 n).sum ≤ 2*w := by
  rw [← sum_trits w n h]
  calc
    _ ≤ ∑ _i ∈ range w, 2 := sum_le_sum fun i _ => by omega
    _ = _ := by simp [mul_comm]

lemma missed {l : List ℕ} {n : ℕ} (hl : ∀ p ∈ l, 2 ≤ p) (hn : n.Prime)
    (h : ¬avoided l n) : n ∈ l := by
  unfold avoided at h
  push Not at h
  obtain ⟨p, hp, hpn⟩ := h
  rcases (Nat.dvd_prime hn).mp hpn with rfl|rfl
  · have := hl _ hp
    omega
  · exact hp

lemma segment_upper {l : List ℕ} {w d a : ℕ} (hl : ∀ p ∈ l, 2 ≤ p)
    (h : a + 2^d ≤ 3^w) (ha : ∀ p ∈ l, p < a) :
    digitSumPrimesBelow (a+2^d) ≤ digitSumPrimesBelow a + segment l w d a := by
  rw [segment_eq hl h, digitSumPrimesBelow, digitSumPrimesBelow,
    sum_filter, sum_filter, sum_range_add]
  apply Nat.add_le_add_left
  apply sum_le_sum
  intro i _
  split_ifs with pn
  · have good : avoided l (a+i) := by
      by_contra bad
      have := ha _ (missed hl pn bad)
      omega
    simp [rough, good]
  · exact Nat.zero_le _

lemma initial_upper {l : List ℕ} {w d : ℕ} (hl : ∀ p ∈ l, 2 ≤ p)
    (h : 2^d ≤ 3^w) :
    digitSumPrimesBelow (2^d) ≤ segment l w d 0 + l.length*(2*w) := by
  rw [segment_eq hl (by simpa using h), digitSumPrimesBelow, sum_filter]
  let lost := (range (2^d)).filter (· ∈ l)
  have hcard : lost.card ≤ l.length :=
    (card_le_card (show lost ⊆ l.toFinset from fun _ hx =>
      List.mem_toFinset.mpr (mem_filter.mp hx).2)).trans l.toFinset_card_le
  calc
    _ ≤ ∑ i ∈ range (2^d), (rough l (0+i) + if i ∈ l then 2*w else 0) := by
      refine sum_le_sum ?_
      intro i hi
      by_cases pn : i.Prime
      · by_cases hv : avoided l i
        · simp [pn, rough, hv]
        · simp [pn, rough, hv, missed hl pn hv, s_le ((mem_range.mp hi).trans_le h)]
      · simp [pn]
    _ ≤ _ := by
      rw [sum_add_distrib, ← sum_filter, sum_const, smul_eq_mul]
      exact Nat.add_le_add_left (Nat.mul_le_mul_right _ hcard) _

