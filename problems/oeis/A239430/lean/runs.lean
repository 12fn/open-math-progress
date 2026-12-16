import Mathlib

/-!
# A prime count and a square count in two summand intervals

Source: https://oeis.org/A239430 (Zhi-Wei Sun)
Credit: @pyaf
-/

namespace OMA.S_oeis_a239430

/-- Number of primes in the interval (k, 2k]. -/
def intervalCount (k : ℕ) : ℕ := Nat.primeCounting (2 * k) - Nat.primeCounting k

/-- A239430, indexed from 1. The two summands have distinct roles. -/
def a (n : ℕ) : ℕ :=
  ((Finset.Ico 1 n).filter fun k =>
    (intervalCount k).Prime ∧ IsSquare (intervalCount (n - k))).card

end OMA.S_oeis_a239430
open OMA.S_oeis_a239430
namespace A239430
open Nat Finset

def P (k : ℕ) := if (intervalCount k).Prime then 1 else 0
def S (m : ℕ) := if 0 < m ∧ IsSquare (intervalCount m) then 1 else 0

def conv (f g : ℕ → ℕ) (n : ℕ) :=
  ∑ k ∈ range (n+1), f k * g (n-k)

lemma a_eq (n : ℕ) : a n = conv P S n := by
  have he : ((Ico 1 n).filter fun k =>
        (intervalCount k).Prime ∧ IsSquare (intervalCount (n-k))) =
      ((range (n+1)).filter fun k => (intervalCount k).Prime ∧
        (0 < n-k ∧ IsSquare (intervalCount (n-k)))) := by
    ext k
    simp only [mem_filter, mem_range, mem_Ico]
    by_cases h : k = 0
    · subst k
      simp [intervalCount,Nat.not_prime_zero]
    · grind
  rw [a, he, card_filter, conv]
  refine sum_congr rfl fun k _ => ?_
  unfold P S
  split_ifs <;> simp_all only [mul_one,mul_zero]
  tauto

def shift (f : ℕ → ℕ) (n : ℕ) := f (n+1)
def interiorAt (f : ℕ → ℕ) (n : ℕ) := min (f n) (f (n+1))
def leftAt (f : ℕ → ℕ) (n : ℕ) := f (n+1) - f n
def rightAt (f : ℕ → ℕ) (n : ℕ) := f n - f (n+1)

lemma conv_left {f : ℕ → ℕ} (hf : f 0 = 0) (g : ℕ → ℕ) (n : ℕ) :
    conv f g (n+1) = conv (shift f) g n := by
  simp only [conv, sum_range_succ' (n := n+1), hf, zero_mul, add_zero,
    Nat.add_sub_add_right, shift]

lemma conv_right {g : ℕ → ℕ} (hg : g 0 = 0) (f : ℕ → ℕ) (n : ℕ) :
    conv f g (n+1) = conv f (shift g) n := by
  rw [conv, sum_range_succ, Nat.sub_self, hg, mul_zero, add_zero, conv]
  apply sum_congr rfl
  intro k hk
  rw [mem_range] at hk
  rw [show n+1-k = n-k+1 by omega, shift]


lemma split_left (f g : ℕ → ℕ) (n : ℕ) :
    conv f g n = conv (interiorAt f) g n + conv (rightAt f) g n := by
  simp only [conv, ← sum_add_distrib, ← add_mul]
  apply sum_congr rfl
  intro i _
  congr 1
  unfold interiorAt rightAt
  omega

lemma split_right (f g : ℕ → ℕ) (n : ℕ) :
    conv f g n = conv f (interiorAt g) n + conv f (rightAt g) n := by
  simp only [conv, ← sum_add_distrib, ← mul_add]
  apply sum_congr rfl
  intro i _
  congr 1
  unfold interiorAt rightAt
  omega

lemma shift_left (f g : ℕ → ℕ) (n : ℕ) :
    conv (shift f) g n = conv (interiorAt f) g n + conv (leftAt f) g n := by
  simp only [conv, ← sum_add_distrib, ← add_mul]
  apply sum_congr rfl
  intro i _
  congr 1
  unfold shift interiorAt leftAt
  omega

lemma shift_right (f g : ℕ → ℕ) (n : ℕ) :
    conv f (shift g) n = conv f (interiorAt g) n + conv f (leftAt g) n := by
  simp only [conv, ← sum_add_distrib, ← mul_add]
  apply sum_congr rfl
  intro i _
  congr 1
  unfold shift interiorAt leftAt
  omega


/-- Number of runs along the diagonal of sum n+1. -/
def runs (n : ℕ) := conv (leftAt P) S n + conv (interiorAt P) (rightAt S) n
def joins := conv (interiorAt P) (interiorAt S)
def starts := conv (leftAt P) (leftAt S)
def ends (n : ℕ) := conv (rightAt P) (rightAt S) (n+1)

lemma runs_count (n : ℕ) : a (n+1) = runs n + joins n := by
  rw [a_eq, conv_left (show P 0 = 0 by decide), shift_left,
    split_right (interiorAt P) S, runs, joins]
  omega

lemma runs_step (n : ℕ) : runs (n+1) + ends n = runs n + starts n := by
  unfold runs ends starts
  rw [add_assoc, ← split_left P (rightAt S), conv_left (show P 0 = 0 by decide),
      conv_right (show S 0 = 0 by decide), shift_right, shift_left,
      split_right (leftAt P) S]
  omega

lemma runs_sum (n : ℕ) :
    runs n + ∑ i ∈ range n, ends i = ∑ i ∈ range n, starts i := by
  induction n with
  | zero => rw [sum_range_zero, sum_range_zero]; decide
  | succ n ih =>
    rw [sum_range_succ, sum_range_succ]
    have := runs_step n
    omega

theorem endpoint_criterion (n : ℕ) : 2 ≤ a (n+1) ↔
    2 + ∑ i ∈ range n, ends i ≤ joins n + ∑ i ∈ range n, starts i := by
  rw [runs_count, ← runs_sum]
  omega


def together (n : ℕ) := conv (rightAt P) (rightAt S) n
def mixed (n : ℕ) :=
  conv (leftAt P) (rightAt S) n + conv (rightAt P) (leftAt S) n

theorem curvature (n : ℕ) :
    a n + a (n+2) + mixed n = 2 * a (n+1) + together n + starts n := by
  have hp : P 0 = 0 := by decide
  have hs : S 0 = 0 := by decide
  have h0 := a_eq n
  rw [split_left,split_right,split_right (rightAt P)] at h0
  have h1 := a_eq (n+1)
  rw [conv_left hp, shift_left, split_right, split_right (leftAt P)] at h1
  have h1' := a_eq (n+1)
  rw [conv_right hs, split_left, shift_right, shift_right (rightAt P)] at h1'
  have h2 := a_eq (n+2)
  rw [conv_left hp, conv_right hs, shift_left, shift_right, shift_right (leftAt P)] at h2
  unfold together starts mixed
  omega

lemma continuations (n : ℕ) (h : 3 + together n + starts n ≤ a n + a (n+2)) :
    2 ≤ a (n+1) := by
  have hc := curvature n
  omega


lemma conv_pos_of {f g : ℕ → ℕ} {n k : ℕ} (hk : k ≤ n)
    (hf : 0 < f k) (hg : 0 < g (n-k)) : 0 < conv f g n := by
  exact (Nat.mul_pos hf hg).trans_le
    (single_le_sum (f := fun j => f j * g (n-j)) (fun _ _ => Nat.zero_le _)
      (mem_range.mpr (Nat.lt_succ_of_le hk)))

lemma runs_pos {n : ℕ} (ha : 0 < a (n+1)) : 0 < runs n := by
  rw [a_eq,conv_left (show P 0 = 0 by decide),conv] at ha
  have hex : ∃ k, k ≤ n ∧ 0 < P (k+1) ∧ 0 < S (n-k) := by
    by_contra! h
    have hz : ∑ k ∈ range (n+1), shift P k * S (n-k) = 0 := by
      apply sum_eq_zero
      intro k hk
      rw [mem_range] at hk
      by_cases hp : 0 < P (k+1)
      · rw [Nat.eq_zero_of_le_zero (h k (by omega) hp), mul_zero]
      · rw [shift, Nat.eq_zero_of_le_zero (not_lt.mp hp), zero_mul]
    omega
  let k := Nat.find hex
  obtain ⟨hk,hp,hs⟩ := Nat.find_spec hex
  change k ≤ n at hk
  change 0 < P (k+1) at hp
  change 0 < S (n-k) at hs
  unfold runs
  by_cases h0 : P k = 0
  · have : 0 < leftAt P k := by unfold leftAt; omega
    have := conv_pos_of hk this hs
    omega
  · have hk0 : k ≠ 0 := by intro h; rw [h] at h0; exact h0 (by decide)
    have hn : S (n-k+1) = 0 := by
      by_contra hc
      apply Nat.find_min hex (show k-1 < k by omega)
      rw [Nat.sub_add_cancel (by omega),show n-(k-1) = n-k+1 by omega]
      exact ⟨by omega,by omega,by omega⟩
    have h1 : 0 < interiorAt P k := by unfold interiorAt; omega
    have h2 : 0 < rightAt S (n-k) := by unfold rightAt; omega
    have := conv_pos_of hk h1 h2
    omega


theorem failure_at_end {n : ℕ} (h : 2 ≤ a n) (hf : a (n+1) < 2) :
    0 < together n ∨ 0 < together (n+1) := by
  have hc := curvature n
  have hr := runs_step n
  change runs (n+1) + together (n+1) = runs n + starts n at hr
  have ha := runs_count (n+1)
  change a (n+2) = runs (n+1) + joins (n+1) at ha
  by_contra! hneg
  have hpos : 0 < a (n+1) := by omega
  have := runs_pos hpos
  omega

theorem propagate_end {b : ℕ} (base : 2 ≤ a b)
    (h : ∀ n ≥ b, 0 < together n ∨ 0 < together (n+1) → 2 ≤ a (n+1)) :
    ∀ n ≥ b, 2 ≤ a n := by
  intro n hn
  induction n, hn using Nat.le_induction with
  | base => exact base
  | succ n hn ih =>
    by_contra! hf
    exact hf.not_ge (h n hn (failure_at_end ih hf))


lemma right_pair {n : ℕ} (h : 0 < together n) :
    ∃ k m : ℕ, k+m=n ∧ 0 < k ∧ 0 < m ∧
      (intervalCount k).Prime ∧ ¬ (intervalCount (k+1)).Prime ∧
      IsSquare (intervalCount m) ∧ ¬ IsSquare (intervalCount (m+1)) := by
  have he : ∃ k ∈ range (n+1), 0 < rightAt P k ∧ 0 < rightAt S (n-k) := by
    by_contra! hf
    have hz : together n = 0 := by
      unfold together conv
      apply sum_eq_zero
      intro k hk
      rcases Nat.eq_zero_or_pos (rightAt P k) with h0|h0
      · exact mul_eq_zero_of_left h0 _
      · exact mul_eq_zero_of_right _ (Nat.eq_zero_of_le_zero (hf k hk h0))
    omega
  obtain ⟨k,hk,hp,hs⟩ := he
  rw [mem_range] at hk
  have hk' : 0 < k := by
    by_contra! hc
    rw [show k=0 by omega] at hp
    exact (by decide : ¬ 0 < rightAt P 0) hp
  refine ⟨k,n-k,by omega,hk',?_⟩
  unfold rightAt P at hp
  unfold rightAt S at hs
  split_ifs at hp hs <;> simp_all

