import OMAStatements.S_oeis_a245626

namespace OMA.DecimalRace
open Finset S_oeis_a245626

theorem conclusion_iff (n : ℕ) :
    ((a n = 0 ∨ a n = 1) ∧ race 3 1 n ≤ race 1 3 n) ↔ race 3 1 n ≤ race 1 3 n := by
  refine ⟨And.right, fun h => ⟨?_, h⟩⟩
  by_cases he : race 3 1 n = race 1 3 n <;> simp [a, he, not_lt.mpr h]

def score (x : ℕ) : ℤ := ((Nat.digits 10 x).count 1 : ℤ) - (Nat.digits 10 x).count 3

def value (d : ℕ) : ℤ := if d = 1 then 1 else if d = 3 then -1 else 0

theorem score_append (h d : ℕ) (hd : d < 10) : score (h*10+d) = score h + value d := by
  by_cases hz : h*10+d = 0
  · have hh : h=0 := by omega
    have he : d=0 := by omega
    simp [hh, he, score, value]
  unfold score
  rw [Nat.digits_eq_cons_digits_div (by decide) hz]
  have hmod : (h*10+d)%10 = d := by omega
  have hdiv : (h*10+d)/10 = h := by omega
  simp only [hmod, hdiv, List.count_cons]
  by_cases h1 : d=1 <;> by_cases h3 : d=3 <;> simp_all [value] <;> omega

def pos (t : ℤ) : ℤ := if 0 < t then 1 else 0

def critical (t : ℤ) : ℤ := if t = 0 ∨ t = 1 then 1 else 0

theorem flip_one (t : ℤ) : pos (t+1) - pos (t-1) = critical t := by
  unfold pos critical
  split_ifs <;> omega

theorem sum_blocks (f : ℕ → ℤ) (m b : ℕ) :
    ∑ x ∈ range (m*b), f x = ∑ h ∈ range m, ∑ d ∈ range b, f (h*b+d) := by
  induction m with
  | zero => simp
  | succ m ih => rw [Nat.succ_mul, sum_range_add, ih, sum_range_succ]


theorem flip_block (W : ℕ → ℤ) (t : ℤ) (h : ℕ) :
    ∑ d ∈ range 10, W (h*10+d) * (pos (t+value d) - pos (t-value d)) =
      critical t * (W (h*10+1) - W (h*10+3)) := by
  simp [sum_range_succ, value, ← flip_one, sub_eq_add_neg]
  ring

/-- Weighted excess when the oriented digit score is evaluated about threshold -t. -/
def excess (k : ℕ) (W : ℕ → ℤ) (t : ℤ) : ℤ :=
  ∑ x ∈ range (10^k), W x * (pos (t+score x) - pos (t-score x))

theorem excess_succ (k : ℕ) (W : ℕ → ℤ) (t : ℤ) :
    excess (k+1) W t =
      (∑ h ∈ range (10^k), critical (t+score h) * (W (h*10+1) - W (h*10+3))) +
      ∑ d ∈ range 10, excess k (fun h => W (h*10+d)) (t-value d) := by
  unfold excess
  rw [pow_succ, sum_blocks, sum_comm (s := range 10), ← sum_add_distrib]
  refine sum_congr rfl fun h _ => ?_
  rw [← flip_block, ← sum_add_distrib]
  refine sum_congr rfl fun d hd => ?_
  rw [score_append h d (mem_range.mp hd)]
  ring_nf


/-- Contribution of one digit place, with lo lower places and hi higher places. -/
def place (hi lo : ℕ) (W : ℕ → ℤ) (t : ℤ) : ℤ :=
  ∑ l ∈ range (10^lo), ∑ h ∈ range (10^hi), critical (t+score h-score l) *
    (W ((h*10+1)*10^lo+l) - W ((h*10+3)*10^lo+l))

theorem place_units (hi : ℕ) (W : ℕ → ℤ) (t : ℤ) : place hi 0 W t =
    ∑ h ∈ range (10^hi), critical (t+score h) * (W (h*10+1) - W (h*10+3)) := by
  simp [place, score]

theorem place_lift (hi lo : ℕ) (W : ℕ → ℤ) (t : ℤ) : place hi (lo+1) W t =
    ∑ d ∈ range 10, place hi lo (fun x => W (x*10+d)) (t-value d) := by
  unfold place
  rw [pow_succ, sum_blocks, sum_comm (s := range 10)]
  refine sum_congr rfl fun l _ => sum_congr rfl fun d hd => sum_congr rfl fun h _ => ?_
  rw [score_append l d (mem_range.mp hd)]
  ring_nf

theorem excess_eq_sum_places (k : ℕ) (W : ℕ → ℤ) (t : ℤ) :
    excess k W t = ∑ j ∈ range k, place (k-1-j) j W t := by
  induction k generalizing W t with
  | zero => simp [excess, score]
  | succ k ih =>
    rw [excess_succ, sum_range_succ' (f := fun j => place (k+1-1-j) j W t)]
    simp only [Nat.add_sub_cancel, Nat.sub_zero]
    rw [add_comm, place_units]
    congr 1
    simp_rw [ih]
    rw [sum_comm]
    refine sum_congr rfl fun j _ => ?_
    have he : k - (j+1) = k-1-j := by omega
    rw [he, place_lift]

theorem excess_nonneg_of_antitone (k : ℕ) {W : ℕ → ℤ} (hw : Antitone W) (t : ℤ) :
    0 ≤ excess k W t := by
  rw [excess_eq_sum_places]
  apply sum_nonneg
  intro j _
  apply sum_nonneg
  intro l _
  apply sum_nonneg
  intro h _
  apply mul_nonneg
  · unfold critical
    split <;> decide
  · exact sub_nonneg.mpr (hw (Nat.add_le_add_right (Nat.mul_le_mul_right _ (by omega)) _))


def primeWeight (N x : ℕ) : ℤ := if x < N ∧ x.Prime then 1 else 0

theorem race_as_excess (n k : ℕ) (hk : 2^n < 10^k) :
    (race 1 3 n : ℤ) - race 3 1 n = excess k (primeWeight (2^n+1)) 0 := by
  have subrange : range (2^n+1) ⊆ range (10^k) := range_mono hk
  unfold excess
  rw [← sum_subset subrange (by
    intro x _ hx
    simp only [mem_range] at hx
    simp [primeWeight, hx])]
  simp only [race, card_filter, Nat.cast_sum, Nat.cast_ite, Nat.cast_one, Nat.cast_zero,
    ← sum_sub_distrib]
  refine sum_congr rfl fun x hx => ?_
  have hlt := mem_range.mp hx
  by_cases hp : x.Prime
  · simp [primeWeight, hlt, hp, score, pos]
  · simp [primeWeight, hlt, hp]

theorem race_iff_places (n k : ℕ) (hk : 2^n < 10^k) :
    ((a n = 0 ∨ a n = 1) ∧ race 3 1 n ≤ race 1 3 n) ↔
      0 ≤ ∑ j ∈ range k, place (k-1-j) j (primeWeight (2^n+1)) 0 := by
  rw [conclusion_iff, ← excess_eq_sum_places, ← race_as_excess n k hk, sub_nonneg, Nat.cast_le]

end OMA.DecimalRace
