import Jobs

open Finset
namespace OrdinalSched
variable {m : ℕ}

-- Finite-horizon guarantee, tested at unit capacity.
def horizon (a : ℕ → Fin m) (H : ℕ) (r : ℝ) : Prop :=
  ∀ p : ℕ → ℝ, (∀ j, 0 ≤ p j) → Antitone p →
    ∀ b : ℕ → Fin m, (∀ i, work b H p i ≤ 1) → ∀ i, work a H p i ≤ r

theorem work_succ (a : ℕ → Fin m) (n : ℕ) (p : ℕ → ℝ) (i : Fin m) :
    work a (n+1) p i = work a n p i + if a n = i then p n else 0 := by
  simp [work, sum_range_succ]

theorem work_add (a : ℕ → Fin m) (k n : ℕ) (p : ℕ → ℝ) (i : Fin m) :
    work a (k+n) p i =
    work a k p i + work (fun j => a (k+j)) n (fun j => p (k+j)) i := by
  simp [work, sum_range_add]

theorem work_le {p q : ℕ → ℝ} (a : ℕ → Fin m) (n : ℕ) (i : Fin m)
    (le : ∀ j < n, p j ≤ q j) : work a n p i ≤ work a n q i := by
  apply sum_le_sum
  intro j hj
  split
  · exact le j (mem_range.mp hj)
  · exact le_rfl

theorem work_const (a : ℕ → Fin m) (n : ℕ) (d : ℝ) (i : Fin m) :
    work a n (fun _ => d) i = rc (profile a) i n * d := by
  simp only [work, rc, profile, Nat.cast_sum, sum_mul]
  apply sum_congr rfl
  intro j _
  split <;> simp

theorem work_mono (a : ℕ → Fin m) {p : ℕ → ℝ} (hp : ∀ j, 0 ≤ p j) (i : Fin m) :
    Monotone (fun n => work a n p i) := by
  apply monotone_nat_of_le_succ
  intro n
  simp only [work_succ, le_add_iff_nonneg_right]
  split <;> simp [hp]

theorem work_sum (a : ℕ → Fin m) (n : ℕ) (p : ℕ → ℝ) :
    ∑ i, work a n p i = ∑ j ∈ range n, p j := by
  unfold work
  rw [sum_comm]
  simp

theorem capacity {b : ℕ → Fin m} {n : ℕ} {p : ℕ → ℝ} (fit : ∀ i, work b n p i ≤ 1) :
    ∑ j ∈ range n, p j ≤ m := by
  simpa [work_sum] using sum_le_sum (s := univ) (fun i _ => fit i)

def test (p : ℕ → ℝ) (K : ℕ) (d : ℝ) (j : ℕ) := if j < K then max (p j) d else d

theorem above (p : ℕ → ℝ) (K : ℕ) (d : ℝ) (j : ℕ) : d ≤ test p K d j := by
  unfold test
  split <;> simp

theorem test_dec {p : ℕ → ℝ} (dec : Antitone p) (K : ℕ) (d : ℝ) :
    Antitone (test p K d) := by
  intro j k h
  by_cases hk : k < K
  · simp only [test, if_pos hk, if_pos (h.trans_lt hk)]
    exact max_le_max (dec h) le_rfl
  · simpa only [test, if_neg hk] using above p K d j

theorem test_volume {p : ℕ → ℝ} (hp : ∀ j, 0 ≤ p j) (K n : ℕ)
    {d : ℝ} (hd : 0 ≤ d) :
    ∑ j ∈ range n, test p K d j ≤ (∑ j ∈ range K, p j) + n*d := by
  calc
    _ ≤ ∑ j ∈ range n, ((if j < K then p j else 0) + d) := by
      apply sum_le_sum
      intro j _
      unfold test
      split
      · exact max_le (le_add_of_nonneg_right hd) (le_add_of_nonneg_left (hp j))
      · simp
    _ = (∑ j ∈ (range n).filter (· < K), p j) + n*d := by
      simp [sum_add_distrib, sum_filter]
    _ ≤ _ := by
      apply add_le_add_left
      apply sum_le_sum_of_subset_of_nonneg
      · exact fun j h => mem_range.mpr (mem_filter.mp h).2
      · exact fun j _ _ => hp j

-- Jobs larger than d use their original bins. For the others a bin always has room.
theorem test_pack {p : ℕ → ℝ} (hp : ∀ j, 0 ≤ p j) (dec : Antitone p)
    {K H : ℕ} {b : ℕ → Fin m} (fit : ∀ i, work b K p i ≤ 1)
    {d : ℝ} (hd : 0 ≤ d)
    (space : (∑ j ∈ range K, p j) + ((H:ℝ) + m - 1)*d ≤ m) :
    ∃ c : ℕ → Fin m, ∀ i, work c H (test p K d) i ≤ 1 := by
  induction H with
  | zero => exact ⟨b, by simp [work]⟩
  | succ n ih =>
    push_cast at space
    by_cases big : d < test p K d n
    · have h : n < K ∧ d < p n := by
        unfold test at big
        split at big
        · simp_all only [lt_max_iff, lt_self_iff_false, or_false, and_self]
        · exact False.elim (lt_irrefl _ big)
      refine ⟨b, fun i => ?_⟩
      apply le_trans _ ((work_mono b hp i h.1).trans (fit i))
      apply work_le
      intro j hj
      have le := Nat.le_of_lt_succ hj
      simp [test, le.trans_lt h.1, h.2.le.trans (dec le)]
    have eq := le_antisymm (le_of_not_gt big) (above p K d n)
    obtain ⟨c,hc⟩ := ih (by linarith)
    obtain ⟨i,hi⟩ : ∃ i, work c n (test p K d) i + d ≤ 1 := by
      by_contra! h
      have : Nonempty (Fin m) := ⟨b 0⟩
      have hh := sum_lt_sum_of_nonempty (s := univ) univ_nonempty (fun i _ => h i)
      simp only [sum_add_distrib, work_sum, sum_const, card_univ, Fintype.card_fin,
        nsmul_eq_mul, mul_one] at hh
      linarith [test_volume hp K n hd]
    let u := fun j => if j = n then i else c j
    refine ⟨u, fun l => ?_⟩
    have e : work u n (test p K d) l = work c n (test p K d) l := by
      apply sum_congr rfl
      intro j hj
      simp [u, (mem_range.mp hj).ne]
    rw [work_succ, e, eq, show u n = i by simp [u]]
    split
    · subst l; exact hi
    · simpa using hc l

end OrdinalSched
