import Upper
namespace TernaryBound
open Finset OMA.S_oeis_a240886 OMA.R_oeis_a240886_R1

def covered (d a k : ℕ) : Prop :=
  ∀ i < k, 2^24 ≤ a + i*2^d →
    digitSumPrimesBelow (a + i*2^d + 2^d) < a + i*2^d

def certify (l : List ℕ) (w d stop : ℕ) : ℕ → ℕ → ℕ → Bool
  | 0, _, v => decide (v ≤ stop)
  | k+1, a, v =>
    let u := v + segment l w d a
    decide (2^24 ≤ a → u < a) && certify l w d stop k (a+2^d) u

theorem certify_bound {l : List ℕ} {w d stop k a v : ℕ}
    (hl : ∀ p ∈ l, 2 ≤ p) (ha : ∀ p ∈ l, p < a)
    (hw : a + k*2^d ≤ 3^w)
    (hc : certify l w d stop k a v = true) (hv : digitSumPrimesBelow a ≤ v) :
    covered d a k ∧ digitSumPrimesBelow (a + k*2^d) ≤ stop := by
  induction k generalizing a v with
  | zero =>
    simp only [certify, decide_eq_true_eq] at hc
    exact ⟨fun i hi => by omega, by simpa using hv.trans hc⟩
  | succ k ih =>
    simp only [certify, Bool.and_eq_true, decide_eq_true_eq] at hc
    rw [Nat.succ_mul] at hw ⊢
    have step := (segment_upper hl (show a + 2^d ≤ 3^w by omega) ha).trans
      (Nat.add_le_add_right hv _)
    have res := ih (fun p hp => (ha p hp).trans_le (Nat.le_add_right _ _))
      (by omega) hc.2 step
    refine ⟨?_, by rw [show a + (k*2^d+2^d) = a+2^d+k*2^d by omega]; exact res.2⟩
    rintro (_|i) hi
    · simp only [zero_mul, add_zero]
      exact fun h => step.trans_lt (hc.1 h)
    · rw [Nat.succ_mul, show a + (i*2^d + 2^d) = a+2^d+i*2^d by omega]
      exact res.1 i (by omega)

def Batch (d a k v z : ℕ) : Prop :=
  digitSumPrimesBelow a ≤ v →
    covered d a k ∧ digitSumPrimesBelow (a+k*2^d) ≤ z

theorem checkBatch {l : List ℕ} {w d a k v z : ℕ}
    (hl : ∀ p ∈ l, 2 ≤ p) (ha : ∀ p ∈ l, p < a)
    (hw : a+k*2^d ≤ 3^w)
    (hc : certify l w d z k a v = true) : Batch d a k v z :=
  certify_bound hl ha hw hc

theorem Batch.join {d a k v y j z : ℕ} (b : Batch d a k v y)
    (c : Batch d (a+k*2^d) j y z) : Batch d a (k+j) v z := by
  intro hv
  obtain ⟨b1,b2⟩ := b hv
  obtain ⟨c1,c2⟩ := c b2
  refine ⟨?_, by rw [add_mul, ← add_assoc]; exact c2⟩
  intro i hi
  by_cases h : i < k
  · exact b1 i h
  · obtain ⟨r,rfl⟩ := Nat.exists_eq_add_of_le (le_of_not_gt h)
    rw [add_mul, ← add_assoc]
    exact c1 r (by omega)

theorem at_octave {d : ℕ} (h : covered d (2^(d+8)) 256) (hd : 16 ≤ d) :
    ∀ part < 256, digitSumPrimesBelow ((257+part)*2^d) < (256+part)*2^d := by
  intro part hp
  have he : (256+part)*2^d = 2^(d+8)+part*2^d := by rw [add_mul,pow_add]; ring
  have he' : (257+part)*2^d = (256+part)*2^d + 2^d := by ring
  rw [he', he]
  apply h part hp
  exact le_trans (Nat.pow_le_pow_right (by decide) (show 24 ≤ d+8 by omega))
    (Nat.le_add_right _ _)

