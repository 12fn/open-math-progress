import Mathlib
namespace FourSquareRefinement
def Good (n : ℕ) : Prop :=
  ∃ x y z : ℕ, ∃ w : ℤ, x ≤ y ∧ |w| ≤ z ∧ (n : ℤ) = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧
    IsSquare ((x * y : ℤ) + 2 * z * w)

lemma orderPair (z w : ℤ) :
    ∃ c : ℕ, ∃ d : ℤ, |d| ≤ c ∧ (c : ℤ)^2 + d^2 = z^2 + w^2 ∧ (c : ℤ)*d = z*w := by
  suffices h : ∀ a b : ℤ, |b| ≤ |a| →
      ∃ c : ℕ, ∃ d : ℤ, |d| ≤ c ∧ (c : ℤ)^2 + d^2 = a^2 + b^2 ∧ (c : ℤ)*d = a*b by
    rcases le_total |w| |z| with h'|h'
    · exact h z w h'
    · rw [add_comm (z^2), mul_comm z]
      exact h w z h'
  intro a b hab
  by_cases ha : 0 ≤ a
  · exact ⟨a.natAbs, b, by simpa, by simp, by rw [Int.natAbs_of_nonneg ha]⟩
  · refine ⟨a.natAbs, -b, by simpa, by simp, ?_⟩
    rw [Int.natCast_natAbs, abs_of_neg (lt_of_not_ge ha), neg_mul_neg]


lemma ofInt {n : ℕ} (x y z w t : ℤ) (hxy : 0 ≤ x*y)
    (hn : (n : ℤ) = x^2+y^2+z^2+w^2) (hs : x*y+2*z*w = t^2) : Good n := by
  obtain ⟨c,d,hd,hcd,hprod⟩ := orderPair z w
  refine ⟨min x.natAbs y.natAbs, max x.natAbs y.natAbs, c, d,
    min_le_max, hd, ?_, t, ?_⟩
  · rw [add_assoc (_ + _), hcd, hn, add_assoc (x^2 + y^2)]
    rcases le_total x.natAbs y.natAbs with h|h
    · simp [min_eq_left h, max_eq_right h]
    · simp [min_eq_right h, max_eq_left h, add_comm (y^2) (x^2)]
  · rw [← Int.natCast_mul, min_mul_max, ← Int.natAbs_mul, Int.natAbs_of_nonneg hxy,
        mul_assoc (2 : ℤ), hprod, ← mul_assoc, hs, sq]


def record (n x y z w t : ℕ) : Bool :=
  (n == x*x+y*y+z*z+w*w) &&
    ((x*y+2*z*w == t*t) || (x*y == t*t+2*z*w))

lemma ofRecord {n x y z w t : ℕ} (h : record n x y z w t = true) : Good n := by
  simp only [record, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at h
  obtain ⟨hn,hp⟩ := h
  rcases hp with hp|hp
  · exact ofInt x y z w t (by positivity)
      (by exact_mod_cast (by simpa only [sq] using hn : n=x^2+y^2+z^2+w^2))
      (by rw [sq]; exact_mod_cast hp)
  · refine ofInt x y z (-w) t (by positivity) ?_ ?_
    · rw [neg_sq]
      exact_mod_cast (by simpa only [sq] using hn : n=x^2+y^2+z^2+w^2)
    · zify at hp
      linear_combination hp

def readRecord (n r : ℕ) : Bool :=
  record n (r%512) (r/512%512) (r/262144%512) (r/134217728%512) (r/68719476736%512)

def block (s : ℕ) : ℕ → ℕ → Bool
  | 0, _ => true
  | k+1, r => readRecord (s+k) r && block s k (r/35184372088832)

def Covered (s k : ℕ) : Prop := ∀ n, s ≤ n → n < s+k → Good n

lemma ofBlock (s k r : ℕ) (h : block s k r = true) : Covered s k := by
  induction k generalizing r with
  | zero => intro n hn hl; omega
  | succ k ih =>
    simp only [block, Bool.and_eq_true] at h
    intro n hn hl
    rcases (show n < s+k ∨ n = s+k by omega) with h'|rfl
    · exact ih _ h.2 n hn h'
    · unfold readRecord at h
      exact ofRecord h.1

lemma appendCovered {s a b : ℕ} (h : Covered s a) (h' : Covered (s+a) b) :
    Covered s (a+b) := by
  intro n hn hm
  rcases lt_or_ge n (s+a) with h''|h''
  · exact h n hn h''
  · exact h' n h'' (by omega)

