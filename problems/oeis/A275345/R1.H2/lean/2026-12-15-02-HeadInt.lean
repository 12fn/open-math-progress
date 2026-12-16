import HeadCode
namespace Granvik
open Polynomial OMA.S_oeis_a275345
noncomputable section


def lhsShort (a : ℕ) (l : List ℕ) (m n : ℕ) := (m+n)^a * lhsScore l m n
def rhsShort (a : ℕ) (l : List ℕ) (m n : ℕ) := m^a * rhsScore l m n

def bracketShort (a : ℕ) (l : List ℕ) (m n : ℕ) : Bool :=
  let c := shortCode a l
  decide (lhsShort a c m n < rhsShort a c m n) &&
  decide (rhsShort a c m (n+1) < lhsShort a c m (n+1))

lemma shortScore_mono (a : ℕ) (l : List ℕ) {y z : ℝ} (hy : 0 ≤ y) (h : y ≤ z) :
    shortScore a l y ≤ shortScore a l z := by
  have hz := hy.trans h
  apply mul_le_mul (pow_le_pow_left₀ (by positivity) (add_le_add_right h 1) _)
    (score_mono l hy h) _ (by positivity)
  unfold score realSum; positivity

lemma lhsShort_real (a : ℕ) (l : List ℕ) {m : ℕ} (hm : 0 < m) (n : ℕ) :
    (lhsShort a l m n : ℝ) = m^a * (((m:ℝ)+n)^2*m^l.length) * shortScore a l ((n:ℝ)/m) := by
  rw [lhsShort,Nat.cast_mul,Nat.cast_pow,Nat.cast_add,lhs_real _ hm,shortScore,
    show 1+(n:ℝ)/m = ((m:ℝ)+n)/m by field_simp,div_pow]
  field_simp

lemma rhsShort_real (a : ℕ) (l : List ℕ) (m n : ℕ) :
    (rhsShort a l m n : ℝ) = m^a * (((m:ℝ)+n)^2*m^l.length) * pickN l 0 := by
  rw [rhsShort,Nat.cast_mul,Nat.cast_pow,rhs_real,← mul_assoc]

lemma MatchAt.short_bound {l : List ℕ} {t : Multiset ℕ} {u : ℝ} {a m n : ℕ}
    (h : MatchAt (a ::ₘ l) t u) (hm : 0 < m) (hc : bracketShort a l m n = true) :
    n < u/(1-u)*(m:ℝ) ∧ u/(1-u)*(m:ℝ) < (n:ℝ)+1 := by
  simp only [bracketShort,Bool.and_eq_true,decide_eq_true_eq] at hc
  have hz : 0 ≤ u/(1-u) := div_nonneg h.hu.le (sub_pos.mpr h.hv).le
  have hp : 0 < (m:ℝ) := by positivity
  have hlo := Nat.cast_lt (α := ℝ) |>.mpr hc.1
  have hhi := Nat.cast_lt (α := ℝ) |>.mpr hc.2
  rw [lhsShort_real _ _ hm,rhsShort_real] at hlo hhi
  have hle := lt_of_mul_lt_mul_left hlo (by positivity)
  have hge := lt_of_mul_lt_mul_left hhi (by positivity)
  rw [← h.head_score] at hle hge
  rw [Nat.cast_add_one] at hge
  rw [← div_lt_iff₀ hp,← lt_div_iff₀ hp]
  constructor
  · exact lt_of_not_ge fun hh => hle.not_ge (shortScore_mono _ _ hz hh)
  · exact lt_of_not_ge fun hh => hge.not_ge (shortScore_mono _ _ (by positivity) hh)

end
end Granvik
