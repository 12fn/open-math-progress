import ScoreG
namespace Granvik
open Polynomial OMA.S_oeis_a275345
noncomputable section


def lhsScore (l : List ℕ) (m n : ℕ) := n^2 * evalN n m l
def rhsScore (l : List ℕ) (m n : ℕ) := (m+n)^2 * m^l.length * pickN l 0

def bracket (l : List ℕ) (m n : ℕ) : Bool :=
  let c := codeList l
  decide (lhsScore c m n < rhsScore c m n) &&
  decide (rhsScore c m (n+1) < lhsScore c m (n+1))

lemma lhs_real (l : List ℕ) {m : ℕ} (hm : 0 < m) (n : ℕ) :
    (lhsScore l m n : ℝ) = ((m:ℝ)+n)^2*m^l.length * score l ((n:ℝ)/m) := by
  have hh : (m:ℝ) ≠ 0 := by positivity
  have he : (n:ℝ)/m / (1+(n:ℝ)/m) = n/((m:ℝ)+n) := by
    rw [show 1+(n:ℝ)/m = ((m:ℝ)+n)/m by field_simp]
    field_simp
  rw [score,he,lhsScore,Nat.cast_mul,Nat.cast_pow,realSum_rat hm]
  field_simp

lemma rhs_real (l : List ℕ) (m n : ℕ) :
    (rhsScore l m n : ℝ) = ((m:ℝ)+n)^2*m^l.length * pickN l 0 := by
  simp [rhsScore]

lemma MatchAt.bracket_bound {l : List ℕ} {t : Multiset ℕ} {u : ℝ} {m n : ℕ}
    (h : MatchAt l t u) (hm : 0 < m) (hc : bracket l m n = true) :
    n < u/(1-u)*(m:ℝ) ∧ u/(1-u)*(m:ℝ) < (n:ℝ)+1 := by
  simp only [bracket,Bool.and_eq_true,decide_eq_true_eq] at hc
  have h0 := h.hu
  have h1 := h.hv
  have hz : 0 ≤ u/(1-u) := div_nonneg h0.le (by linarith)
  have hp : 0 < (m:ℝ) := by positivity
  have hlo := Nat.cast_lt (α := ℝ) |>.mpr hc.1
  have hhi := Nat.cast_lt (α := ℝ) |>.mpr hc.2
  rw [lhs_real _ hm,rhs_real] at hlo hhi
  have hle := lt_of_mul_lt_mul_left hlo (by positivity)
  have hge := lt_of_mul_lt_mul_left hhi (by positivity)
  rw [← h.score_eq] at hle hge
  rw [Nat.cast_add_one] at hge
  rw [← div_lt_iff₀ hp,← lt_div_iff₀ hp]
  constructor
  · exact lt_of_not_ge fun hh => hle.not_ge (score_mono _ hz hh)
  · exact lt_of_not_ge fun hh => hge.not_ge (score_mono _ (by positivity) hh)

end
end Granvik
