import Poly
import Reduce
namespace A270706
open OMA.S_oeis_a270706

set_option maxHeartbeats 5000000 in
lemma packed_verify : Pack.checkBits 8388608 = true := by decide +kernel

theorem finite_eight {n : ℕ} (hn : 0 < n) (hl : n < 8388608) : Good n := by
  rcases lt_or_ge n 2097152 with h|h
  · exact finite_result hn h
  · exact double_good (Pack.extend packed_verify h hl)

theorem exact_tail :
    ((∀ n : ℕ, 0 < n → ∃ t : ℤ × ℤ × ℤ, Represents n t) ∧
     (∀ n : ℕ, (∃! t : ℤ × ℤ × ℤ, Represents n t) →
       n = 1 ∨ n = 3 ∨ n = 90 ∨ n = 438 ∨ n = 480 ∨ n = 7108)) ↔
    ∀ n : ℕ, 8388608 ≤ n → 4 ≤ score n := by
  rw [target_iff]
  constructor
  · exact fun h n hn => h n (by omega)
  intro h n hn
  rcases lt_or_ge n 8388608 with hlt|hlt
  · exact (score_four n).mpr (Pack.extend packed_verify hn hlt)
  · exact h n hlt

end A270706
#print axioms A270706.exact_tail
