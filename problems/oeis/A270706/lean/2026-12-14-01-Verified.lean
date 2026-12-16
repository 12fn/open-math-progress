import Compact

namespace A270706
open OMA.S_oeis_a270706
namespace Compact

def ys : List ℕ := [12,11,9]
def zs : List ℕ := [13,11,10,9]

set_option maxHeartbeats 20000000

lemma verify : audit (product ys zs) 28600000 = 5016387584 := by decide +kernel
lemma cover : check (product ys zs) 67108864 8388608 = true := by decide +kernel
theorem extended {n : ℕ} (hn : 8388608 ≤ n) (hl : n < 67108864) : DoubleRep n := by
  apply sound (product_eq ys zs) _ cover hn hl (H := 28600000)
  rw [grid_size,verify]
  decide
end Compact

theorem finite26 {n : ℕ} (hn : 0 < n) (hl : n < 67108864) : Good n := by
  rcases lt_or_ge n 8388608 with h|h
  · exact finite_eight hn h
  · exact double_good (Compact.extended h hl)

theorem exact_tail26 :
    ((∀ n : ℕ, 0 < n → ∃ t : ℤ × ℤ × ℤ, Represents n t) ∧
     (∀ n : ℕ, (∃! t : ℤ × ℤ × ℤ, Represents n t) →
       n = 1 ∨ n = 3 ∨ n = 90 ∨ n = 438 ∨ n = 480 ∨ n = 7108)) ↔
    ∀ n : ℕ, 67108864 ≤ n → 4 ≤ score n := by
  rw [exact_tail]
  constructor
  · exact fun h n hn => h n (by omega)
  intro h n hn
  rcases lt_or_ge n 67108864 with hlt|hlt
  · exact (score_four n).mpr (Compact.extended hn hlt)
  · exact h n hlt

end A270706
#print axioms A270706.exact_tail26
