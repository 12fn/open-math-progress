import Table
namespace PiPrefix.Window
def Covers (i l : ℕ) := ∀ j, i ≤ j → j < i+l → ok j
theorem covers_one {i : ℕ} (h : ok i) : Covers i 1 := by
  intro j hj hj'
  simpa [show j=i by omega] using h
theorem covers_join {i l k : ℕ} (h : Covers i l) (h' : Covers (i+l) k) : Covers i (l+k) := by
  intro j hj hj'
  by_cases hx : j < i+l
  · exact h j hj hx
  · exact h' j (by omega) (by omega)
end PiPrefix.Window
