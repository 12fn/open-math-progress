
namespace FourSquares13

def rowOK (n a : ℕ) : Bool :=
  let x := a % 256
  let y := a / 256 % 256
  let z := a / 65536 % 256
  let w := a / 16777216 % 256
  let r := a / 4294967296 % 1048576
  decide (0 < x ∧ z ≤ y ∧ n = x^2 + y^2 + z^2 + w^2 ∧
    (x + 3*y + 13*z)*x*y*z = r*r)

def rowsOK (a i : ℕ) : ℕ → Bool
  | 0 => true
  | k+1 => rowOK (8*(i+k)+7) (a / (4503599627370496^k)) && rowsOK a i k

lemma row_sound {n a : ℕ} (h : rowOK n a) : Good n := by
  unfold rowOK at h
  dsimp only at h
  obtain ⟨hx,hzy,he,hr⟩ := of_decide_eq_true h
  exact ⟨_,_,_,_,hx,hzy,he,_,hr⟩

lemma rows_sound {i k a : ℕ} (h : rowsOK a i k) :
    ∀ j : ℕ, i ≤ j → j < i+k → Good (8*j+7) := by
  induction k with
  | zero => intro j hj hj'; omega
  | succ k ih =>
    rw [rowsOK, Bool.and_eq_true] at h
    intro j hj hj'
    by_cases he : j=i+k
    · rw [he]
      exact row_sound h.1
    exact ih h.2 j hj (by omega)

lemma append_blocks {i k l : ℕ}
    (hl : ∀ j : ℕ, i ≤ j → j < k → Good (8*j+7))
    (hr : ∀ j : ℕ, k ≤ j → j < l → Good (8*j+7)) :
    ∀ j : ℕ, i ≤ j → j < l → Good (8*j+7) := by
  intro j h1 h2
  exact (lt_or_ge j k).elim (fun h => hl j h1 h) (fun h => hr j h h2)
