import Diagonal3
namespace FourSquareRefinement.Blade
variable {D : ℕ}

def acceptable (D : ℕ) (a c : ℤ) :=
  a=1 ∨ a=4 ∨ c=4 ∨ (2 ∣ a ∧ 2 ∣ c) ∨ excluded D a.toNat ∨ excluded D c.toNat
instance (D : ℕ) (a c : ℤ) : Decidable (acceptable D a c) := by
  unfold acceptable
  infer_instance

set_option maxHeartbeats 1600000 in
lemma dTable (h : simpleD D) : ∀ i : Fin 25, ∀ j : Fin 13,
    let a : ℤ := i.val
    let b : ℤ := j.val
    let c : ℤ := (D+b^2)/a
    0<a → 2*b ≤ a → a ≤ c → a*c=D+b^2 → acceptable D a c := by
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide +kernel

lemma simpleClass (h : simpleD D) {a b c : ℤ} (ha : 0<a) (hb : 0≤b) (hab : 2*b ≤ a)
    (hac : a ≤ c) (hl : 3*a^2 ≤ 4*D) (he : a*c=D+b^2) :
    acceptable D a c := by
  have hD : D ≤ 427 := by unfold simpleD at h; omega
  have ha' : a ≤ 24 := by nlinarith
  have hh := dTable h ⟨a.toNat,by omega⟩ ⟨b.toNat,by omega⟩
  dsimp only at hh
  rw [Int.toNat_of_nonneg ha.le,Int.toNat_of_nonneg hb,← he,Int.mul_ediv_cancel_left _ ha.ne'] at hh
  exact hh ha hab hac rfl

end FourSquareRefinement.Blade
