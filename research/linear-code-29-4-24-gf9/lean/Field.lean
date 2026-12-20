import Mathlib
namespace Witness
variable {K : Type} [Field K] [CharP K 3] {i : K} (hi : i^2 = -1)
def num (i : K) (x : ℕ) : K := ↑(x%3) + ↑(x/3)*i

include hi
lemma parts (a b : ℕ) (h : (a : K) + b*i = 0) : a%3 = 0 ∧ b%3 = 0 := by
  have eq : ((a^2 + b^2 : ℕ) : K) = 0 := by
    push_cast
    linear_combination (↑a - ↑b*i)*h + (↑b)^2*hi
  rw [CharP.cast_eq_zero_iff K 3, Nat.dvd_iff_mod_eq_zero, Nat.add_mod, Nat.pow_mod, Nat.pow_mod b] at eq
  have ha := Nat.mod_lt a (by decide : 0 < 3)
  have hb := Nat.mod_lt b (by decide : 0 < 3)
  interval_cases a%3 <;> interval_cases b%3 <;> first | decide | contradiction

lemma represent [Fintype K] (size : Fintype.card K = 9) (x : K) :
    ∃ a : Fin 9, num i a = x := by
  have h : Function.Bijective (fun a : Fin 9 => num i a) := by
    apply (Fintype.bijective_iff_injective_and_card _).mpr
    refine ⟨?_,by simp [size]⟩
    intro a b e
    have f : (3 : K) = 0 := by simpa using CharP.cast_eq_zero K 3
    change num i a = num i b at e
    have z : ((↑(a.val%3 + 2*(b.val%3)) : K) + ↑(a.val/3 + 2*(b.val/3))*i) = 0 := by
      push_cast
      unfold num at e
      linear_combination e + (↑(b.val%3) + ↑(b.val/3)*i)*f
    have := parts hi _ _ z
    have inject : ∀ u v : Fin 9, ((u.val%3 + 2*(v.val%3))%3 = 0 ∧
        (u.val/3 + 2*(v.val/3))%3 = 0) → u = v := by decide +kernel
    exact inject a b this
  exact h.surjective x
end Witness
