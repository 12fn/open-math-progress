import Mathlib
namespace ReverseAddEleven

def mirrorValue (L : List ℕ) : ℕ := Nat.ofDigits 10 L + Nat.ofDigits 10 L.reverse
lemma mirrorValue_outer (a b : ℕ) (L : List ℕ) :
    mirrorValue (a :: (L ++ [b])) = (a+b)*(1+10^(L.length+1)) + 10*mirrorValue L := by
  simp [mirrorValue, Nat.ofDigits_append, Nat.ofDigits_cons, pow_succ]
  ring

lemma mirror_even (L : List ℕ) (h : Even L.length) : 11 ∣ mirrorValue L := by
  induction L using List.bidirectionalRecOn with
  | H0 => simp [mirrorValue]
  | H1 a => simp at h
  | Hn a L b ih =>
    have he : Even L.length := by
      simp only [Nat.even_iff, List.length_cons, List.length_append,
        List.length_nil] at h ⊢
      omega
    obtain ⟨j,hj⟩ := he
    have hp : 10^(L.length+1)%11=10 := by
      rw [hj,← two_mul, pow_succ, pow_mul]
      simp [Nat.mul_mod, Nat.pow_mod]
    have hpdiv : 11 ∣ 1+10^(L.length+1) := by
      apply Nat.dvd_of_mod_eq_zero
      simp [Nat.add_mod,hp]
    rw [mirrorValue_outer]
    exact dvd_add (dvd_mul_of_dvd_right hpdiv _) (dvd_mul_of_dvd_right (ih ⟨j,hj⟩) _)

end ReverseAddEleven
