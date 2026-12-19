import MinPlus
import Large2
import Large3
import Short22
import Short23
import Short32
import Short33
import Upper

namespace Rainbow
theorem lower2 {t w : ℕ} [NeZero t] (ht : 2 ≤ t)
    (q : Achieves 2 (P (6*t) t) w) : f2 t ≤ w := by
  by_cases a : t = 2
  · subst t; exact short22 ((model (.inl rfl) w).mp q)
  by_cases b : t = 3
  · subst t; exact short23 ((model (.inl rfl) w).mp q)
  exact large2 (by omega : 4 ≤ t) ((lemma1 (.inl rfl)).mp q)

theorem lower3 {t w : ℕ} [NeZero t] (ht : 2 ≤ t)
    (q : Achieves 3 (P (6*t) t) w) : f3 t ≤ w := by
  by_cases a : t = 2
  · subst t; exact short32 ((model (.inr rfl) w).mp q)
  by_cases b : t = 3
  · subst t; exact short33 ((model (.inr rfl) w).mp q)
  exact large3 (by omega : 4 ≤ t) ((lemma1 (.inr rfl)).mp q)

/-- Lange, Conjecture 25. -/
theorem conjecture25 (t : ℕ) (ht : 2 ≤ t) :
    letI : NeZero t := ⟨by omega⟩
    gamma 2 (P (6*t) t) = if t = 3 then 18 else 5*t + 1 + t/8 + (t+5)/8 := by
  let _ : NeZero t := ⟨by omega⟩
  exact gamma_eq ((lemma1 (.inl rfl)).mpr (upper2 ht)) (fun _ => lower2 ht)

/-- Lange, Conjecture 26. -/
theorem conjecture26 (t : ℕ) (ht : 2 ≤ t) :
    letI : NeZero t := ⟨by omega⟩
    gamma 3 (P (6*t) t) = if t = 3 then 22 else
      if t%6 = 1 ∨ t%6 = 5 then 6*t else
      if t%6 = 3 then 6*t+6 else 6*t+3 := by
  let _ : NeZero t := ⟨by omega⟩
  exact gamma_eq ((lemma1 (.inr rfl)).mpr (upper3 ht)) (fun _ => lower3 ht)

/-- The trace period already holds from t = 4. -/
theorem period25 (t : ℕ) (ht : 4 ≤ t) :
    letI : NeZero t := ⟨by omega⟩
    gamma 2 (P (6*(t+8)) (t+8)) = gamma 2 (P (6*t) t) + 42 := by
  let _ : NeZero t := ⟨by omega⟩
  have h₀ := conjecture25 t (by omega)
  have h₁ := conjecture25 (t+8) (by omega)
  rw [h₀,h₁]; split_ifs <;> omega

theorem period26 (t : ℕ) (ht : 4 ≤ t) :
    letI : NeZero t := ⟨by omega⟩
    gamma 3 (P (6*(t+6)) (t+6)) = gamma 3 (P (6*t) t) + 36 := by
  let _ : NeZero t := ⟨by omega⟩
  have h₀ := conjecture26 t (by omega)
  have h₁ := conjecture26 (t+6) (by omega)
  rw [h₀,h₁]; split_ifs <;> omega

#print axioms MinPlus.gamma_trace
#print axioms MinPlus.periodic_gamma
#print axioms conjecture25
#print axioms conjecture26
end Rainbow
