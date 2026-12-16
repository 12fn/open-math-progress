import Special
namespace A282161
open OMA.S_oeis_a282161

def Critical (n : ℕ) := 8388608 ≤ n ∧ Hard n ∧
    (FourthFree n ∨ ∃ p m : ℕ, Inert p ∧ m ∈ seeds ∧ Hard m ∧ n=p^4*m)

theorem critical_iff :
    (∀ n : ℕ, 0 < n → GoalAt n) ↔ (∀ n : ℕ, Critical n → 1 < a n) := by
  constructor
  · exact fun h n hc => tail_iff.mp h n hc.1 hc.2.1
  intro h
  apply reduce_fourth
  · exact fun n hn hh hf => h n ⟨hn,hh,.inl hf⟩
  intro m hm hh p hp ho hn hh'
  by_cases hi : Inert p
  · exact h _ ⟨hn,hh',.inr ⟨p,m,hi,hm,hh,rfl⟩⟩
  exact Rotate.split_seed hm hh hp ho hi hn hh'

theorem positive_iff :
    (∀ n : ℕ, 0 < n → 0 < a n) ↔
    (∀ n ≥ 8388608, Hard n → FourthFree n → 0 < a n) := by
  constructor
  · exact fun h n hn _ _ => h n (by omega)
  intro h n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro hn
    by_cases hu : n<8388608
    · exact (below n hn hu).1
    by_cases hd : 16 ∣ n
    · obtain ⟨m,rfl⟩ := hd
      rw [count_scale]
      exact ih m (by omega) (by omega)
    by_cases hh : Hard n
    · by_cases hf : FourthFree n
      · exact h n (by omega) hh hf
      unfold FourthFree at hf
      push Not at hf
      obtain ⟨p,hp,m,rfl⟩ := hf
      have hm : 0 < m := by by_contra! hm;simp [show m=0 by omega] at hn
      have hl : m < p^4*m := by
        have := Nat.pow_le_pow_left hp.two_le 4
        nlinarith
      exact (ih m hl hm).trans_le (fourth_mono m hp.pos)
    exact (easy hn hd hh).1
end A282161
