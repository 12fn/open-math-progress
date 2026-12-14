import DyLowNext
open Finset OMA.S_oeis_a268298
namespace A268298


lemma dy_low_exclusion {p s : ℕ} (hp : p.Prime) (hp8 : p%8=7) (hs : 4 ≤ s)
    (hl : 2^(2*s)<24*p) (hu : 3*p ≤ 2^(2*s)+1)
    (h3 : ¬3 ∣ p*2^(2*s)) : a (p*2^(2*s))≠1 := by
  intro he
  have h3p : ¬3 ∣ p := fun h => h3 (dvd_mul_of_dvd_left h _)
  have hk : 256 ≤ 2^(2*s) := Nat.pow_le_pow_right (by decide : 0<2) (by omega : 8 ≤ 2*s)
  have hk' : 16 ≤ 2^(2*(s-2)) := Nat.pow_le_pow_right (by decide : 0<2) (by omega : 4 ≤ 2*(s-2))
  have hr : 2*s=2*(s-2)+4 := by omega
  have hz : 2^(2*s)=16*2^(2*(s-2)) := by rw [hr,pow_add,mul_comm];rfl
  have hb : p+1 ∣ 3*2^(2*s) → p ≤ 144 := by
    intro hd
    have hh := dy_low_next hp hp8 h3 he hd
    by_contra! h
    have := Nat.mul_le_mul_left p (show 144 ≤ p-1 by omega)
    nlinarith
  rcases dy_low_digit hp hp8 hs hl hu h3 he with hw|hw
  · have hp' := hb ⟨64,hw.symm⟩
    have hs' : s ≤ 5 := by
      by_contra! h
      have := Nat.pow_le_pow_right (by decide : 0<2) (by omega : 12 ≤ 2*s)
      omega
    interval_cases s <;> norm_num at hw
    · omega
    rw [show p=47 by omega] at he
    exact dy_few (by decide) (by decide) (by decide) dy_few_calc.1 he
  have ho := dy_low_options hk' (dy_mod_three _) (by omega) h3p hw
  by_cases hs4 : s=4
  · subst s
    norm_num at ho
    rcases ho with h|h|h
    · rw [show p=31 by omega] at he
      exact dy_few (by decide) (by decide) (by decide) dy_low_few.1 he
    · rw [show p=47 by omega] at he
      exact dy_few (by decide) (by decide) (by decide) dy_low_few.2 he
    rw [show p=79 by omega] at he
    exact dy_few (by decide) (by decide) (by decide) dy_few_calc.2.1 he
  have hD : 64 ≤ 2^(2*(s-2)) := Nat.pow_le_pow_right (by decide : 0<2) (by omega : 6 ≤ 2*(s-2))
  rcases (show (p+1=2*2^(2*(s-2)) ∨ p+1=3*2^(2*(s-2))) ∨ p+1=5*2^(2*(s-2)) by tauto) with h|h
  · have hd : p+1 ∣ 3*2^(2*s) := by
      rcases h with h|h
      · exact ⟨24,by omega⟩
      · exact ⟨16,by omega⟩
    have hh := dy_low_next hp hp8 h3 he hd
    have := Nat.mul_le_mul_left p (show 126 ≤ p-1 by omega)
    nlinarith [show 2^(2*s) ≤ 8*(p+1) by omega,show 127 ≤ p by omega]
  rw [hr] at he
  exact dy_short hp hD rfl h he

