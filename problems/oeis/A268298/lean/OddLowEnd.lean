import OddFew
open Finset OMA.S_oeis_a268298
namespace A268298

lemma dy_odd_low_options {p D : ℕ} (hd : 8 ≤ D) (hm : D%3=2)
    (hl : 3*p ≤ 16*D+1) (hp : ¬3 ∣ p) (hw : D ∣ p+1) :
    p+1=D ∨ p+1=3*D ∨ p+1=4*D := by
  obtain ⟨d,he⟩ := hw
  have hu : d ≤ 5 := by
    by_contra! h
    have := Nat.mul_le_mul_left D (show 6 ≤ d by omega)
    omega
  interval_cases d <;> omega

lemma dy_odd_low {p s : ℕ} (hp : p.Prime) (hp8 : p%8=7) (hs : 3 ≤ s)
    (hl : 2^(2*s+1)<24*p) (hu : 3*p ≤ 2^(2*s+1)+1)
    (h3 : ¬3 ∣ p*2^(2*s+1)) : a (p*2^(2*s+1))≠1 := by
  have h3p : ¬3 ∣ p := fun h => h3 (dvd_mul_of_dvd_left h _)
  by_cases hs3 : s=3
  · subst s
    exact odd_few_7_7 hp (by norm_num at hu;omega)
  intro he
  have hk : 32 ≤ 2^(2*(s-2)+1) := Nat.pow_le_pow_right (by decide : 0<2) (by omega : 5 ≤ 2*(s-2)+1)
  have hr : 2*s+1=2*(s-2)+1+4 := by omega
  have hz : 2^(2*s+1)=16*2^(2*(s-2)+1) := by rw [hr,pow_add,mul_comm];rfl
  have hb : p+1 ∣ 3*2^(2*s+1) → p ≤ 144 := by
    intro hd
    have hh := dy_low_next hp hp8 h3 he hd
    by_contra! h
    have := Nat.mul_le_mul_left p (show 144 ≤ p-1 by omega)
    nlinarith
  rcases dy_odd_low_digit hp hp8 (by omega) hl hu h3 he with hw|hw
  · have hp' := hb ⟨64,hw.symm⟩
    have hs' : s ≤ 5 := by
      by_contra! h
      have := Nat.pow_le_pow_right (by decide : 0<2) (by omega : 13 ≤ 2*s+1)
      omega
    interval_cases s <;> norm_num at hw
    · omega
    · exact odd_few_9_23 hp (by omega) he
    rw [show p=95 by omega] at hp
    exact (by decide : ¬Nat.Prime 95) hp
  have ho := dy_odd_low_options (by omega : 8 ≤ 2^(2*(s-2)+1)) (dy_mod_odd _) (by omega) h3p hw
  have hd : p+1 ∣ 3*2^(2*s+1) := by
    rcases ho with h|h|h
    · exact ⟨48,by omega⟩
    · exact ⟨16,by omega⟩
    exact ⟨12,by omega⟩
  have hh := dy_low_next hp hp8 h3 he hd
  have hp' : p < 127 := by
    by_contra! h
    have := Nat.mul_le_mul_left p (show 126 ≤ p-1 by omega)
    nlinarith [show 2^(2*s+1) ≤ 16*(p+1) by omega]
  have hs' : s=4 := by
    by_contra! h
    have := Nat.pow_le_pow_right (by decide : 0<2) (by omega : 7 ≤ 2*(s-2)+1)
    omega
  subst s
  norm_num at ho
  have hn : p≠95 := fun h => (by decide : ¬Nat.Prime 95) (h ▸ hp)
  exact odd_few_9_23 hp (by omega) he
