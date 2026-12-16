import Launch
import Progressions
namespace Shift32

lemma shifted_power : ∃ l : ℕ, ∀ M : ℕ, 2 ≤ M → Odd M →
    ∃ p : ℕ, p.Prime ∧ p ≤ M^l ∧ M ∣ p+32 := by
  obtain ⟨l,hl⟩ := power_progressions
  refine ⟨l,?_⟩
  intro M hM ho
  have hc : IsCoprime (-32 : ℤ) (M : ℤ) := by
    have h2 : IsCoprime (2 : ℤ) (M : ℤ) := by
      obtain ⟨v,rfl⟩ := ho
      exact ⟨-(v : ℤ),1,by push_cast; ring⟩
    have hpow : IsCoprime ((2 : ℤ)^5) (M : ℤ) := h2.pow_left
    simpa using hpow.neg_left
  obtain ⟨p,hp,hb,hm⟩ := hl M hM (-32) hc
  refine ⟨p,hp,hb,Int.ofNat_dvd.mp ?_⟩
  have hd := Int.modEq_iff_dvd.mp hm
  rw [show (-32 : ℤ) - p = -((p+32 : ℕ) : ℤ) by push_cast; ring, dvd_neg] at hd
  exact hd

theorem polynomial_majorant :
    ∃ L : ℕ, 1 ≤ L ∧ ∀ N ≥ 35, Majorizes 3 N (N^L) := by
  obtain ⟨l,hl⟩ := shifted_power
  refine ⟨2*l+2,by omega,?_⟩
  intro N hN
  refine ⟨Nat.le_self_pow (by omega) N,?_⟩
  intro d hd hp ho hclear
  have hd2 := hp.two_le
  obtain ⟨p,hpp,hb,hdiv⟩ := hl (3*d) (by omega) ((by decide : Odd (3 : ℕ)).mul ho)
  apply hclear p hpp (dvd_of_mul_left_dvd hdiv) _ ⟨3,Nat.prime_three,le_rfl,dvd_of_mul_right_dvd hdiv⟩
  have hl' : 3*d ≤ N^2 := by rw [pow_two]; exact Nat.mul_le_mul (by omega) hd
  have hble := hb.trans (Nat.pow_le_pow_left hl' l)
  rw [← pow_mul] at hble
  have hh : 1 ≤ N^(2*l) := Nat.one_le_pow _ _ (by omega)
  have h35 : 33 ≤ N^2 := by nlinarith
  rw [pow_add]
  exact le_trans (by omega : p+32 ≤ N^(2*l)*33) (Nat.mul_le_mul_left _ h35)

theorem polynomial_escape :
    ∃ L : ℕ, 1 ≤ L ∧ (¬Perm → ∃ D, ∀ N ≥ D, N ≤ N^L ∧ Control N (N^L)) := by
  obtain ⟨L,hL,hm⟩ := polynomial_majorant
  refine ⟨L,hL,?_⟩
  intro h
  obtain ⟨D,hD⟩ := control_of_majorant h 3
  refine ⟨max D 35,?_⟩
  intro N hn
  have ht := hm N (by omega)
  exact ⟨ht.1,hD N (by omega) _ ht⟩

theorem empty_power_interval :
    ∃ e : ℕ, 0 < e ∧ (¬Perm → ∀ D : ℕ, ∃ q > D, q.Prime ∧ Odd q ∧
      ∀ c ≥ 2, c^e ≤ q → ¬(q*c-32).Prime) := by
  obtain ⟨l,hl,hex⟩ := polynomial_escape
  refine ⟨l*l,Nat.mul_pos hl hl,?_⟩
  intro h D
  obtain ⟨K,hK⟩ := hex h
  obtain ⟨N,hN,q,hq,hqu,hp,ho,hem⟩ := empty_scale (H := fun t => t^l) hK (max K D)
  have hn := (hK N (by omega)).1
  refine ⟨q,lt_of_le_of_lt (le_trans (by omega : D ≤ N) hn) hq,hp,ho,?_⟩
  intro c hc hle hprime
  have hcn : c ≤ N := by
    by_contra! hg
    rw [← pow_mul] at hqu
    exact (Nat.pow_lt_pow_left hg (Nat.mul_pos hl hl).ne').not_ge (hle.trans hqu)
  have hge := hprime.two_le
  exact hem c hcn ⟨hc,q*c-32,hprime,by omega⟩

theorem perm_of_short_multiplier
    (h : ∀ e : ℕ, 0 < e → ∃ D, ∀ q > D, q.Prime → Odd q →
      ∃ c ≥ 2, c^e ≤ q ∧ (q*c-32).Prime) : Perm := by
  obtain ⟨e,he,hem⟩ := empty_power_interval
  by_contra hn
  obtain ⟨D,hD⟩ := h e he
  obtain ⟨q,hq,hp,ho,hq'⟩ := hem hn D
  obtain ⟨c,hc,hce,hp'⟩ := hD q hq hp ho
  exact hq' c hc hce hp'

#print axioms empty_power_interval
#print axioms perm_of_short_multiplier
