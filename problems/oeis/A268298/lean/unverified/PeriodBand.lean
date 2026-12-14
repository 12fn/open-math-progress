import BandSides
open Finset OMA.S_oeis_a268298
namespace A268298

theorem period_band {p k b m j d w : ℕ} (hp : p.Prime) (hp' : 256 ≤ p) (hb : 3 ≤ b)
    (hl : 2*p^b < 3*3^(k+1)) (hu : 2*3^(k+1) < 3*p^b)
    (hd : 0 < d) (hd1 : 3 ∣ p^d-1) (hd2 : ∀ n : ℕ, 3 ∣ p^n-1 → d ∣ n)
    (hj : j=d*3^w) (hjb : j<b) (hjm : b+m ≤ 2*j)
    (ha : b+m<2*j ∨ 3^(k+1)<p^b ∨ m=1)
    (hb' : d=1 ∨ 2*(b+2*m)<3*j ∨ 3*j<2*(b+m) ∧ 2*(b+2*m)<5*j) :
    a (3^k*p^(b+2*m)) ≠ 1 := by
  intro he
  have ho := hp.odd_of_ne_two (by omega)
  have hto : Odd (3^(k+1)) := (by decide : Odd 3).pow
  have hpt : p^j < 3^(k+1) := by
    have hh := Nat.pow_le_pow_right hp.pos (by omega : j+1 ≤ b)
    rw [pow_succ] at hh
    by_contra! hn
    have hh' := Nat.mul_le_mul_right p hn
    have := Nat.mul_le_mul_left (3^(k+1)) hp'
    omega
  refine period_null hp (by omega) ho hd hd1 hd2 hj (by omega) hpt ?_ ?_ he
  · intro i hi hir
    by_cases hx : b+m < i ∨ 3^(k+1)<p^b
    · exact .inl (band_late (by omega) ho hto hu (by omega) hir hx)
    have hm : m=1 := by omega
    have ht : p^b < 3^(k+1) := by
      have h3 := dvd_pow_self 3 (by omega : k+1 ≠ 0)
      have hn : 3^(k+1) ≠ p^b := by
        intro h
        have := hp.eq_one_or_self_of_dvd 3 (Nat.prime_three.dvd_of_dvd_pow (h ▸ h3 : 3 ∣ p^b))
        omega
      omega
    right
    refine ⟨by omega,?_⟩
    rw [show b+2*m-i=1 by omega,pow_one,show i=b+1 by omega]
    rw [hm] at he
    exact null_at_boundary hp hp' hb ht hu he
  intro i hi hir hji hn
  have hj0 : 0 < j := by rw [hj];positivity
  apply band_early (by omega) ho hto hl
  rcases hb' with h|h
  · exfalso
    rw [hj,h,one_mul] at hn hji
    exact hn ((Nat.Coprime.pow_right _ (show Nat.Coprime 2 3 by decide)).symm.dvd_of_dvd_mul_left hji)
  obtain ⟨z,hz⟩ := hji
  have hz5 : z < 5 := by
    by_contra! hh
    have := Nat.mul_le_mul_left j hh
    omega
  have hne (x : ℕ) (he' : z=2*x) : False := by
    rw [he',mul_left_comm] at hz
    exact hn ⟨x,by omega⟩
  interval_cases z <;> first | omega | exact (hne 1 rfl).elim | exact (hne 2 rfl).elim
