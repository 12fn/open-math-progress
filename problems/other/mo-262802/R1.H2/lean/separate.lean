import Mathlib
namespace Nonprimitive262802

theorem three_growth (c : ℕ) : (c+2)*2^c ≤ 3^(c+1) := by
  induction c with
  | zero => decide
  | succ c ih =>
    rw [pow_succ 2, pow_succ 3 (c+1)]
    linarith only [Nat.mul_le_mul_right 3 ih, Nat.zero_le (c * 2^c)]

theorem odd_factor {m : ℕ} (hm : 2 < m) (h4 : ¬4 ∣ m) :
    ∃ p : ℕ, p.Prime ∧ p ≠ 2 ∧ p ∣ m := by
  obtain ⟨p,hp,hpm⟩ := Nat.exists_prime_and_dvd (show m ≠ 1 by omega)
  by_cases h : p = 2
  · subst p
    obtain ⟨k,rfl⟩ := hpm
    obtain ⟨q,hq,hqk⟩ := Nat.exists_prime_and_dvd (show k ≠ 1 by omega)
    exact ⟨q,hq,by intro e; subst q; omega,dvd_mul_of_dvd_right hqk _⟩
  exact ⟨p,hp,h,hpm⟩

theorem two_unit_exclusion {X Z c : ℕ} (hx : 1 < X) (hxz : X < Z)
    (hodd : Nat.Coprime 2 X) (hc : 0 < c) (hz : Z ≤ 2^c)
    (eqn : 2 * X^(c+1) + 1 = Z^c) : False := by
  have hx3 : 3 ≤ X := by
    by_contra! h
    rw [show X = 2 by omega] at hodd
    exact (by decide : ¬ Nat.Coprime 2 2) hodd
  have hz1 : 1 < Z := by omega
  have dvd : Z-1 ∣ 2*X^(c+1) := by
    have hm := ((Nat.modEq_iff_dvd' hz1.le).mpr (dvd_refl (Z-1))).pow c
    rw [one_pow, ← eqn] at hm
    simpa using (Nat.modEq_iff_dvd' (by omega : 1 ≤ 2*X^(c+1)+1)).mp hm
  have not4 : ¬4 ∣ Z-1 := by
    intro h
    have he : 2 ∣ X^(c+1) := Nat.dvd_of_mul_dvd_mul_left (by decide : 0 < 2) (h.trans dvd)
    exact Nat.prime_two.ne_one (Nat.eq_one_of_dvd_coprimes hodd (dvd_refl _) (Nat.prime_two.dvd_of_dvd_pow he))
  obtain ⟨p,hp,hne,hpz⟩ := odd_factor (by omega : 2 < Z-1) not4
  have h3 : 3 ≤ p := by have := hp.two_le; omega
  have hpx : p ∣ X := by
    have h := hp.dvd_mul.mp (hpz.trans dvd)
    exact hp.dvd_of_dvd_pow (h.resolve_left (by
      intro hd
      have := Nat.le_of_dvd (by decide : 0 < 2) hd
      omega))
  have hn : ¬p ∣ Z := by
    intro h
    have h1 := Nat.dvd_sub h hpz
    rw [show Z-(Z-1) = 1 by omega] at h1
    exact hp.not_dvd_one h1
  let : Fact p.Prime := ⟨hp⟩
  have lte := padicValNat.pow_sub_pow (hp.odd_of_ne_two hne) hz1 hpz hn hc.ne'
  rw [one_pow, ← eqn, Nat.add_sub_cancel] at lte
  have hx0 : 0 < X := by omega
  have pp : p^(c+1) ∣ 2*X^(c+1) := dvd_mul_of_dvd_right (pow_dvd_pow_of_dvd hpx _) _
  have bound := (padicValNat_dvd_iff_le (by positivity : 2*X^(c+1) ≠ 0)).mp pp
  rw [lte, ← padicValNat.mul (by omega : Z-1 ≠ 0) hc.ne'] at bound
  have low := Nat.le_of_dvd (Nat.mul_pos (by omega : 0 < Z-1) hc)
    ((padicValNat_dvd_iff_le (by have : 0 < Z-1 := by omega
                                 positivity : (Z-1)*c ≠ 0)).mpr bound)
  have upper := (three_growth c).trans ((Nat.pow_le_pow_left h3 _).trans low)
  nlinarith only [upper, Nat.mul_le_mul_right c (show Z-1 ≤ 2^c by omega),
    show 0 < 2^c by positivity]

