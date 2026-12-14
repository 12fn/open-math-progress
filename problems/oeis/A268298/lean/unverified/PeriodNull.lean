import LastLucas
open Finset OMA.S_oeis_a268298
namespace A268298

lemma period_null {p k r j d w : ℕ} (hp : p.Prime) (hp3 : p ≠ 3) (ho : Odd p)
    (hd : 0 < d) (hd1 : 3 ∣ p^d-1) (hd2 : ∀ n : ℕ, 3 ∣ p^n-1 → d ∣ n)
    (hj : j=d*3^w) (hjr : j<r) (ht : p^j < 3^(k+1))
    (hfront : ∀ i, 2*j ≤ i → i ≤ r → 3^(k+1)*p^(r-i)+1 < p^i ∨
      i=2*j ∧ (3:ℤ) ∣ F (3^(k+1)*p^(r-i)-1) (p^i-1))
    (hback : ∀ i, 0 < i → i ≤ r → j ∣ 2*i → ¬j ∣ i → p^i+1 < 3^(k+1)*p^(r-i)) :
    a (3^k*p^r) ≠ 1 := by
  have hj0 : 0 < j := by rw [hj];positivity
  have h3 : ¬3 ∣ p := fun h => hp3 ((hp.eq_one_or_self_of_dvd 3 h).resolve_left (by decide)).symm
  let B := padicValNat 3 (p^d-1)+w
  have per (i : ℕ) (hi : 0 < i) : 3^B ∣ p^i-1 ↔ j ∣ i := by
    rw [hj]
    exact three_period hp.one_lt h3 hd hd1 hd2 hi
  apply null_power hp hp3 ho hj0 hjr ht ((per j hj0).mpr (dvd_refl _))
  intro i hi hir hij
  constructor
  · by_cases hx : j ∣ i
    · have h2 : 2*j ≤ i := by
        obtain ⟨u,rfl⟩ := hx
        have h2 : 2 ≤ u := by
          by_contra! h
          interval_cases u <;> simp_all only [mul_zero,mul_one] <;> omega
        rw [mul_comm 2]; exact Nat.mul_le_mul_left _ h2
      rcases hfront i h2 hir with h|⟨h,h'⟩
      · exact .inl h
      refine .inr (.inr ⟨?_,h'⟩)
      rw [h,show B+1=padicValNat 3 (p^d-1)+(w+1) by dsimp [B];omega,
        three_period hp.one_lt h3 hd hd1 hd2 (by omega : 0 < 2*j),pow_succ,← mul_assoc,← hj]
      exact Nat.not_dvd_of_pos_of_lt (by omega) (by omega)
    exact .inr (.inl (mt (per _ hi).mp hx))
  apply or_iff_not_imp_right.mpr
  intro hn'
  have hn := not_not.mp hn'
  have he := one_lt_pow₀ hp.one_lt hi.ne'
  have hji : j ∣ 2*i := by
    apply (per _ (by omega : 0 < 2*i)).mp
    rw [two_mul,pow_add p,show p^i*p^i-1=(p^i+1)*(p^i-1) by
      rw [Nat.mul_sub,mul_one,add_mul,one_mul];have := Nat.le_mul_of_pos_right (p^i+1) (by omega : 0 < p^i);omega]
    exact dvd_mul_of_dvd_left hn _
  have hji' : ¬j ∣ i := by
    intro h
    have hh := one_lt_pow₀ hp.one_lt hd.ne'
    have hb := one_le_padicValNat_of_dvd (by omega : p^d-1 ≠ 0) hd1
    have hv := dvd_pow_self 3 (by dsimp [B];omega : B ≠ 0)
    have := hv.trans ((per _ hi).mpr h)
    have := hv.trans hn
    omega
  exact hback i hi hir hji hji'
