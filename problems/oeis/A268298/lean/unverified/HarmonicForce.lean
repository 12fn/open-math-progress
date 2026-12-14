import HarmonicOdd
open Finset OMA.S_oeis_a268298
namespace A268298

lemma period_plus {p d w i : ℕ} (hp : p.Prime) (hp3 : p ≠ 3)
    (hd : 0 < d) (hd1 : 3 ∣ p^d-1) (hd2 : ∀ n : ℕ, 3 ∣ p^n-1 → d ∣ n)
    (hi : 0 < i) (h : 3^(padicValNat 3 (p^d-1)+w) ∣ p^i+1) :
    d*3^w ∣ 2*i := by
  have h3 : ¬3 ∣ p := fun h => hp3 ((hp.eq_one_or_self_of_dvd 3 h).resolve_left (by decide)).symm
  apply (three_period hp.one_lt h3 hd hd1 hd2 (by omega : 0 < 2*i)).mp
  rw [two_mul,pow_add p]
  have hm := one_lt_pow₀ hp.one_lt hi.ne'
  rw [show p^i*p^i-1=(p^i+1)*(p^i-1) by
    rw [Nat.mul_sub, mul_one,add_mul,one_mul]
    have := Nat.le_mul_of_pos_right (p^i+1) (by omega : 0 < p^i)
    omega]
  exact dvd_mul_of_dvd_left h _

theorem odd_harmonic_force {p k r w L : ℕ} (hp : p.Prime) (hp3 : p ≠ 3) (ho : Odd p)
    (hc : p ≡ 2 [MOD 3]) (hr : Odd r) (ht : 27*p^(r-1) ≤ 3^(k+1))
    (hu : 3^(k+1) < p^r) (hl : 2*p^r<3*3^(k+1)) (he : a (3^k*p^r)=1)
    (hL : 23 ≤ L) (hL' : L ≤ 68) (hlo : 2*3^w*L ≤ r-1) (hhi : r-1<2*3^w*(L+1)) :
    r=3^w*(2*L+1) := by
  obtain ⟨h1,h2⟩ := three_two_period hp.one_lt hc
  have hw : 0 < 3^w := by positivity
  have hv : 0 < 2*3^w*L := by positivity
  have hd : 3^w ∣ r := by
    by_contra h
    refine harmonic_period (w:=w) hp hp3 ho (by decide) h1 h2 rfl (by omega) hL'
      (by omega) (by omega) ((Nat.mul_le_mul_left 27 (Nat.pow_le_pow_right hp.pos hlo)).trans ht) ?_ ?_ he
    · intro i hi hi'
      rw [show i=r by omega,Nat.sub_self,pow_zero,mul_one]
      exact odd_step ((by decide : Odd 3).pow) ho.pow hu
    intro i _ hi
    rcases hi.eq_or_lt with rfl|hi
    · right
      intro ha
      exact h ((mul_dvd_mul_iff_left (by decide : (2:ℕ) ≠ 0)).mp
        (period_plus hp hp3 (by decide) h1 h2 (by omega) ha))
    left
    have hh := Nat.pow_le_pow_right hp.pos (by omega : i ≤ r-1)
    have hp0 := hp.pos
    have := pow_pos hp0 i
    exact (odd_step ho.pow ((by decide : Odd 3).pow) (by omega)).trans_le
      (Nat.le_mul_of_pos_right _ (by positivity))
  have hr0 : 0 < r := hr.pos
  obtain ⟨n,hn⟩ := hd
  have hn' : Odd n := (Nat.odd_mul.mp (hn ▸ hr : Odd (3^w*n))).2
  rw [show 2*3^w*L=3^w*(2*L) by ring] at hlo
  rw [show 2*3^w*(L+1)=3^w*(2*(L+1)) by ring] at hhi
  have hn1 : 2*L<n := (Nat.mul_lt_mul_left hw).mp (by omega)
  have hn2 : n ≤ 2*(L+1) := (Nat.mul_le_mul_left_iff hw).mp (by omega)
  obtain ⟨z,hz⟩ := hn'
  rw [hn,show n=2*L+1 by omega]
