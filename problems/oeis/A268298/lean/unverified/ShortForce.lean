import ShortFront
open Finset OMA.S_oeis_a268298
namespace A268298

theorem short_force {p k r : ℕ} (hp : p.Prime) (hp5 : 5 ≤ p)
    (hr : Odd r) (hr' : 139 ≤ r)
    (hu : 3^(k+1) < p^r) (hl : 2*p^r<3*3^(k+1)) (he : a (3^k*p^r)=1) :
    p ≡ 2 [MOD 3] ∧ ∃ w : ℕ, 1 ≤ w ∧ (r=3^w*47 ∨ r=3^w*51 ∨ r=3^w*133) := by
  have ho := hp.odd_of_ne_two (by omega)
  have ht : 3*p^(r-1) ≤ 3^(k+1) := by
    have h := Nat.mul_le_mul_left (p^(r-1)) hp5
    rw [← pow_succ,Nat.sub_add_cancel (by omega : 1 ≤ r)] at h
    omega
  have htp : p^(r-1) < 3^(k+1) := by have := pow_pos hp.pos (r-1);omega
  have force (d w L : ℕ) (hd : 0 < d) (hd1 : 3 ∣ p^d-1) (hd2 : ∀ n : ℕ, 3 ∣ p^n-1 → d ∣ n)
      (hL : 23 ≤ L) (hL' : L ≤ 68) (hw : 3 ≤ d*3^w)
      (hlo : d*3^w*L ≤ r-1) (hhi : r-1 < d*3^w*(L+1)) :
      3^(padicValNat 3 (p^d-1)+w) ∣ p^r+1 := by
    by_contra h
    refine short_period (w:=w) hp (by omega) ho hd hd1 hd2 rfl hL hL' hw (by omega)
      ((Nat.mul_le_mul_left 3 (Nat.pow_le_pow_right hp.pos hlo)).trans ht) hp5 hl ?_ ?_ he
    · intro i hi hi'
      rw [show i=r by omega,Nat.sub_self,pow_zero,mul_one]
      exact odd_step ((by decide : Odd 3).pow) ho.pow hu
    intro i _ hi
    rcases hi.eq_or_lt with rfl|hi
    · exact .inr h
    left
    have hh := Nat.pow_le_pow_right hp.pos (by omega : i ≤ r-1)
    have hp0 := hp.pos
    exact (odd_step ho.pow ((by decide : Odd 3).pow) (hh.trans_lt htp)).trans_le
      (Nat.le_mul_of_pos_right _ (by positivity))
  rcases three_classes hp (by omega) with hc|hc
  · obtain ⟨w,L,hL,hL',hlo,hhi⟩ := harmonic_length (r-1) (by omega)
    have hw : 1 ≤ w := by by_contra! h;rw [show w=0 by omega,pow_zero,one_mul] at hhi;omega
    have h1 : 3 ∣ p^1-1 := by rw [pow_one];exact (Nat.modEq_iff_dvd' hp.one_lt.le).mp hc.symm
    have hf := force 1 w L (by decide) h1 (fun _ _ => one_dvd _) hL hL'
      (by rw [one_mul];exact Nat.pow_le_pow_right (by decide : 0 < 3) hw)
      (by rwa [one_mul]) (by rwa [one_mul])
    have hd := (dvd_pow_self 3 (by omega : padicValNat 3 (p^1-1)+w ≠ 0)).trans hf
    have h2 := hc.pow r
    rw [one_pow,Nat.ModEq] at h2
    omega
  obtain ⟨w,L,hL,hL',hlo,hhi⟩ := harmonic_length ((r-1)/2) (by omega)
  have hw : 1 ≤ w := by by_contra! h;rw [show w=0 by omega,pow_zero,one_mul] at hhi;omega
  have hw3 : 3 ≤ 3^w := Nat.pow_le_pow_right (by decide : 0 < 3) hw
  obtain ⟨h1,h2⟩ := three_two_period hp.one_lt hc
  have hf := force 2 w L (by decide) h1 h2 hL hL' (by omega)
    (by rw [mul_assoc];omega) (by rw [mul_assoc];omega)
  have hd := (mul_dvd_mul_iff_left (by decide : (2:ℕ) ≠ 0)).mp
    (period_plus hp (by omega) (by decide) h1 h2 (by omega) hf)
  obtain ⟨n,hn⟩ := hd
  have hn' : Odd n := (Nat.odd_mul.mp (hn ▸ hr : Odd (3^w*n))).2
  have hn1 : 2*L<n := (Nat.mul_lt_mul_left (by positivity : 0 < 3^w)).mp
    (by rw [mul_left_comm];omega)
  have hn2 : n ≤ 2*(L+1) := (Nat.mul_le_mul_left_iff (by positivity : 0 < 3^w)).mp
    (by rw [mul_left_comm (3^w)];omega)
  obtain ⟨z,hz⟩ := hn'
  rw [show n=2*L+1 by omega] at hn
  have heq : r=2*3^w*L+3^w := by rw [hn];ring
  have hh := short_length hp (by omega) ho hc (by omega) (short_bound hp5 hl (by omega))
    htp hu hl he (by omega) hL' hn
  refine ⟨hc,w,hw,?_⟩
  rcases hh with hh|hh|hh|hh <;> subst L <;> omega
#print axioms short_force
