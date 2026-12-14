import ShortPeriod
open Finset OMA.S_oeis_a268298
namespace A268298

lemma short_front {p k r u L d w : ℕ} (hp : p.Prime) (hp3 : p ≠ 3) (ho : Odd p)
    (hd : 0 < d) (hd1 : 3 ∣ p^d-1) (hd2 : ∀ n : ℕ, 3 ∣ p^n-1 → d ∣ n)
    (he : u=d*3^w) (hL : 0 < L) (hL' : L ≤ 68) (hr : u*L ≤ r-1)
    (ht : 27*p^(u*L) ≤ 3^(k+1)) (ht1 : p^(r-1) < 3^(k+1))
    (hr' : r-1 < u*(L+1)) (hr0 : 1 < r) (ha : a (3^k*p^r)=1) :
    ((p:ℤ)^(u*harmonicBase)-1)*F (p^r) (3^(k+1)) ≡
      (-(↑(3^(k+1):ℕ):ℤ)*p^r)*↑(∑ j ∈ range L, harmonicBase/(j+1) : ℕ)
        [ZMOD 81*↑(3^(k+1):ℕ)] := by
  have hu : 0 < u := by rw [he];positivity
  have hp0 := hp.pos
  have hp' : 3 ≤ p := by have := hp.two_le;obtain ⟨a,ha⟩ := ho;omega
  have h3 : ¬3 ∣ p := fun h => hp3 ((hp.eq_one_or_self_of_dvd 3 h).resolve_left (by decide)).symm
  have h3' : ¬3 ∣ p^r := fun h => h3 (Nat.prime_three.dvd_of_dvd_pow h)
  let t := 3^(k+1)
  let D := (p:ℤ)^(u*harmonicBase)-1
  let Z : ℤ := 81*t
  let B := padicValNat 3 (p^d-1)+w
  have hd' : (3:ℤ)^(B+3) ∣ D := harmonic_factor hp hp3 hd hd1 hd2 he
  have hb : 0 < B := by
    have hh := one_lt_pow₀ hp.one_lt hd.ne'
    have := one_le_padicValNat_of_dvd (by omega : p^d-1 ≠ 0) hd1
    dsimp [B];omega
  have per (i : ℕ) (hi : 0 < i) : 3^B ∣ p^i-1 ↔ u ∣ i := by
    rw [he];exact three_period hp.one_lt h3 hd hd1 hd2 hi
  have hsum : (∑ i ∈ range (r-1+1), G (3^(k+1)*(p^r/p^i)) (p^i)) =
      F (p^r) (3^(k+1)) := by
    have hh := residual (k:=k) (by positivity) h3'
    have ht' : 3^(k+1) < p^r := by
      have h := (inner_endpoint (r:=r-2) hp hp3 (by omega) (k:=k)
        (by rwa [Nat.sub_add_cancel (by omega : 2 ≤ r)])).1
      rwa [Nat.sub_add_cancel (by omega : 2 ≤ r)] at h
    have ht0 : 1 < 3^(k+1) := one_lt_pow₀ (by decide) (by omega)
    rw [ha,sub_self,Nat.sum_divisorsAntidiagonal (fun x y => G (3^(k+1)*y) x),
      Nat.sum_divisors_prime_pow hp,sum_range_succ,Nat.div_self (by positivity : 0 < p^r),
      mul_one,G_swap (3^(k+1)),G_F ht0 (odd_step ((by decide : Odd 3).pow) ho.pow ht')] at hh
    rw [Nat.sub_add_cancel (by omega : 1 ≤ r)]
    exact eq_of_sub_eq_zero (by rw [sub_eq_add_neg];exact hh.symm)
  rw [← hsum,mul_sum]
  apply harmonic_sum hu hr
  · intro i hi hn
    rw [Nat.pow_div (by omega : i ≤ r) hp0]
    by_cases h0 : i=0
    · have h3t : 2 < 3^(k+1) := by rw [pow_succ'];have := pow_pos (by decide : 0 < 3) k;omega
      rw [h0,pow_zero,G_unit (h3t.trans_le (Nat.le_mul_of_pos_right _ (by positivity))),mul_zero]
    apply harmonic_other (one_lt_pow₀ hp.one_lt h0) (by positivity) hd'
    · by_cases h : u ∣ i
      · obtain ⟨v,rfl⟩ := h
        have hv : L+1 ≤ v := by
          by_contra! hh
          have hv0 : 0 < v := Nat.pos_of_mul_pos_left (Nat.pos_of_ne_zero h0)
          exact hn (v-1) (by omega) (by rw [Nat.sub_add_cancel hv0])
        have := Nat.mul_le_mul_left u hv;omega
      exact .inr (mt (per i (by omega)).mp h)
    left
    exact (odd_step ho.pow ((by decide : Odd 3).pow)
      ((Nat.pow_le_pow_right hp0 hi).trans_lt (by have := pow_pos hp0 (r-1);omega))).trans_le (Nat.le_mul_of_pos_right _ (by positivity))
  intro j hj
  have hi := Nat.mul_le_mul_left u (show j+1 ≤ L from hj)
  have hi' : u*(j+1) ≤ r := by omega
  rw [Nat.pow_div hi' hp0]
  apply harmonic_weight hp.one_lt ho hu ((dvd_pow_self 3 hb.ne').trans ((per u hu).mpr (dvd_refl _))) (by omega) hi'
  · exact Nat.mul_div_cancel' (harmonic_dvd (by omega) (by omega))
  exact (Nat.mul_le_mul_left 27 (Nat.pow_le_pow_right hp0 hi)).trans ht
lemma short_length {p k r w L : ℕ} (hp : p.Prime) (hp3 : p ≠ 3) (ho : Odd p)
    (hc : p ≡ 2 [MOD 3]) (hr : 1 < r) (ht : 27*p^(2*3^w*L) ≤ 3^(k+1)) (ht1 : p^(r-1) < 3^(k+1))
    (hu : 3^(k+1) < p^r) (hl : 2*p^r<3*3^(k+1)) (he : a (3^k*p^r)=1)
    (hL : 0 < L) (hL' : L ≤ 68) (hn : r=3^w*(2*L+1)) :
    L=8 ∨ L=23 ∨ L=25 ∨ L=66 := by
  have hw0 : 0 < 3^w := by positivity
  have heq : r=2*3^w*L+3^w := by rw [hn];ring
  obtain ⟨h1,h2⟩ := three_two_period hp.one_lt hc
  have h := short_front (w:=w) (u:=2*3^w) hp hp3 ho (by decide) h1 h2
    rfl hL hL' (by omega) ht ht1 (by rw [mul_add,mul_one];omega) hr he
  let t := 3^(k+1)
  let y := -((p:ℤ)^(3^w))
  have ht0 : 2 < t := by dsimp [t];rw [pow_succ'];have := pow_pos (by decide : 0 < 3) k;omega
  have hyn : (p:ℤ)^r = -y^(2*L+1) := by
    dsimp [y]
    rw [Odd.neg_pow (show Odd (2*L+1) from ⟨L,rfl⟩),neg_neg,← pow_mul,← hn]
  have hy2 : (p:ℤ)^(2*3^w*harmonicBase)=(y^2)^harmonicBase := by
    dsimp [y]
    rw [neg_sq,← pow_mul,← pow_mul]
    ring
  have hy : y ≡ 1 [ZMOD 3] := by
    have hy' : (p:ℤ) ≡ -1 [ZMOD 3] := by
      have hx : (p:ℤ) ≡ 2 [ZMOD 3] := by exact_mod_cast hc
      exact hx.trans (by decide)
    have ho' : Odd (3^w) := (by decide : Odd 3).pow
    simpa only [y,ho'.neg_one_pow,neg_neg] using (hy'.pow (3^w)).neg
  obtain ⟨z,hz,hf⟩ := rear_top (d:=p^r) (k:=k)
  have hv : (p^r+1)/3^(k+1)=1 := Nat.div_eq_of_lt_le (by omega) (by dsimp [t] at ht0;omega)
  rw [hv,Nat.cast_one] at hz
  rw [Nat.cast_pow p,hyn,neg_add_eq_sub] at hf
  rw [hy2,hyn,neg_mul_neg] at h
  have hy' : y ≠ 1 := by
    dsimp [y]
    have : (0:ℤ) ≤ (p:ℤ)^(3^w) := by positivity
    omega
  exact odd_harmonic_check hL hL'
    (odd_endpoint_algebra (by omega) hy hy' (by positivity) hz hf h)
