import Wieferich
open Finset OMA.S_oeis_a268298
namespace A268298

lemma shifted_endpoint {p t s b : ℕ} {c : ℤ} (hp : p.Prime) (ht : 1 < t)
    (hlt : t < p^(b+s)) (hc : ¬(p:ℤ) ∣ c)
    (h : F (p^(b+s)) t ≡ (p:ℤ)^b*c [ZMOD (p:ℤ)^(b+1)]) :
    ∃ v : ℕ, t-1=p^s*v ∧ (p:ℤ) ∣ (v:ℤ)*c+1 := by
  have hp0 := hp.pos
  have hq : (p:ℤ)^b ≠ 0 := by positivity
  obtain ⟨u,hu⟩ := (h.of_dvd (pow_dvd_pow (p:ℤ) (by omega : b ≤ b+1))).dvd_iff.mpr
    (dvd_mul_right _ _)
  rw [hu,pow_succ] at h
  have hut := Int.ModEq.mul_left_cancel' hq h
  let R := (-1:ℤ)^(t-2)*↑((p^(b+s)-1).choose (t-2))
  have hr : R ≡ 1 [ZMOD (p:ℤ)] := alt_choose hp
    (show p^(b+s) ∣ p^(b+s)-1+1 by rw [Nat.sub_add_cancel (by omega : 1 ≤ p^(b+s))]) (by omega)
  have hh : u*(↑(t-1) : ℤ) = (p:ℤ)^s*(-R) := by
    apply mul_left_cancel₀ hq
    rw [← mul_assoc,← hu,F_mul (by omega) ht,Nat.cast_pow,pow_add (p:ℤ)]
    simp only [R,mul_neg,mul_assoc]
  have hpu : ¬ (p:ℤ) ∣ u := fun hd => hc (hut.dvd_iff.mp hd)
  have hd := (Nat.prime_iff_prime_int.mp hp).pow_dvd_of_dvd_mul_left s hpu
    (show (p:ℤ)^s ∣ u*↑(t-1) by rw [hh];exact dvd_mul_right _ _)
  obtain ⟨v,hv⟩ := (show p^s ∣ t-1 by exact_mod_cast hd)
  rw [hv,Nat.cast_mul,Nat.cast_pow,mul_left_comm,mul_comm u _] at hh
  have hv' := mul_left_cancel₀ (by positivity : (p:ℤ)^s ≠ 0) hh
  have hvc := (hut.mul_left (v:ℤ)).symm
  rw [hv'] at hvc
  have hd' := (hvc.trans hr.neg).dvd
  rw [← dvd_neg,neg_sub,sub_neg_eq_add] at hd'
  exact ⟨v,hv,hd'⟩

lemma prime_edge {p t q r : ℕ} (hp : p.Prime) (hq : q.Prime) (ht : 2 < t)
    (htp : t < p) (hqp : q < p) (hr : 2 ≤ r) :
    boundary p r t q ≡ -F (p^r) (t*q) [ZMOD (p:ℤ)^r] := by
  have hp0 := hp.pos
  have hq0 := hq.pos
  have hq1 := hq.one_lt
  have ht0 : 0 < t := by omega
  have hh : t*q+1 < p^r := by
    have h1 := Nat.mul_le_mul (show t+1 ≤ p by omega) (show q+1 ≤ p by omega)
    have h2 := Nat.pow_le_pow_right hp.pos hr
    nlinarith
  have h1 : t+1 < q*p^r := by nlinarith [Nat.le_mul_of_pos_left (p^r) hq0]
  have h2 : q+1 < t*p^r := by nlinarith [Nat.le_mul_of_pos_left (p^r) ht0]
  have h3 : 2 < t*q*p^r := by nlinarith [Nat.le_mul_of_pos_right (t*q) (by positivity : 0 < p^r)]
  rw [boundary,prime_anti hq (fun f g => G (t*g*p^r) f - G (f*p^r) (t*g)),
    G_unit h3,one_mul,mul_one,G_F (by nlinarith : 1 < t*q) hh,G_F hq1 h2,G_F (by omega : 1 < t) h1]
  have ha := F_mod hp (dvd_mul_left (p^r) t) (by positivity) hq1
    (Nat.not_dvd_of_pos_of_lt (by omega : 0 < q-1) (by omega))
  have hb := F_mod hp (dvd_mul_left (p^r) q) (by positivity) (by omega : 1 < t)
    (Nat.not_dvd_of_pos_of_lt (by omega : 0 < t-1) (by omega))
  simpa only [sub_zero,zero_sub,add_zero] using (ha.sub hb).add_left (-F (p^r) (t*q))
#print axioms prime_edge

theorem prime_interior_necessary {k p q s b : ℕ} {c : ℤ}
    (hp : p.Prime) (hq : q.Prime) (hq3 : q ≠ 3)
    (htp : 3^(k+1) < p) (hqp : q < p) (hs : 0 < s) (hb : 0 < b)
    (hc : ¬(p:ℤ) ∣ c)
    (hi : interior p (b+s-2) (3^(k+1)) q ≡ (p:ℤ)^b*c [ZMOD (p:ℤ)^(b+1)])
    (ha : a (3^k*(q*p^(b+s)))=1) :
    ∃ v : ℕ, 3^(k+1)*q-1=p^s*v ∧ (p:ℤ) ∣ (v:ℤ)*c+1 := by
  let t : ℕ := 3^(k+1)
  have ht : 2 < t := by dsimp [t];rw [pow_succ'];have := pow_pos (by decide : 0 < 3) k;omega
  have ht' : t < p := htp
  have h3 : ¬3 ∣ q*p^(b+s) := by
    intro h
    rcases Nat.prime_three.dvd_or_dvd h with h|h
    · exact hq3 ((hq.eq_one_or_self_of_dvd 3 h).resolve_left (by decide)).symm
    exact (by omega : p ≠ 3) ((hp.eq_one_or_self_of_dvd 3
      (Nat.prime_three.dvd_of_dvd_pow h)).resolve_left (by decide)).symm
  have hr : b+s-2+2=b+s := by omega
  have hh := split_boundary (k:=k) hp (Nat.coprime_primes hq hp |>.mpr hqp.ne)
    hq.pos (b+s-2) (by rwa [hr])
  rw [hr,ha,sub_self] at hh
  have h0 := prime_edge hp hq ht ht' hqp (by omega : 2 ≤ b+s)
  have h1 := h0.of_dvd (pow_dvd_pow _ (by omega : b+1 ≤ b+s))
  have h2 := h1.symm.neg
  rw [neg_neg,← eq_neg_of_add_eq_zero_left hh.symm] at h2
  have hq0 := hq.pos
  refine shifted_endpoint hp (t:=t*q) (by nlinarith) ?_ hc (h2.trans hi)
  have hpow := Nat.pow_le_pow_right hp.pos (by omega : 2 ≤ b+s)
  nlinarith [Nat.mul_lt_mul_of_lt_of_le ht' hqp.le hp.pos]

lemma inner_small_mixed {p u v : ℕ} (hp : p.Prime) (hu : 0 < u) (hv : 0 < v)
    (_hu' : u < p) (hv' : v < p) :
    G (u*p^2) (v*p) ≡ (p:ℤ)^2*u [ZMOD (p:ℤ)^3] := by
  have hp0 := hp.one_lt
  have h1 : 1 < v*p := lt_of_lt_of_le hp0 (Nat.le_mul_of_pos_left _ hv)
  have h2 : v*p+1 < u*p^2 := by
    nlinarith [Nat.mul_le_mul_right p hv',Nat.le_mul_of_pos_left (p^2) hu]
  rw [G_F h1 h2]
  have hh := F_first hp (dvd_mul_left (p^2) u) (by positivity) h1 (dvd_mul_left p v)
    (by nlinarith)
  rw [Nat.cast_mul,Nat.cast_pow,mul_comm (u:ℤ)] at hh
  exact hh
#print axioms prime_interior_necessary

lemma interior_mixed_odd {p q t s : ℕ} (hp : p.Prime) (ho : Odd p) (hq : q.Prime)
    (ht : 0 < t) (htp : t < p) (hqp : q < p) (hp' : p < t*q) (hs : 0 < s) :
    interior p (2*s-1) t q ≡
      (p:ℤ)^(s+1)*((t:ℤ)*q+↑(t*q/p)+t-q) [ZMOD (p:ℤ)^(s+2)] := by
  have hq0 := hq.pos
  have hh := (inner_small_mixed hp ht hq0 htp hqp).sub (inner_small_mixed hp hq0 ht hqp htp)
  have h1 : inner p 1 t q ≡ (p:ℤ)^2*t-(p:ℤ)^2*q [ZMOD (p:ℤ)^3] := by
    simp only [inner,sum_range_succ,sum_range_zero,zero_add,Nat.sub_zero,Nat.sub_self,
      pow_one,G_swap (t*p) (q*p^2),← sub_eq_add_neg]
    exact hh
  have h2 := interior_iter hp ht q 1 (s-1)
  rw [show 1+2*(s-1)=2*s-1 by omega,show 1+2+(s-1)=s+2 by omega] at h2
  apply h2.trans
  rw [interior,prime_anti hq (fun f g => inner p 1 (t*g) f),mul_one]
  have h3 := ((inner_three hp ho hp').add h1).mul_left' (c := (p:ℤ)^(s-1))
  rw [← pow_add,show s-1+3=s+2 by omega] at h3
  convert! h3 using 1
  rw [show s+1=s-1+2 by omega,pow_add]
  push_cast
  ring

theorem prime_mixed_odd {p q k s : ℕ} (hp : p.Prime) (hq : q.Prime) (hq3 : q ≠ 3)
    (htp : 3^(k+1) < p) (hqp : q < p) (hs : 0 < s)
    (he : a (3^k*(q*p^(2*s+1)))=1) :
    let t : ℕ := 3^(k+1)
    let c := (t:ℤ)*q+↑(t*q/p)+t-q
    p < t*q ∧ ((p:ℤ) ∣ c ∨ ∃ v : ℕ, t*q-1=p^s*v ∧ (p:ℤ) ∣ (v:ℤ)*c+1) := by
  let t : ℕ := 3^(k+1)
  have ht : 2 < t := by dsimp [t];rw [pow_succ'];have := pow_pos (by decide : 0 < 3) k;omega
  have ht' : t < p := htp
  have h3 : ¬3 ∣ q := fun h => hq3 ((hq.eq_one_or_self_of_dvd 3 h).resolve_left (by decide)).symm
  have hlt : p < t*q := by
    rcases lt_trichotomy p (t*q) with h|h|h
    · exact h
    · have h1 := hp.eq_one_or_self_of_dvd t (show t ∣ p by rw [h];exact dvd_mul_right _ _)
      omega
    exact (odd_large_prime hp hs hq.pos h3 h he).elim
  refine ⟨hlt,or_iff_not_imp_left.mpr fun hc => ?_⟩
  have hh := interior_mixed_odd hp (hp.odd_of_ne_two (by omega)) hq (by omega : 0 < t) ht' hqp hlt hs
  exact prime_interior_necessary (b:=s+1) hp hq hq3 htp hqp hs (by omega) hc
    (by rw [show s+1+s-2=2*s-1 by omega];exact hh)
    (by rwa [show s+1+s=2*s+1 by omega])
#print axioms prime_mixed_odd

theorem prime_mixed_even {p q k s : ℕ} (hp : p.Prime) (hq : q.Prime) (hq3 : q ≠ 3)
    (htp : 3^(k+1) < p) (hqp : q < p) (hs : 0 < s)
    (he : a (3^k*(q*p^(2*s)))=1) :
    let t : ℕ := 3^(k+1)
    (p:ℤ) ∣ central t q ∨ ∃ v : ℕ, t*q-1=p^s*v ∧ (p:ℤ) ∣ (v:ℤ)*central t q+1 := by
  apply or_iff_not_imp_left.mpr
  intro hc
  exact prime_interior_necessary (b:=s) hp hq hq3 htp hqp hs hs hc
    (by rw [← two_mul];exact interior_even hp (by positivity) q hs) (by rwa [← two_mul])
#print axioms prime_mixed_even
