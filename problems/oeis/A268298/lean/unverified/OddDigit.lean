import Isolated
open Finset OMA.S_oeis_a268298
namespace A268298

lemma D_choose_p {p t : ℕ} (hp : p.Prime) (ho : Odd p) :
    D t p ≡ (p:ℤ)*↑(t/p) [ZMOD (p:ℤ)^2] := by
  have : Fact p.Prime := ⟨hp⟩
  have hh := Choose.choose_modEq_choose_mod_mul_choose_div (n := t) (k := p) (p := p)
  rw [Nat.mod_self,Nat.div_self hp.pos,Nat.choose_zero_right,Nat.choose_one_right] at hh
  have hv : Even (p-1) := by obtain ⟨v,hv⟩ := ho;exact ⟨v,by omega⟩
  rw [D,hv.neg_one_pow,one_mul,sq]
  simpa using hh.mul_left' (c := (p:ℤ))

lemma inner_three {p t : ℕ} (hp : p.Prime) (ho : Odd p) (ht : p < t) :
    inner p 1 t 1 ≡ (p:ℤ)^2*((t:ℤ)+↑(t/p)) [ZMOD (p:ℤ)^3] := by
  have hp0 := hp.pos
  have hp1 := hp.one_lt
  have ht0 : 0 < t := by omega
  have h1 : p+1 < t*p^2 := by nlinarith [Nat.le_mul_of_pos_left (p^2) ht0]
  have h2 : p^2+1 < t*p := by nlinarith
  have h3 := F_first (d := t*p^2) (b := 2) hp (dvd_mul_left _ _) (by positivity) hp1
    (dvd_refl _) (by nlinarith)
  have h4 := F_D_mod (x := t*p) (y := p^2) (a := 1) (b := 2) hp (by decide) (by decide)
    (by simp) (dvd_refl _) (by positivity) (by positivity)
  have h5 := D_twodigit hp ho hp0 t 1
  rw [pow_one,pow_one,← sq] at h5
  have h6 := (D_choose_p (t := t) hp ho).mul_left' (c := (p:ℤ))
  rw [← pow_succ'] at h6
  have hh := h3.add ((h4.trans h5).trans h6)
  simp only [inner,sum_range_succ,sum_range_zero,zero_add,Nat.sub_zero,Nat.sub_self,
    pow_one,one_mul, G_F hp1 h1,G_F (by nlinarith : 1 < p^2) h2]
  convert! hh using 1
  push_cast
  ring

lemma inner_odd_digit {p t s : ℕ} (hp : p.Prime) (ho : Odd p) (ht : p < t) (hs : 0 < s) :
    inner p (2*s-1) t 1 ≡ (p:ℤ)^(s+1)*((t:ℤ)+↑(t/p)) [ZMOD (p:ℤ)^(s+2)] := by
  induction s, hs using Nat.le_induction with
  | base => exact inner_three hp ho ht
  | succ s hs ih =>
    rw [show 2*(s+1)-1=2*s-1+2 by omega]
    have hh := inner_lift hp (by omega : 0 < t) (by decide : 0 < 1) (2*s-1)
    apply (hh.of_dvd (pow_dvd_pow _ (by omega : s+1+2 ≤ 2*s-1+3))).trans
    have h := ih.mul_right' (c := (p:ℤ))
    rw [← pow_succ,mul_right_comm ((p:ℤ)^(s+1)),← pow_succ] at h
    exact h

lemma endpoint_digits {p t s b c : ℕ} (hp : p.Prime) (ht : 1 < t)
    (hlt : t < p^(b+s))
    (h : F (p^(b+s)) t ≡ (p:ℤ)^b*c [ZMOD (p:ℤ)^(b+1)]) :
    (p ∣ c ∧ ¬p^s ∣ t-1) ∨ (∃ v : ℕ, t-1=p^s*v ∧ p ∣ v*c+1) := by
  have hp0 := hp.pos
  have hq : (p:ℤ)^b ≠ 0 := by positivity
  obtain ⟨u,hu⟩ := (h.of_dvd (pow_dvd_pow (p:ℤ) (by omega : b ≤ b+1))).dvd_iff.mpr
    (dvd_mul_right _ _)
  rw [hu,pow_succ] at h
  have hut := Int.ModEq.mul_left_cancel' hq h
  let R := (-1 : ℤ)^(t-2) * ↑((p^(b+s)-1).choose (t-2))
  have hr : R ≡ 1 [ZMOD (p:ℤ)] := alt_choose hp
    (show p^(b+s) ∣ p^(b+s)-1+1 by rw [Nat.sub_add_cancel (by omega : 1 ≤ p^(b+s))]) (by omega)
  have hh : u*(↑(t-1) : ℤ) = (p:ℤ)^s*(-R) := by
    apply mul_left_cancel₀ hq
    rw [← mul_assoc,← hu,F_mul (by omega) ht,Nat.cast_pow,pow_add (p:ℤ)]
    simp only [R,mul_neg,mul_assoc]
  by_cases hd : p^s ∣ t-1
  · right
    obtain ⟨v,hv⟩ := hd
    have hv' : (v:ℤ)*u = -R := by
      rw [hv,Nat.cast_mul,Nat.cast_pow,mul_left_comm,mul_comm u _] at hh
      exact mul_left_cancel₀ (by positivity : (p:ℤ)^s ≠ 0) hh
    have hc := (hut.mul_left (v:ℤ)).symm
    rw [hv'] at hc
    have hd' := (hc.trans hr.neg).dvd
    rw [← dvd_neg,neg_sub,sub_neg_eq_add] at hd'
    exact ⟨v,hv,by exact_mod_cast hd'⟩
  left
  refine ⟨?_,hd⟩
  by_contra hn
  have hpu : ¬ (p:ℤ) ∣ u := fun hd => hn (by exact_mod_cast hut.dvd_iff.mp hd)
  have hd' := (Nat.prime_iff_prime_int.mp hp).pow_dvd_of_dvd_mul_left s hpu
    (show (p:ℤ)^s ∣ u*↑(t-1) by rw [hh];exact dvd_mul_right _ _)
  exact hd (by exact_mod_cast hd')

theorem pure_odd_obstruction {p k s : ℕ} (hp : p.Prime) (hp3 : p ≠ 3) (hp2 : p ≠ 2)
    (hs : 0 < s) (he : a (3^k*p^(2*s+1)) = 1) :
    let t := 3^(k+1)
    p < t ∧ ((p ∣ t + t/p ∧ ¬p^s ∣ t-1) ∨ (∃ v : ℕ, t-1=p^s*v ∧ p ∣ v*(t+t/p)+1)) := by
  let t := 3^(k+1)
  have ht : 1 < t := one_lt_pow₀ (by decide : 1 < 3) (by omega)
  have hpt : p < t := by
    have ht' : t ≠ p := fun hh => hp3
      ((hp.eq_one_or_self_of_dvd 3 (hh ▸ dvd_pow_self 3 (by omega : k+1 ≠ 0))).resolve_left (by decide)).symm
    rcases lt_or_gt_of_ne ht' with h|h
    · have hh := odd_large_prime (L := 1) (k := k) hp hs (by decide) (by decide) (by simpa using h)
      exact (hh (by simpa using he)).elim
    · exact h
  refine ⟨hpt,?_⟩
  have h1 : 2*s-1+2 = 2*s+1 := by omega
  have hh := inner_endpoint (r := 2*s-1) (k := k) hp hp3 hp2 (by rwa [h1])
  have hi := inner_odd_digit hp (hp.odd_of_ne_two hp2) hpt hs
  rw [hh.2,h1] at hi
  apply endpoint_digits (b := s+1) hp ht
  · rw [h1] at hh;rw [show s+1+s=2*s+1 by omega];exact hh.1
  · rw [show s+1+s=2*s+1 by omega,Nat.cast_add];exact hi
