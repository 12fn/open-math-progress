import EvenRelNext
open Finset OMA.S_oeis_a268298
namespace A268298

lemma central_even_approx {p t a b s d : ℕ} (hp : p.Prime) (ho : Odd p)
    (hd1 : 1 ≤ d) (hs : 2*d ≤ s+1) (ht : p^s < t) (hd : p^s ∣ t-1)
    (ha : s < a+d) (hb : s < b+d) (hab : a+b=2*s) :
    G (t*p^a) (p^b) ≡ (p:ℤ)^b * ↑((p^a).choose (p^b)) [ZMOD (p:ℤ)^(s+d)] := by
  have hp0 := hp.pos
  have ht0 : 0 < t := by omega
  have hbig : p^b+1 < t*p^a := by
    have h1 := Nat.pow_le_pow_right hp0 (by omega : b+1 ≤ s+a)
    rw [pow_succ,pow_add p s] at h1
    have h2 := Nat.mul_lt_mul_of_pos_right ht (by positivity : 0 < p^a)
    nlinarith [hp.one_lt,show 0 < p^b by positivity]
  rw [G_F (one_lt_pow₀ hp.one_lt (by omega)) hbig]
  apply ((F_D_mod hp (by omega : 0 < a) (by omega : 0 < b)
    (dvd_mul_left (p^a) t) (dvd_refl (p^b)) (by positivity) (by positivity)).of_dvd
    (pow_dvd_pow _ (by omega : s+d ≤ a+b))).trans
  have hev : Even (p^b-1) := by obtain ⟨v,hv⟩ := ho.pow (n:=b);exact ⟨v,by omega⟩
  rw [D,hev.neg_one_pow,one_mul,Nat.cast_pow]
  obtain ⟨v,hv⟩ := hd
  have h : (p:ℤ)^(s+d-b) ∣ ↑((p^a).choose (p^b)) - (↑((t*p^a).choose (p^b)) : ℤ) := by
    have ht' : t*p^a=p^(s+a)*v+p^a := by rw [show t=p^s*v+1 by omega,pow_add];ring
    rw [ht']
    exact (choose_shift_pow hp (b:=b)
      (dvd_mul_of_dvd_left (pow_dvd_pow p (by omega : s+d-b+b ≤ s+a)) v)
      le_rfl (by omega : 0 < s+d-b)).dvd
  rw [Int.modEq_iff_dvd,← mul_sub,show (p:ℤ)^(s+d)=(p:ℤ)^b*p^(s+d-b) by
    rw [← pow_add,Nat.add_sub_of_le (by omega : b ≤ s+d)]]
  exact mul_dvd_mul_left _ h

