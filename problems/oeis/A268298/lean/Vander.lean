import TopOdd
open Finset OMA.S_oeis_a268298
namespace A268298

lemma choose_shift_pow {p a b x n k : ℕ} (hp : p.Prime)
    (hd : p^(a+b) ∣ x) (hk : k ≤ p^b) (ha : 0 < a) :
    (↑((x+n).choose k) : ℤ) ≡ ↑(n.choose k) [ZMOD (p:ℤ)^a] := by
  rw [Nat.add_choose_eq,Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,sum_range_succ',
    Nat.choose_zero_right,Nat.sub_zero,one_mul,Nat.cast_add,Nat.cast_sum,
    Int.modEq_iff_dvd,sub_add_cancel_right,dvd_neg]
  apply dvd_sum
  intro i hi
  have hp0 := hp.pos
  have hi' := mem_range.mp hi
  have hl : i+1 < p^(b+1) := lt_of_le_of_lt (by omega : i+1 ≤ p^b)
    (pow_lt_pow_right₀ hp.one_lt (by omega))
  have h : p^a ∣ x.choose (i+1) := by
    have hv := prime_split_aux hp (b+1) (a-1) (i+1) (x.choose (i+1))
      (Nat.not_dvd_of_pos_of_lt (by omega) hl) (by
        rw [show b+1+(a-1)=a+b by omega]
        cases x with
        | zero => simp [Nat.choose_eq_zero_of_lt (by omega : 0 < i+1)]
        | succ x =>
          rw [mul_comm,← Nat.add_one_mul_choose_eq]
          exact dvd_mul_of_dvd_left hd _)
    rwa [Nat.sub_add_cancel ha] at hv
  rw [Nat.cast_mul]
  exact dvd_mul_of_dvd_left (by exact_mod_cast h) _
#print axioms choose_shift_pow

lemma even_third_hi {p t a b : ℕ} (hp : p.Prime) (ho : Odd p)
    (ht : p^5 < t) (hd : p^5 ∣ t-1)
    (ha : 3 ≤ a) (hb : 5 ≤ b) (hab : a+b=10) :
    G (t*p^a) (p^b) ≡ (p:ℤ)^b * ↑((p^a).choose (p^b)) [ZMOD (p:ℤ)^8] := by
  have hp0 := hp.pos
  have ht0 : 0 < t := by omega
  have hbig : p^b+1 < t*p^a := by
    have h1 := Nat.pow_le_pow_right hp0 (by omega : b+1 ≤ 5+a)
    rw [pow_succ,pow_add p 5] at h1
    have h2 := Nat.mul_lt_mul_of_pos_right ht (by positivity : 0 < p^a)
    nlinarith [hp.one_lt,show 0 < p^b by positivity]
  rw [G_F (one_lt_pow₀ hp.one_lt (by omega)) hbig]
  apply ((F_D_mod hp (by omega : 0 < a) (by omega : 0 < b)
    (dvd_mul_left (p^a) t) (dvd_refl (p^b)) (by positivity) (by positivity)).of_dvd
    (pow_dvd_pow _ (by omega : 8 ≤ a+b))).trans
  have hev : Even (p^b-1) := by obtain ⟨v,hv⟩ := ho.pow (n:=b);exact ⟨v,by omega⟩
  rw [D,hev.neg_one_pow,one_mul,Nat.cast_pow]
  obtain ⟨v,hv⟩ := hd
  have h : (p:ℤ)^(8-b) ∣ ↑((p^a).choose (p^b)) - (↑((t*p^a).choose (p^b)) : ℤ) := by
    have ht' : t*p^a=p^(5+a)*v+p^a := by rw [show t=p^5*v+1 by omega,pow_add];ring
    rw [ht']
    exact (choose_shift_pow hp (b:=b)
      (dvd_mul_of_dvd_left (pow_dvd_pow p (by omega : 8-b+b ≤ 5+a)) v)
      le_rfl (by omega : 0 < 8-b)).dvd
  rw [Int.modEq_iff_dvd,← mul_sub,show (p:ℤ)^8=(p:ℤ)^b*p^(8-b) by
    rw [← pow_add,Nat.add_sub_of_le (by omega : b ≤ 8)]]
  exact mul_dvd_mul_left _ h
#print axioms even_third_hi

lemma even_third_lo {p t a b : ℕ} (hp : p.Prime)
    (ht : p^5 < t) (hd : p^5 ∣ t-1)
    (ha : 6 ≤ a) (hb : 3 ≤ b) (hab : a+b=10) :
    G (t*p^a) (p^b) ≡ (p:ℤ)^a [ZMOD (p:ℤ)^8] := by
  have hp0 := hp.pos
  have ht0 : 0 < t := by omega
  have ht1 := Nat.pow_le_pow_right hp0 (by omega : b ≤ 5)
  have hd0 : 0 < t*p^a := by positivity
  have h1 : 1 < p^b := one_lt_pow₀ hp.one_lt (by omega)
  have hb' : p^b+1 < t*p^a := by
    nlinarith [one_lt_pow₀ hp.one_lt (by omega : a ≠ 0)]
  rw [G_F h1 hb']
  have hh := F_mul hd0 h1
  rw [Nat.cast_sub (by omega : 1 ≤ p^b),Nat.cast_mul,Nat.cast_pow,Nat.cast_pow,Nat.cast_one] at hh
  have hz := alt_many (d:=t*p^a-1) (b:=b) (m:=2) hp
    (by rw [Nat.sub_add_cancel hd0];exact dvd_mul_of_dvd_right (pow_dvd_pow _ (by omega)) _)
    (by omega : p^b-2 < p^b)
  have hm := (hz.mul_left' (c:=(p:ℤ)^a)).mul_left (t:ℤ)
  rw [← mul_assoc,← neg_eq_iff_eq_neg.mpr hh,← pow_add] at hm
  apply unit_cancel_mod hp (d:=1-(p:ℤ)^b)
    (by rw [sub_right_comm,sub_self,zero_sub,dvd_neg];exact dvd_pow_self _ (by omega))
  rw [← neg_sub ((p:ℤ)^b) 1,mul_neg]
  apply (hm.of_dvd (pow_dvd_pow _ (by omega : 8 ≤ a+(2+1)))).trans
  rw [Int.modEq_iff_dvd]
  obtain ⟨v,hv⟩ := hd
  rw [show t=p^5*v+1 by omega]
  push_cast
  rw [show (p:ℤ)^a * -(↑p^b-1) - (↑p^5*↑v+1)*(↑p^a*1) =
    -(↑p^(a+b)+↑p^(a+5)*(v:ℤ)) by rw [pow_add,pow_add];ring,dvd_neg]
  exact dvd_add (pow_dvd_pow _ (by omega)) (dvd_mul_of_dvd_left (pow_dvd_pow _ (by omega)) _)
#print axioms even_third_lo
