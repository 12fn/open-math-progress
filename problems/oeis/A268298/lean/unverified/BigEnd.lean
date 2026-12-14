import BigRule
open Finset OMA.S_oeis_a268298
namespace A268298

lemma choose_shift_lt {p a b x n k : ℕ} (hp : p.Prime)
    (hd : p^(a+b) ∣ x) (hk : k < p^(b+1)) (ha : 0 < a) :
    (↑((x+n).choose k) : ℤ) ≡ ↑(n.choose k) [ZMOD (p:ℤ)^a] := by
  rw [Nat.add_choose_eq,Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,sum_range_succ',
    Nat.choose_zero_right,Nat.sub_zero,one_mul,Nat.cast_add,Nat.cast_sum,
    Int.modEq_iff_dvd,sub_add_cancel_right,dvd_neg]
  apply dvd_sum
  intro i hi
  have hp0 := hp.pos
  have hi' := mem_range.mp hi
  have hl : i+1 < p^(b+1) := by omega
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


lemma big_end_shift {M t b : ℕ} (ht : t=3^(b+1+7)) (hm : t ≤ M+1) (hh : 2187*(M+1-t) < t) :
    F M t * ((M:ℤ)+1) ≡ (t:ℤ) [ZMOD (t:ℤ)*3^8] := by
  let e := M+1-t
  have ho : Odd t := by rw [ht];exact (by decide : Odd 3).pow
  have he : t+e=M+1 := Nat.add_sub_of_le hm
  have he' : e < 3^(b+1) := by
    have h : t=3^(b+1)*2187 := by rw [ht,pow_add 3 (b+1)];rfl
    unfold e;omega
  have h1 := choose_shift_lt (x:=t) (n:=e) (a:=8) Nat.prime_three
    (by rw [ht,show b+1+7=8+b by omega]) he' (by decide)
  rw [Nat.choose_self,Nat.cast_one,← Nat.choose_symm_add] at h1
  rw [he] at h1
  have h2 := Nat.add_one_mul_choose_eq M (t-1)
  rw [Nat.sub_add_cancel ho.pos] at h2
  rw [F_odd _ ho,mul_comm _ ((M:ℤ)+1),← Nat.cast_one (R:=ℤ),← Nat.cast_add,← Nat.cast_mul,h2,
    Nat.cast_mul,mul_comm _ (t:ℤ)]
  simpa using h1.mul_left' (c:=(t:ℤ))

lemma big_weight {p i : ℕ} (hc : p ≡ 2 [MOD 3]) (hi : Even i)
    (h : 81 ∣ hugeW/i) : (3:ℤ)^4 ∣ geoWeight p hugeW i := by
  obtain ⟨n,rfl⟩ := hi
  have h1 : (p:ℤ)^2 ≡ 1 [ZMOD 3] :=
    ((show (p:ℤ) ≡ 2 [ZMOD 3] by exact_mod_cast hc).pow 2).trans (by decide)
  have h2 : (p:ℤ)^(n+n) ≡ 1 [ZMOD 3] := by
    rw [← two_mul,pow_mul]
    simpa using h1.pow n
  exact (geom_lift (b:=4) (d:=1) h2 h2 (Int.ModEq.refl _) h).1
#print axioms big_weight

lemma endpoint_3591 {p t b : ℕ} (hc : p ≡ 2 [MOD 3]) (ht : t=3^(b+1+7))
    (hm : t ≤ p^3591+1) (hh : 2187*(p^3591+1-t) < t) :
    F (p^3591) t*((p:ℤ)^hugeW-1) ≡ (t:ℤ)*geoLast p hugeW 3591 [ZMOD (t:ℤ)*3^12] := by
  have he := big_end_shift ht hm hh
  rw [Nat.cast_pow p] at he
  have hv : (3:ℤ)^4 ∣ geoLast p hugeW 3591 :=
    dvd_mul_of_dvd_right (big_weight hc (by decide) (by decide)) _
  obtain ⟨v,hv⟩ := hv
  obtain ⟨u,hu⟩ := he.dvd
  rw [Int.modEq_iff_dvd,← geoLast_eq (p:=p) (r:=3591) (by decide),hv]
  exact ⟨u*v,by linear_combination 81*v*hu⟩
#print axioms endpoint_3591
