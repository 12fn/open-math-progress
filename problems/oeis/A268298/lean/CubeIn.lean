import CubeEnd
open Finset OMA.S_oeis_a268298
namespace A268298

lemma unit_cancel_mod {p r : ℕ} (hp : p.Prime) {x y d : ℤ} (hd : (p:ℤ) ∣ d-1)
    (h : x*d ≡ y*d [ZMOD (p:ℤ)^r]) : x ≡ y [ZMOD (p:ℤ)^r] := by
  have hn : ¬(p:ℤ) ∣ d := fun hd' => (Nat.prime_iff_prime_int.mp hp).not_dvd_one
    ((dvd_sub_right hd').mp hd)
  rw [Int.modEq_iff_dvd,← sub_mul] at h
  exact Int.modEq_iff_dvd.mpr ((Nat.prime_iff_prime_int.mp hp).pow_dvd_of_dvd_mul_right _ hn h)

lemma cube_first {p t v : ℕ} (hp : p.Prime) (ho : Odd p) (ht : t=1+p*v) :
    (↑((t*p^2).choose (p-1)) : ℤ) ≡ (p:ℤ)^2*(1+p*((v:ℤ)+1)) [ZMOD (p:ℤ)^4] := by
  have hp0 := hp.pos
  have ht0 : 0 < t := by omega
  have hd : 0 < t*p^2 := by positivity
  have hh := F_mul hd hp.one_lt
  rw [F_odd _ ho,Nat.cast_sub hp0,Nat.cast_one,Nat.cast_mul,Nat.cast_pow] at hh
  have h := (alt_many (d:=t*p^2-1) (b:=1) (m:=1) (i:=p-2) hp
    (by rw [Nat.sub_add_cancel hd];exact dvd_mul_left _ _) (by rw [pow_one];omega)).mul_left'
      (c:=(p:ℤ)^2)
  rw [← pow_add] at h
  have h1 := h.mul_left (t:ℤ)
  rw [← mul_assoc,← neg_eq_iff_eq_neg.mpr hh] at h1
  apply unit_cancel_mod hp (d:=1-(p:ℤ)) ⟨-1,by ring⟩
  rw [← neg_sub (p:ℤ) 1,mul_neg]
  apply h1.trans
  rw [Int.modEq_iff_dvd,ht]
  exact ⟨-((v:ℤ)+1),by push_cast;ring⟩

lemma cube_choose_t {p t v : ℕ} (hp : p.Prime) (ht : t=1+p*v) (htp : p < t) :
    (↑(t.choose p):ℤ) ≡ (v:ℤ)*(1+p) [ZMOD (p:ℤ)^2] := by
  have h := (choose_twodigit hp v 1)
  rw [one_mul,Nat.choose_one_right,mul_comm v p,show p*v=t-1 by omega] at h
  have he := congrArg (fun n : ℕ => (n:ℤ)) (Nat.choose_mul_succ_eq (t-1) p)
  rw [Nat.sub_add_cancel (by omega : 1 ≤ t),Nat.cast_mul,Nat.cast_mul,Nat.cast_sub htp.le] at he
  have h' := h.mul_right (t:ℤ)
  rw [he] at h'
  apply unit_cancel_mod hp (d:=(t:ℤ)-p) ⟨(v:ℤ)-1,by rw [ht];push_cast;ring⟩
  apply h'.trans
  rw [Int.modEq_iff_dvd,ht]
  exact ⟨(v:ℤ)*(v-1),by push_cast;ring⟩

lemma cube_second {p t v : ℕ} (hp : p.Prime) (ho : Odd p) (ht : t=1+p*v) (htp : p < t) :
    (↑((t*p).choose (p^2-1)):ℤ) ≡ (p:ℤ)^2*v [ZMOD (p:ℤ)^4] := by
  have hp0 := hp.pos
  have hh := F_relate (x:=t*p) (show 0 < p^2 by positivity)
  have hev : Even (p^2-1) := by obtain ⟨q,hq⟩ := ho.pow (n:=2);exact ⟨q,by omega⟩
  rw [F_odd _ ho.pow,D,hev.neg_one_pow,one_mul,Nat.cast_mul,Nat.cast_pow] at hh
  have hu := choose_twodigit hp t p
  rw [← sq] at hu
  have h := (hu.trans (cube_choose_t hp ht htp)).mul_left' (c:=(p:ℤ)^2)
  rw [← pow_add,← hh] at h
  apply unit_cancel_mod hp (d:=(t:ℤ)*p-p^2+1) ⟨(t:ℤ)-p,by ring⟩
  apply h.trans
  rw [Int.modEq_iff_dvd,ht]
  exact ⟨(v:ℤ)*(v-1),by push_cast;ring⟩
#print axioms cube_first
#print axioms cube_second
