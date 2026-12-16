import TopWeightShift
open Finset OMA.S_oeis_a268298
namespace A268298

lemma uniform_front {p k j b w r L W : ℕ} (hp : p.Prime) (hp' : 256 ≤ p)
    (hc : p ≡ 2 [MOD 3]) (h3 : 3 ∣ r) (ht' : p^(r-1)+1<3^(k+1)) (ht : 3^(k+1)=3^(b+j))
    (hl : p^(r-2) ≤ 3^b) (hg : 2*p^r<3*3^(k+1)) (hr : 2 ≤ r)
    (h1 : 2*3^w*L<r) (h2 : r≤2*3^w*(L+1))
    (hw : 0 < W) (hw' : 3^j ∣ W) (hd : ∀ i, 0 < i → i ≤ L → i ∣ W) :
    inner p (r-2) (3^(k+1)) 1 * ((p:ℤ)^(2*3^w*W)-1) ≡
      -((↑(3^(k+1):ℕ):ℤ)*(p:ℤ)^r)*↑(sumWeights W L)
       [ZMOD (↑(3^(k+1):ℕ):ℤ)*3^(j+1)] := by
  have hx : (3:ℤ) ∣ (p:ℤ)^(2*3^w)-1 := by
    have h : (p:ℤ) ≡ 2 [ZMOD 3] := by exact_mod_cast hc
    have h' := ((h.pow 2).trans (by decide : (2:ℤ)^2 ≡ 1 [ZMOD 3])).pow (3^w)
    rw [one_pow,← pow_mul] at h'
    exact h'.symm.dvd
  rw [stride_inner hr,sum_mul,sumWeights_eq,Nat.cast_sum,mul_sum]
  apply (stride_range (f:=fun i => G (3^(k+1)*p^(r-i)) (p^i)*((p:ℤ)^(2*3^w*W)-1))
    (by positivity) h1 h2 (tall_off hp hp' hc hw hw' hg)).trans
  apply Int.ModEq.sum
  intro i hi
  have hi' : i+1 ≤ L := mem_range.mp hi
  exact weighted_tall_term hp.one_lt (by positivity) ht hl hw hw' hx (by omega)
    ((Nat.mul_le_mul_left _ hi').trans_lt h1) (hd _ (by omega) hi') h3 ht'
#print axioms uniform_front

lemma end_five_shift {M t b : ℕ} (ht : t=3^(b+1+4)) (hm : t ≤ M+1) (hh : 81*(M+1-t) < t) :
    F M t * ((M:ℤ)+1) ≡ (t:ℤ) [ZMOD (t:ℤ)*3^5] := by
  let e := M+1-t
  have ho : Odd t := by rw [ht];exact (by decide : Odd 3).pow
  have he : t+e=M+1 := Nat.add_sub_of_le hm
  have he' : e < 3^(b+1) := by
    have h : t=3^(b+1)*81 := by rw [ht,pow_add 3 (b+1)];rfl
    unfold e;omega
  have h1 := choose_shift_lt (x:=t) (n:=e) (a:=5) Nat.prime_three
    (by rw [ht,show b+1+4=5+b by omega]) he' (by decide)
  rw [Nat.choose_self,Nat.cast_one,← Nat.choose_symm_add] at h1
  rw [he] at h1
  have h2 := Nat.add_one_mul_choose_eq M (t-1)
  rw [Nat.sub_add_cancel ho.pos] at h2
  rw [F_odd _ ho,mul_comm _ ((M:ℤ)+1),← Nat.cast_one (R:=ℤ),← Nat.cast_add,← Nat.cast_mul,h2,
    Nat.cast_mul,mul_comm _ (t:ℤ)]
  simpa using h1.mul_left' (c:=(t:ℤ))


lemma uniform_rear {p j W n t b : ℕ} (hp : p ≡ 2 [MOD 3]) (hn : Odd n) (hW : 0 < W)
    (hw : 3^j ∣ W) (hd : n ∣ W) (hw' : 3^(j-4) ∣ W/n) (hj : 5 ≤ j) (ht : t=3^(b+j))
    (hm : t ≤ p^n+1) (hh : 81*(p^n+1-t) < t) :
    F (p^n) t*((p:ℤ)^(2*W)-1) ≡
      (t:ℤ)*((p:ℤ)^n*(2*↑(W/n : ℕ))) [ZMOD (t:ℤ)*3^(j+1)] := by
  have h1 := end_five_shift (b:=b+j-5) (by rw [ht,show b+j-5+1+4=b+j by omega]) hm hh
  rw [Nat.cast_pow p] at h1
  have h2 := tall_last hp hn hW hw hd
  have hv : (3:ℤ)^(j-4) ∣ geoLast p (2*W) n :=
    (h2.of_dvd (pow_dvd_pow _ (by omega : j-4 ≤ j+1))).dvd_iff.mpr
      (dvd_mul_of_dvd_right (dvd_mul_of_dvd_right (by exact_mod_cast hw') _) _)
  apply Int.ModEq.trans _ (h2.mul_left' (c:=(t:ℤ)))
  rw [← geoLast_eq (p:=p) (mul_dvd_mul_left 2 hd),Int.modEq_iff_dvd]
  obtain ⟨v,hv⟩ := hv
  obtain ⟨u,hu⟩ := h1.dvd
  rw [hv,show j+1=5+(j-4) by omega,pow_add (3:ℤ) 5]
  exact ⟨u*v,by linear_combination 3^(j-4)*v*hu⟩
#print axioms uniform_rear
