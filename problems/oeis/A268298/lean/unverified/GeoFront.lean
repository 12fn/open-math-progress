import GeoEnd
open Finset OMA.S_oeis_a268298
namespace A268298

lemma geo_term {p b W t i m : ℕ} (hp : 1 < p) (hi : 0 < i) (hw : i ∣ W)
    (ht : t=3^(b+4)) (hl : p^i ≤ 3^b) :
    G (t*p^m) (p^i)*((p:ℤ)^W-1) ≡
      -((t:ℤ)*((p:ℤ)^m*geoWeight p W i)) [ZMOD (t:ℤ)*243] := by
  have hp0 : 0 < p := by omega
  have h1 := one_lt_pow₀ hp hi.ne'
  have h2 : p^i+1 < t*p^m := by
    apply lt_of_lt_of_le _ (Nat.le_mul_of_pos_right _ (by positivity))
    rw [ht,pow_add];omega
  have h3 := front_shift h1 h2
  rw [Nat.cast_mul,Nat.cast_pow,Nat.cast_pow] at h3
  rw [← geoWeight_eq hw p,mul_comm (geoWeight _ _ _),← mul_assoc,h3]
  have hh := alt_many (d:=t*p^m-1) (i:=p^i-2) (b:=b) (m:=4) Nat.prime_three
    (by rw [Nat.sub_add_cancel (by omega : 1 ≤ t*p^m),ht];exact dvd_mul_right _ _) (by omega)
  have h := ((hh.mul_left ((p:ℤ)^m*geoWeight p W i)).mul_left' (c:=(t:ℤ))).neg
  convert! h using 1 <;> ring

lemma geo_front {p b W t r : ℕ} (hp : 1 < p) (ht : t=3^(b+4))
    (hl : p^(r+1) ≤ 3^b) (hw : ∀ i, 0 < i → i ≤ r+1 → i ∣ W) :
    inner p r t 1 * ((p:ℤ)^W-1) ≡
      -((t:ℤ)*(∑ j ∈ range (r+1),(p:ℤ)^(r+2-(j+1))*geoWeight p W (j+1)))
        [ZMOD (t:ℤ)*243] := by
  rw [inner,sum_mul,mul_sum,← sum_neg_distrib]
  apply Int.ModEq.sum
  intro j hj
  have h := mem_range.mp hj
  rw [one_mul,show r+2-(j+1)=r-j+1 by omega]
  exact geo_term hp (by omega) (hw _ (by omega) h) ht
    ((Nat.pow_le_pow_right (by omega) h).trans hl)
#print axioms geo_front

lemma geo_join {t F' P W S : ℤ} (ht : t ≠ 0)
    (h1 : F'*P*W ≡ t*W [ZMOD t*243])
    (h2 : F'*W ≡ -(t*S) [ZMOD t*243]) : P*S+W ≡ 0 [ZMOD 243] := by
  apply Int.ModEq.mul_left_cancel' ht
  have h3 := (h2.mul_left P).symm
  rw [show P*(F'*W)=F'*P*W by ring] at h3
  have h4 := (h3.trans h1).symm.add_left (t*(P*S))
  convert! h4 using 1 <;> ring

lemma geo_result {p k r W : ℕ} (hp : p.Prime) (hp' : 256 ≤ p)
    (hl : 2*p^(r+2) < 3*3^(k+1)) (hw : ∀ i, 0 < i → i ≤ r+1 → i ∣ W)
    (hw' : 18 ∣ W) (he : a (3^k*p^(r+2))=1) : geoExact p W (r+2) ≡ 0 [ZMOD 243] := by
  have hp3 : p ≠ 3 := by omega
  have h3 : ¬3 ∣ p := fun h => hp3 ((Nat.prime_dvd_prime_iff_eq Nat.prime_three hp).mp h).symm
  have hM := one_lt_pow₀ hp.one_lt (by omega : r+2 ≠ 0)
  have hmin : (p^(r+2)).minFac=p := by
    have h := Nat.minFac_prime hM.ne'
    exact ((Nat.prime_dvd_prime_iff_eq h hp).mp (h.dvd_of_dvd_pow (Nat.minFac_dvd _)))
  have hu := (rough_top hM (fun hh => h3 (Nat.prime_three.dvd_of_dvd_pow hh))
    (by rwa [hmin]) hl he).2
  rw [hmin,pow_succ p (r+1),Nat.mul_div_cancel _ hp.pos,← pow_succ] at hu
  have h1 := Nat.mul_le_mul_left (p^(r+1)) hp'
  rw [← pow_succ] at h1
  have hp0 := hp.pos
  have hpos := pow_pos hp0 (r+1)
  have ht : 81*p^(r+1) ≤ 3^(k+1) := by omega
  have hk : 4 ≤ k+1 := by
    by_contra! h
    have := Nat.pow_le_pow_right (by decide : 0 < 3) (by omega : k+1 ≤ 3)
    omega
  obtain ⟨b,hb⟩ := Nat.exists_eq_add_of_le hk
  rw [add_comm 4] at hb
  have h2 := geo_front hp.one_lt (t:=3^(k+1)) (b:=b) (by rw [hb])
    (by rw [hb,pow_add 3 b] at ht;omega) hw
  obtain ⟨ht',hi⟩ := inner_endpoint hp hp3 (by omega) he
  rw [hi] at h2
  change 2*(p^(r+2)+1-3^(k+1))<5*p^(r+1) at hu
  have h3' := geo_end_mod (M:=p^(r+2)) (t:=3^(k+1)) (b:=b+2)
    (by rw [show b+2+2=k+1 by omega]) (by omega) (by omega) h3 hw'
  rw [Nat.cast_pow p] at h3'
  exact geo_join (by positivity) h3' h2
#print axioms geo_result
