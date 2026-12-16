import FiveAlg
open Finset OMA.S_oeis_a268298
namespace A268298

lemma front_shift {d e : ℕ} (he : 1 < e) (h : e+1 < d) :
    G d e * ((e:ℤ)-1) = -(↑d * ((-1 : ℤ)^(e-2) * ↑((d-1).choose (e-2)))) := by
  simpa only [G_F he h,Nat.cast_sub (by omega : 1 ≤ e),Nat.cast_one] using
    (F_mul (by omega : 0 < d) he : F d e * _ = _)

lemma rear_shift {d e : ℕ} (he : 1 < e) (h : e+1 < d) :
    G e d * ((d:ℤ)+1) = -(↑e * (-F (d+1) (e+1))) := by
  rw [G_swap,G_F he h,neg_mul,← Nat.cast_one (R:=ℤ),← Nat.cast_add,
    F_mul_upper (by omega),mul_neg]

lemma rear_top {d k : ℕ} :
    ∃ z : ℤ, z ≡ (↑((d+1)/3^(k+1) : ℕ) : ℤ) [ZMOD 3] ∧
      F d (3^(k+1)) * ((d:ℤ)+1) = (↑(3^(k+1):ℕ) : ℤ)*z := by
  have hv := (lucas_plus_power Nat.prime_three (by decide) 1 (d+1) (k+1)).neg
  rw [one_mul,show -F ((d+1)/3^(k+1)) (1+1) = (↑((d+1)/3^(k+1):ℕ) : ℤ) by simp [F]] at hv
  refine ⟨_,hv,?_⟩
  rw [← Nat.cast_one (R:=ℤ),← Nat.cast_add,F_mul_upper (by positivity),mul_neg]

lemma fifth_three {p k : ℕ} (hp : p.Prime) (hp' : 256 ≤ p)
    (hc : p ≡ 2 [MOD 3]) (hu : 3^(k+1)+2*p^2<p^3)
    (hl : 2*p^3<2*3^(k+1)+5*p^2) (he : a (3^k*p^5)=1) :
    (p^5+1)/3^(k+1) ≡ 2 [MOD 3] := by
  let t := 3^(k+1)
  change t+2*p^2<p^3 at hu
  change 2*p^3<2*t+5*p^2 at hl
  have hp0 := hp.pos
  have ht : 3 ≤ t := by dsimp [t];rw [pow_succ'];exact Nat.le_mul_of_pos_right _ (by positivity)
  have ht' : p^2+1 < t := by nlinarith [Nat.mul_le_mul_right (p^2) hp']
  have h1 := front_shift (by omega : 1 < p)
    (show p+1<t*p^4 by nlinarith [Nat.le_mul_of_pos_left (p^4) (by omega : 0 < t),
      Nat.pow_le_pow_right hp0 (by decide : 2 ≤ 4)])
  have h2 := front_shift (by nlinarith : 1 < p^2)
    (show p^2+1<t*p^3 by nlinarith [Nat.le_mul_of_pos_right t (by positivity : 0 < p^3)])
  have h3 := front_shift (by nlinarith [Nat.mul_le_mul_right (p^2) hp'] : 1 < p^3)
    (show p^3+1<t*p^2 by nlinarith [Nat.mul_le_mul_right (p^2) (show p+1 ≤ t by nlinarith)])
  have h4 := rear_shift (by nlinarith : 1 < t*p)
    (show t*p+1 < p^4 by nlinarith [Nat.mul_lt_mul_of_pos_right hu hp0])
  obtain ⟨z,hz,h5⟩ := rear_top (d:=p^5) (k:=k)
  rw [Nat.cast_pow p] at h5
  change _ = (t:ℤ)*z at h5
  have h := (inner_endpoint (r:=3) hp (by omega) (by omega) he).2
  change inner p 3 t 1 = F (p^5) t at h
  simp only [inner,sum_range_succ,sum_range_zero,zero_add,one_mul] at h
  norm_num only [Nat.reduceSub,Nat.reduceAdd,pow_one] at h
  have h2' := alt_choose (d:=t*p^3-1) (b:=k+1) (i:=p^2-2) Nat.prime_three
    (by rw [Nat.sub_add_cancel (by positivity : 0 < t*p^3)];exact dvd_mul_right _ _) (by change _ < t;omega)
  simp only [Nat.cast_mul,Nat.cast_pow p] at h1 h2 h3 h4
  have hh := fifth_algebra (by positivity : (t:ℤ) ≠ 0) h h1 h2 h3 h4 h5
  exact fifth_residue hc h2' hz hh
#print axioms fifth_three

lemma fifth_low {p k : ℕ} (hp : p.Prime) (hp' : 256 ≤ p)
    (hl : 2*p^3 < 3*3^(k+1)) (hu : 2*3^(k+1) < 3*p^3)
    (he : a (3^k*p^5)=1) : False := by
  obtain ⟨_,h1,h2,hc,_,_,hd⟩ := odd_near_three (s:=2) hp hp' (by decide) hl hu he
  exact fifth_quotient hp' hc (dvd_pow_self _ (by omega : k+1 ≠ 0)) h1 h2 hd
    (fifth_three hp hp' hc h1 h2 he)
#print axioms fifth_low
