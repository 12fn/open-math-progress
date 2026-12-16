import FortyRear
open Finset OMA.S_oeis_a268298
namespace A268298

lemma forty_data {p r k j : ℕ} (hp : p.Prime) (hp' : 41 ≤ p) (hr : 7 ≤ r)
    (hj : j ≤ 7) (hl : 2*p^r<3*3^(k+1)) (he : a (3^k*p^r)=1) :
    (∃ u : Fin 6, (p^r+1).choose (3^(k+1)) ≡ stepResidue u.val [MOD 243]) ∧
    p^(r-1)+1 < 3^(k+1) ∧ ∃ b : ℕ, 3^(k+1)=3^(b+j) ∧ p^(r-3) ≤ 3^b := by
  have h3 : ¬3 ∣ p := fun h => (by omega : p ≠ 3)
    ((Nat.prime_dvd_prime_iff_eq Nat.prime_three hp).mp h).symm
  have hM := one_lt_pow₀ hp.one_lt (by omega : r ≠ 0)
  have hmin : (p^r).minFac=p := by
    have h := Nat.minFac_prime hM.ne'
    exact (Nat.prime_dvd_prime_iff_eq h hp).mp (h.dvd_of_dvd_pow (Nat.minFac_dvd _))
  have hp0 := hp.pos
  have ht := (inner_endpoint (r:=r-2) hp (by omega) (by omega) (k:=k)
    (by rwa [Nat.sub_add_cancel (by omega : 2 ≤ r)])).1
  rw [Nat.sub_add_cancel (by omega : 2 ≤ r)] at ht
  have hsize : 2900 ≤ p^r := le_trans (by decide : 2900 ≤ 41^7)
    ((Nat.pow_le_pow_left hp' 7).trans (Nat.pow_le_pow_right hp0 hr))
  have hu := forty_residue hsize (by rw [hmin];omega)
    (fun hh => h3 (Nat.prime_three.dvd_of_dvd_pow hh)) hl ht he
  have h1 := Nat.mul_le_mul_left (p^(r-1)) hp'
  rw [← pow_succ,Nat.sub_add_cancel (by omega : 1 ≤ r)] at h1
  have h0 := Nat.mul_le_mul_left (p^(r-2)) hp'
  rw [← pow_succ,show r-2+1=r-1 by omega] at h0
  have hpos := pow_pos hp0 (r-1)
  refine ⟨hu,by omega,?_⟩
  have h2 := Nat.mul_le_mul_left (p^(r-3)) hp'
  rw [← pow_succ,show r-3+1=r-2 by omega] at h2
  have hj' := Nat.pow_le_pow_right (by decide : 0 < 3) hj
  have h3' := Nat.mul_le_mul_left (p^(r-3)) hj'
  have ht : p^(r-3)*3^j ≤ 3^(k+1) := by omega
  have hk := (Nat.pow_le_pow_iff_right (by decide : 1 < (3:ℕ))).mp
    ((Nat.le_mul_of_pos_left _ (pow_pos hp0 (r-3))).trans ht)
  obtain ⟨b,hb⟩ := Nat.exists_eq_add_of_le hk
  rw [add_comm j b] at hb
  refine ⟨b,by rw [hb],?_⟩
  rw [hb,pow_add 3 b] at ht
  exact (Nat.mul_le_mul_right_iff (by positivity : 0 < 3^j)).mp ht
theorem forty_top {p k r n w j L W : ℕ} (hp : p.Prime) (hp' : 41 ≤ p)
    (hc : p ≡ 2 [MOD 3]) (hj' : j ≤ 7) (hn3 : 3 ∣ n)
    (hr : r=3^w*n) (hr' : 7 ≤ r) (hn : n=2*L+1)
    (hw : 0 < W) (hw' : 3^j ∣ W) (hd : ∀ i, 0 < i → i ≤ L → i ∣ W)
    (hd' : n ∣ W) (h3 : 3^(j+1) ∣ (W/n)*243)
    (hl : 2*p^r<3*3^(k+1)) (he : a (3^k*p^r)=1) :
    ∃ u : Fin 6, 3^(j+1) ∣ sumWeights W L+2*(W/n)*stepResidue u.val := by
  obtain ⟨hu,hp1,b,hb,hs⟩ := forty_data hp hp' hr' hj' hl he
  have hd3 : 3 ∣ r := by rw [hr];exact dvd_mul_of_dvd_right hn3 _
  have h0 := pow_pos (by decide : 0 < 3) w
  have h1 : r=2*3^w*L+3^w := by rw [hr,hn];ring
  have hf := forty_front hp hp' hc hd3 hp1 hb hs hl (by omega) (w:=w) (L:=L) (by omega)
    (by rw [mul_add,mul_one];omega) hw hw' hd
  have hi := inner_endpoint (r:=r-2) hp (by omega) (by omega) (k:=k)
    (by rwa [Nat.sub_add_cancel (by omega : 2 ≤ r)])
  rw [Nat.sub_add_cancel (by omega : 2 ≤ r)] at hi
  rw [hi.2,neg_mul,mul_assoc (↑(3^(k+1):ℕ):ℤ) ((p:ℤ)^r)] at hf
  have hx : p^(3^w) ≡ 2 [MOD 3] := by
    obtain ⟨i,h⟩ := (show Odd (3^w) from (by decide : Odd 3).pow)
    apply (hc.pow _).trans
    rw [h,pow_succ,pow_mul]
    have h' : 2^2 ≡ 1 [MOD 3] := by decide
    simpa using (h'.pow i).mul_right 2
  have hx' : (p^(3^w))^n=p^r := by rw [← pow_mul,← hr]
  have hg := forty_rear hx (show Odd n from ⟨L,hn⟩) hw hw' hd'
    (show Odd (3^(k+1)) from (by decide : Odd 3).pow)
  rw [hx',Nat.cast_pow p,← pow_mul,← pow_mul,← hr,show 3^w*(2*W)=2*3^w*W by ring] at hg
  have h := stride_cancel (by positivity) hf hg
  rw [← mul_add,Int.modEq_zero_iff_dvd] at h
  have h' : 3^(j+1) ∣ p^r*(sumWeights W L+2*(W/n)*(p^r+1).choose (3^(k+1))) := by exact_mod_cast h
  have hp3 : ¬3 ∣ p := by rw [Nat.ModEq] at hc;omega
  have hdv := (((Nat.prime_three.coprime_iff_not_dvd.mpr hp3).pow_left (j+1)).pow_right r).dvd_of_dvd_mul_left h'
  obtain ⟨u,hu⟩ := hu
  refine ⟨u,?_⟩
  have hstep := Nat.ModEq.of_dvd h3 (hu.mul_left' (c:=W/n))
  have hf' := (hstep.mul_left 2).add_left (sumWeights W L)
  rw [← mul_assoc 2,← mul_assoc 2] at hf'
  exact (hf'.dvd_iff (dvd_refl _)).mp hdv
#print axioms forty_top
