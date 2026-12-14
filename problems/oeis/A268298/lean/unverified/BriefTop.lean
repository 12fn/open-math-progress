import ShortInner
open Finset OMA.S_oeis_a268298
namespace A268298

theorem brief_top {p k r n w j L W : ℕ} (hp : p.Prime) (hp' : 5 ≤ p)
    (hc : p ≡ 2 [MOD 3]) (hj : 0 < j) (hj' : j ≤ 8) (hv : 2 ≤ w)
    (hr : r=3^w*n) (hr' : 7 ≤ r) (hn : n=2*L+1)
    (hw : 0 < W) (hw' : 3^j ∣ W) (hd : ∀ i, 0 < i → i ≤ L → i ∣ W)
    (hd' : n ∣ W)
    (hl : 2*p^r<3*3^(k+1)) (he : a (3^k*p^r)=1) :
    3^(j+1) ∣ sumWeights W L+2*(W/n)*(p^r+1).choose (3^(k+1)) := by
  have h0 := pow_pos (by decide : 0 < 3) w
  have h1 : r=2*3^w*L+3^w := by rw [hr,hn];ring
  have h9 : 9 ≤ 3^w := Nat.pow_le_pow_right (by decide : 0 < 3) hv
  have hp0 := hp.pos
  have ht : p^(2*3^w*L)*3^j ≤ 3^(k+1) := by
    have h1' := Nat.mul_le_mul_left (p^(2*3^w*L)) (Nat.pow_le_pow_right (by decide : 0 < 3) hj')
    have h2 := Nat.mul_le_mul_left (p^(2*3^w*L)) ((Nat.pow_le_pow_left hp' 9).trans (Nat.pow_le_pow_right hp0 h9))
    rw [← pow_add,← h1] at h2
    omega
  have hk := (Nat.pow_le_pow_iff_right (by decide : 1 < (3:ℕ))).mp
    ((Nat.le_mul_of_pos_left _ (pow_pos hp0 _)).trans ht)
  obtain ⟨b,hb⟩ := Nat.exists_eq_add_of_le hk
  rw [add_comm j b] at hb
  rw [hb,pow_add 3 b] at ht
  have hs := (Nat.mul_le_mul_right_iff (by positivity : 0 < 3^j)).mp ht
  have hf := brief_front hp hp' hc hj (congrArg (fun x => 3^x) hb) hs hl (by omega) (w:=w) (L:=L) (by omega)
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
  exact hdv

lemma brief_cancel {x m a c z d : ℕ} (hm : 0 < m) (h : m ∣ a+c*x)
    (h' : m ∣ a+c*z) (he : m/m.gcd c = d) : x ≡ z [MOD d] := by
  rw [← he]
  exact Nat.ModEq.cancel_left_div_gcd hm (Nat.ModEq.add_left_cancel (Nat.ModEq.refl a)
    ((Nat.modEq_zero_iff_dvd.mpr h).trans (Nat.modEq_zero_iff_dvd.mpr h').symm))
