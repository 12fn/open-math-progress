import UniformBound
open Finset OMA.S_oeis_a268298
namespace A268298

theorem uniform_top {p k r n w j L W : ℕ} (hp : p.Prime) (hp' : 256 ≤ p)
    (hc : p ≡ 2 [MOD 3]) (hj : 5 ≤ j) (hj' : j ≤ 7) (hn3 : 3 ∣ n)
    (hr : r=3^w*n) (hr' : 2 ≤ r) (hn : n=2*L+1)
    (hw : 0 < W) (hw' : 3^j ∣ W) (hd : ∀ i, 0 < i → i ≤ L → i ∣ W)
    (hd' : n ∣ W) (h3 : 3^(j-4) ∣ W/n)
    (hl : 2*p^r<3*3^(k+1)) (he : a (3^k*p^r)=1) :
    3^(j+1) ∣ sumWeights W L+2*(W/n) := by
  obtain ⟨hu,hp1,b,hb,hs⟩ := uniform_gap hp hp' hr' hj' hl he
  have hd3 : 3 ∣ r := by rw [hr];exact dvd_mul_of_dvd_right hn3 _
  have h0 := pow_pos (by decide : 0 < 3) w
  have h1 : r=2*3^w*L+3^w := by rw [hr,hn];ring
  have hf := uniform_front hp hp' hc hd3 hp1 hb hs hl hr' (w:=w) (L:=L) (by omega)
    (by rw [mul_add,mul_one];omega) hw hw' hd
  have hi := inner_endpoint (r:=r-2) hp (by omega) (by omega) (k:=k)
    (by rwa [Nat.sub_add_cancel hr'])
  rw [Nat.sub_add_cancel hr'] at hi
  rw [hi.2,neg_mul,mul_assoc (↑(3^(k+1):ℕ):ℤ) ((p:ℤ)^r)] at hf
  have hx : p^(3^w) ≡ 2 [MOD 3] := by
    obtain ⟨i,h⟩ := (show Odd (3^w) from (by decide : Odd 3).pow)
    apply (hc.pow _).trans
    rw [h,pow_succ,pow_mul]
    have h' : 2^2 ≡ 1 [MOD 3] := by decide
    simpa using (h'.pow i).mul_right 2
  have hx' : (p^(3^w))^n=p^r := by rw [← pow_mul,← hr]
  have hg := uniform_rear hx (show Odd n from ⟨L,hn⟩) hw hw' hd' h3 hj hb
    (by rw [hx'];exact hi.1.le.trans (by omega)) (by rwa [hx'])
  rw [hx',Nat.cast_pow p,← pow_mul,← pow_mul,← hr,show 3^w*(2*W)=2*3^w*W by ring] at hg
  have h := stride_cancel (by positivity) hf hg
  rw [← mul_add,Int.modEq_zero_iff_dvd] at h
  have h' : 3^(j+1) ∣ p^r*(sumWeights W L+2*(W/n)) := by exact_mod_cast h
  have hp3 : ¬3 ∣ p := by rw [Nat.ModEq] at hc;omega
  exact (((Nat.prime_three.coprime_iff_not_dvd.mpr hp3).pow_left (j+1)).pow_right r).dvd_of_dvd_mul_left h'
#print axioms uniform_top

theorem uniform_1269 {p k w : ℕ} (hp : p.Prime) (hp' : 256 ≤ p) (hc : p ≡ 2 [MOD 3])
    (hl : 2*p^(3^w*1269)<3*3^(k+1)) : a (3^k*p^(3^w*1269)) ≠ 1 := by
  intro he
  have hr : 2 ≤ 3^w*1269 := by have := pow_pos (by decide : 0 < 3) w;omega
  exact tall_test_1269 (uniform_top (j:=5) (w:=w) (n:=1269) (L:=634) hp (by omega) hc (by decide) (by decide)
    (by decide) rfl hr (by decide) (by decide) (by decide)
    (fun i hi hu => tall_factor_1269 ⟨i,by omega⟩ hi)
    (by decide) (by decide) hl he)
#print axioms uniform_1269

theorem uniform_10773 {p k w : ℕ} (hp : p.Prime) (hp' : 256 ≤ p) (hc : p ≡ 2 [MOD 3])
    (hl : 2*p^(3^w*10773)<3*3^(k+1)) : a (3^k*p^(3^w*10773)) ≠ 1 := by
  intro he
  have hr : 2 ≤ 3^w*10773 := by have := pow_pos (by decide : 0 < 3) w;omega
  exact tall_test_10773 (uniform_top (j:=7) (w:=w) (n:=10773) (L:=5386) hp (by omega) hc (by decide) (by decide)
    (by decide) rfl hr (by decide) (by decide) (by decide)
    (fun i hi hu => tall_factor_10773 ⟨i,by omega⟩ hi)
    (by decide) (by decide) hl he)
#print axioms uniform_10773
