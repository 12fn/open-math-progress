import SmallBand
open Finset OMA.S_oeis_a268298
namespace A268298


lemma even_fourth_digit {p k s v : ℕ} (hp : p.Prime) (hp3 : p ≠ 3) (hp2 : p ≠ 2)
    (hs : 7 ≤ s) (hv : 3^(k+1)=1+p^s*v) (hu : 3^(k+1) ≤ p^(2*s-3)+1)
    (he : a (3^k*p^(2*s))=1) : v+1 ≡ p [MOD p^4] := by
  have ht : 1 < 3^(k+1) := one_lt_pow₀ (by decide : 1 < 3) (by omega)
  have hv0 : 0 < v := by by_contra! hn;rw [show v=0 by omega,mul_zero] at hv;omega
  have ht7 := (Nat.pow_le_pow_right hp.pos hs).trans (Nat.le_mul_of_pos_right (p^s) hv0)
  have hd : p^7 ∣ 3^(k+1)-1 := (pow_dvd_pow p hs).trans ⟨v,by omega⟩
  have hi := even_fourth hp (hp.odd_of_ne_two hp2) (by omega : p^7<3^(k+1)) hd hs
  apply even_rel_digit (j:=3) hp hp3 hp2 (by omega) hv (by omega) hu _ he
  apply (hi.mul_right (1-(p:ℤ))).trans
  rw [Int.modEq_iff_dvd]
  refine ⟨1,?_⟩
  ring

lemma even_offset {p s d m k v : ℕ} (hp : p.Prime) (hp' : 256 ≤ p) (hd : 2 ≤ d)
    (hm : 0 < m) (hm' : 2*s=s+d+1+2*m) (hv : 3^(k+1)=1+p^s*v)
    (hl : 2*p^(s+d+1)<3*3^(k+1)) (hu : 2*3^(k+1)<3*p^(s+d+1))
    (hr : v+1 ≡ p [MOD p^d]) (he : a (3^k*p^(2*s))=1) : False := by
  have hp0 := hp.pos
  have h1 : v ≡ p-1 [MOD p^d] := by
    apply Nat.ModEq.add_right_cancel' 1
    rwa [Nat.sub_add_cancel (by omega : 1 ≤ p)]
  have h2 := (h1.mul_left' (p^s)).add_left 1
  rw [← pow_add,← hv] at h2
  apply small_band_impossible (z:=1+p^s*(p-1)) (m:=m) hp hp' (by omega : 3 ≤ s+d+1) hm hl hu _ (by
    rw [Nat.add_sub_cancel]; exact h2) (by rwa [← hm'])
  have h3 := Nat.pow_le_pow_right hp0 (by omega : s+1 ≤ s+d+1-2)
  rw [pow_succ] at h3
  have := Nat.mul_le_mul_left (p^s) (show p-1 ≤ p by omega)
  have := pow_pos hp0 (s+d+1-2)
  omega

