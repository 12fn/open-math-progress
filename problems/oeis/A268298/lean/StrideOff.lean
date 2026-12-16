import StrideFront
open Finset OMA.S_oeis_a268298
namespace A268298

lemma geo_off {p k w n W : ℕ} (hp : p.Prime) (hp' : 256 ≤ p) (hc : p ≡ 2 [MOD 3])
    (hw : 0 < W) (hW : 54 ∣ W) (hl : 2*p^(3^w*n)<3*3^(k+1))
    (i : ℕ) (hi : 0 < i) (hi' : i < 3^w*n) (hn : ¬3^w ∣ i) :
    G (3^(k+1)*p^(3^w*n-i)) (p^i)*((↑(p^(3^w) : ℕ) : ℤ)^W-1) ≡ 0
      [ZMOD (↑(3^(k+1):ℕ):ℤ)*↑(81:ℕ)] := by
  have hp0 := hp.pos
  have hp3 : ¬3 ∣ p := fun h => (by omega : p ≠ 3)
    ((Nat.prime_dvd_prime_iff_eq Nat.prime_three hp).mp h).symm
  obtain ⟨h1,h2⟩ := three_two_period hp.one_lt hc
  let B := padicValNat 3 (p^2-1)+w
  have hd : (3:ℤ)^(B+3) ∣ (p:ℤ)^(3^w*W)-1 := by
    have h3 : 2*3^(w+3) ∣ 3^w*W := by
      rw [pow_add,show 2*(3^w*3^3)=3^w*54 by ring]
      exact mul_dvd_mul_left _ hW
    have hv := (three_period hp.one_lt hp3 (by decide : 0 < 2) h1 h2
      (by positivity : 0 < 3^w*W)).mpr h3
    rw [← Nat.cast_pow,← Nat.cast_one (R:=ℤ),← Nat.cast_sub (Nat.one_le_pow _ p hp.pos),
      show B+3=padicValNat 3 (p^2-1)+(w+3) by unfold B;omega]
    exact_mod_cast hv
  rw [Nat.cast_pow p,← pow_mul,mul_comm (G _ _),Nat.cast_ofNat,mul_comm _ (81:ℤ)]
  apply harmonic_other (one_lt_pow₀ hp.one_lt hi.ne') (by positivity) hd
  · right
    intro h
    exact hn (dvd_trans (dvd_mul_left _ 2) ((three_period hp.one_lt hp3
      (by decide : 0 < 2) h1 h2 hi).mp h))
  left
  have hu := Nat.pow_le_pow_right hp.pos hi'
  rw [pow_succ] at hu
  have hpos := pow_pos hp.pos i
  apply lt_of_lt_of_le _ (Nat.le_mul_of_pos_right _ (by positivity))
  nlinarith

theorem top_51 {p k w : ℕ} (hp : p.Prime) (hp' : 256 ≤ p) (hc : p ≡ 2 [MOD 3])
    (hl : 2*p^(3^w*51)<3*3^(k+1)) : a (3^k*p^(3^w*51)) ≠ 1 := by
  intro he
  have hd : ∀ i : Fin 51, 0 < i.val → i.val ∣ 3099044504245996706400 := by decide +kernel
  have hh : p^(3^w) ≡ 2 [MOD 3] := by
    obtain ⟨i,hi⟩ := (show Odd (3^w) from (by decide : Odd 3).pow)
    apply (hc.pow _).trans
    rw [hi,pow_succ,pow_mul]
    have h : 2^2 ≡ 1 [MOD 3] := by decide
    simpa using (h.pow i).mul_right 2
  have hw := pow_pos (by decide : 0 < 3) w
  exact odd_geo_nonzero hh (by decide : 81 ∣ 243) geom_test_51
    (stride_result hp hp' hw (by omega) hl (fun i hi hu => hd ⟨i,hu⟩ hi)
      (by decide) (by decide) (by decide)
      (geo_off hp hp' hc (by decide) (by decide) hl) he)
#print axioms top_51
