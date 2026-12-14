import TallEnd
open Finset OMA.S_oeis_a268298
namespace A268298

lemma tall_other {k b g y j : ℕ} {D : ℤ} (hy : 1 < y) (hg : 0 < g)
    (hd : (3:ℤ)^(b+j) ∣ D) (h1 : ¬3^b ∣ y-1) (h2 : y+1 < 3^(k+1)*g) :
    G (3^(k+1)*g) y*D ≡ 0 [ZMOD (↑(3^(k+1):ℕ):ℤ)*3^(j+1)] := by
  rw [mul_comm (G _ _),Int.modEq_zero_iff_dvd,Nat.cast_pow,Nat.cast_ofNat,← pow_add]
  rcases lt_or_ge (k+1) b with hb|hb
  · exact dvd_mul_of_dvd_left ((pow_dvd_pow _ (by omega : k+1+(j+1) ≤ b+j)).trans hd) _
  obtain ⟨m,hm⟩ := Nat.exists_eq_add_of_le hb
  have ht : 2 < 3^(k+1) := by rw [pow_succ'];have := pow_pos (by decide : 0 < 3) k;omega
  rw [hm] at ht h2 ⊢
  have hi := mul_dvd_mul hd (other_three hy hg ht (.inr h1) (.inl h2))
  rw [← pow_add,show b+j+(m+1)=b+m+(j+1) by omega] at hi
  exact hi

lemma tall_off {p k w r W j : ℕ} (hp : p.Prime) (hp' : 256 ≤ p) (hc : p ≡ 2 [MOD 3])
    (hw : 0 < W) (hW : 3^j ∣ W) (hl : 2*p^r<3*3^(k+1))
    (i : ℕ) (hi : 0 < i) (hi' : i < r) (hn : ¬2*3^w ∣ i) :
    G (3^(k+1)*p^(r-i)) (p^i)*((p:ℤ)^(2*3^w*W)-1) ≡ 0
      [ZMOD (↑(3^(k+1):ℕ):ℤ)*3^(j+1)] := by
  have hp0 := hp.pos
  have hp3 : ¬3 ∣ p := fun h => (by omega : p ≠ 3)
    ((Nat.prime_dvd_prime_iff_eq Nat.prime_three hp).mp h).symm
  obtain ⟨h1,h2⟩ := three_two_period hp.one_lt hc
  let B := padicValNat 3 (p^2-1)+w
  have hd : (3:ℤ)^(B+j) ∣ (p:ℤ)^(2*3^w*W)-1 := by
    have h3 : 2*3^(w+j) ∣ 2*3^w*W := by
      rw [pow_add,← mul_assoc]
      exact mul_dvd_mul_left _ hW
    have hv := (three_period hp.one_lt hp3 (by decide : 0 < 2) h1 h2
      (by positivity : 0 < 2*3^w*W)).mpr h3
    rw [← Nat.cast_pow,← Nat.cast_one (R:=ℤ),← Nat.cast_sub (Nat.one_le_pow _ p hp.pos),
      show B+j=padicValNat 3 (p^2-1)+(w+j) by unfold B;omega]
    exact_mod_cast hv
  apply tall_other (one_lt_pow₀ hp.one_lt hi.ne') (by positivity) hd
    (mt (three_period hp.one_lt hp3 (by decide : 0 < 2) h1 h2 hi).mp hn)
  have hu := Nat.pow_le_pow_right hp.pos hi'
  rw [pow_succ] at hu
  have hpos := pow_pos hp.pos i
  apply lt_of_lt_of_le _ (Nat.le_mul_of_pos_right _ (by positivity))
  nlinarith
#print axioms tall_off
