import FortyStep
open Finset OMA.S_oeis_a268298
namespace A268298

lemma forty_tall_term {p b j W u r t l : ℕ} (hp : 1 < p) (hu : 0 < u)
    (ht : t=3^(b+j)) (hl : p^(r-3) ≤ 3^b) (hw : 0 < W) (hw' : 3^j ∣ W)
    (hx : (3:ℤ) ∣ (p:ℤ)^u-1) (h1 : 0 < l) (h2 : u*l<r) (hd : l ∣ W)
    (hr : 3 ∣ r) (ht' : p^(r-1)+1<t) :
    G (t*p^(r-u*l)) (p^(u*l))*((p:ℤ)^(u*W)-1) ≡
      -((t:ℤ)*(p:ℤ)^r)*↑(W/l:ℕ) [ZMOD (t:ℤ)*3^(j+1)] := by
  have hp0 : 0 < p := by omega
  have h3 := one_lt_pow₀ hp (by positivity : u*l ≠ 0)
  have h4 := Nat.pow_le_pow_right hp0 (by omega : u*l ≤ r-1)
  have h5 : p^(u*l)+1 < t*p^(r-u*l) := by
    exact lt_of_lt_of_le (by omega : p^(u*l)+1<t) (Nat.le_mul_of_pos_right _ (by positivity))
  have h6 := front_shift h3 h5
  rw [Nat.cast_mul,Nat.cast_pow,Nat.cast_pow] at h6
  have h7 := weighted_front_shift (U:=W/l) h3 (by positivity : 0 < p^(r-u*l)) ht
    (by omega) (by
      by_cases h : u*l ≤ r-3
      · exact .inl ((Nat.pow_le_pow_right hp0 h).trans hl)
      right
      have hc : ¬3 ∣ l := fun h' => by have := dvd_mul_of_dvd_right h' u;omega
      apply ((Nat.prime_three.coprime_iff_not_dvd.mpr hc).pow_left j).dvd_of_dvd_mul_left
      rwa [Nat.mul_div_cancel' hd])
  have hh := geom_tall_mul (l:=l) (n:=W/l) (j:=j) hx
    (by rwa [Nat.mul_div_cancel' hd]) (by rwa [Nat.mul_div_cancel' hd])
  rw [← pow_mul] at hh
  have he : (p:ℤ)^(u*W)-1=((p:ℤ)^(u*l)-1)*(∑ i ∈ range (W/l), ((p:ℤ)^(u*l))^i) := by
    rw [mul_comm _ (∑ _ ∈ _,_),geom_sum_mul,← pow_mul,mul_assoc,Nat.mul_div_cancel' hd]
  rw [he,← mul_assoc,h6]
  dsimp only at h7
  have hv := h7.mul_right ((p:ℤ)^(u*l))
  rw [mul_assoc] at hv
  have h := (((hh.mul_left _).trans hv).mul_left ((p:ℤ)^(r-u*l))).mul_left' (c:=(t:ℤ))
  rw [mul_left_comm _ (↑(W/l:ℕ) : ℤ),← pow_add,Nat.sub_add_cancel h2.le] at h
  convert! h.neg using 1 <;> ring
lemma forty_off {p k w r W j : ℕ} (hp : p.Prime) (hp' : 41 ≤ p) (hc : p ≡ 2 [MOD 3])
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
lemma forty_front {p k j b w r L W : ℕ} (hp : p.Prime) (hp' : 41 ≤ p)
    (hc : p ≡ 2 [MOD 3]) (h3 : 3 ∣ r) (ht' : p^(r-1)+1<3^(k+1)) (ht : 3^(k+1)=3^(b+j))
    (hl : p^(r-3) ≤ 3^b) (hg : 2*p^r<3*3^(k+1)) (hr : 2 ≤ r)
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
    (by positivity) h1 h2 (forty_off hp hp' hc hw hw' hg)).trans
  apply Int.ModEq.sum
  intro i hi
  have hi' : i+1 ≤ L := mem_range.mp hi
  exact forty_tall_term hp.one_lt (by positivity) ht hl hw hw' hx (by omega)
    ((Nat.mul_le_mul_left _ hi').trans_lt h1) (hd _ (by omega) hi') h3 ht'
