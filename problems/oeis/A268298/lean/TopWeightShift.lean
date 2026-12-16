import TopPair
open Finset OMA.S_oeis_a268298
namespace A268298

lemma weighted_front_shift {y t g b j U : ℕ} (hy : 1 < y) (hg : 0 < g)
    (ht : t=3^(b+j)) (hs : y < t) (h : y ≤ 3^b ∨ 3^j ∣ U) :
    let z := (-1:ℤ)^(y-2)*↑((t*g-1).choose (y-2))
    z*U ≡ U [ZMOD (3:ℤ)^(j+1)] := by
  dsimp only
  rcases h with h|h
  · have hh := alt_many (d:=t*g-1) (i:=y-2) (b:=b) (m:=j) Nat.prime_three
      (by rw [Nat.sub_add_cancel (Nat.mul_pos (by omega : 0 < t) hg),ht]
          exact dvd_mul_right _ _) (by omega)
    simpa only [Nat.cast_ofNat,one_mul] using hh.mul_right (U:ℤ)
  have hh := alt_many (d:=t*g-1) (i:=y-2) (b:=b+j) (m:=0) Nat.prime_three
    (by rw [Nat.sub_add_cancel (Nat.mul_pos (by omega : 0 < t) hg),ht,Nat.add_zero]
        exact dvd_mul_right _ _) (by omega)
  rw [Int.modEq_iff_dvd,pow_succ',show (U:ℤ)-(-1:ℤ)^(y-2)*↑((t*g-1).choose (y-2))*U = (1-(-1:ℤ)^(y-2)*↑((t*g-1).choose (y-2)))*U
    by ring]
  exact mul_dvd_mul (by simpa using hh.dvd) (by exact_mod_cast h)


lemma weighted_tall_term {p b j W u r t l : ℕ} (hp : 1 < p) (hu : 0 < u)
    (ht : t=3^(b+j)) (hl : p^(r-2) ≤ 3^b) (hw : 0 < W) (hw' : 3^j ∣ W)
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
      by_cases h : u*l ≤ r-2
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
#print axioms weighted_tall_term
