import TallOff
open Finset OMA.S_oeis_a268298
namespace A268298

lemma tall_term {p b j W u r t l : ℕ} (hp : 1 < p) (hu : 0 < u) (hj : 0 < j)
    (ht : t=3^(b+j)) (hl : p^(r-1) ≤ 3^b) (hw : 0 < W) (hw' : 3^j ∣ W)
    (hx : (3:ℤ) ∣ (p:ℤ)^u-1) (h1 : 0 < l) (h2 : u*l<r) (hd : l ∣ W) :
    G (t*p^(r-u*l)) (p^(u*l))*((p:ℤ)^(u*W)-1) ≡
      -((t:ℤ)*(p:ℤ)^r)*↑(W/l:ℕ) [ZMOD (t:ℤ)*3^(j+1)] := by
  have hp0 : 0 < p := by omega
  have h3 := one_lt_pow₀ hp (by positivity : u*l ≠ 0)
  have h4 := (Nat.pow_le_pow_right hp0 (by omega : u*l ≤ r-1)).trans hl
  have h5 : p^(u*l)+1 < t*p^(r-u*l) := by
    apply lt_of_lt_of_le _ (Nat.le_mul_of_pos_right _ (by positivity))
    have h := Nat.pow_le_pow_right (by decide : 0 < 3) hj
    rw [ht,pow_add]
    nlinarith
  have h6 := front_shift h3 h5
  rw [Nat.cast_mul,Nat.cast_pow,Nat.cast_pow] at h6
  have h7 := alt_many (d:=t*p^(r-u*l)-1) (i:=p^(u*l)-2) (b:=b) (m:=j) Nat.prime_three
    (by rw [Nat.sub_add_cancel (by omega : 1 ≤ t*p^(r-u*l)),ht];exact dvd_mul_right _ _) (by omega)
  have hh := geom_tall_mul (l:=l) (n:=W/l) (j:=j) hx
    (by rwa [Nat.mul_div_cancel' hd]) (by rwa [Nat.mul_div_cancel' hd])
  rw [← pow_mul] at hh
  have he : (p:ℤ)^(u*W)-1=((p:ℤ)^(u*l)-1)*(∑ i ∈ range (W/l), ((p:ℤ)^(u*l))^i) := by
    rw [mul_comm _ (∑ _ ∈ _,_),geom_sum_mul,← pow_mul,mul_assoc,Nat.mul_div_cancel' hd]
  rw [he,← mul_assoc,h6]
  have h := ((h7.mul hh).mul_left ((p:ℤ)^(r-u*l))).mul_left' (c:=(t:ℤ))
  rw [one_mul, Nat.cast_ofNat,mul_left_comm _ (↑(W/l:ℕ) : ℤ),← pow_add,Nat.sub_add_cancel h2.le] at h
  convert! h.neg using 1 <;> ring
#print axioms tall_term

lemma stride_range {u r L : ℕ} {f : ℕ → ℤ} {z : ℤ} (hu : 0 < u) (hr : u*L<r)
    (hr' : r≤u*(L+1)) (h0 : ∀ i, 0 < i → i < r → ¬u ∣ i → f i ≡ 0 [ZMOD z]) :
    (∑ j ∈ range (r-1), f (j+1)) ≡ ∑ i ∈ range L, f (u*(i+1)) [ZMOD z] := by
  let g := fun i => if i<r then f i else 0
  have h := stride_sum (f:=g) (n:=L+1) hu rfl (z:=z) (by
    intro i hi _ hn
    unfold g
    split
    · exact h0 i hi (by assumption) hn
    exact Int.ModEq.refl _)
  have h1 : (∑ j ∈ range (u*(L+1)-1), g (j+1)) = ∑ j ∈ range (r-1), f (j+1) := by
    simp only [g]
    rw [← sum_filter,show (range (u*(L+1)-1)).filter (fun j => j+1<r) = range (r-1) by
      ext i;simp only [mem_filter,mem_range];omega]
  rw [h1,Nat.add_sub_cancel] at h
  apply h.trans
  apply Int.ModEq.sum
  intro j hj
  have h' := Nat.mul_le_mul_left u (show j+1 ≤ L from mem_range.mp hj)
  rw [show g (u*(j+1))=f (u*(j+1)) from if_pos (h'.trans_lt hr)]
#print axioms stride_range
