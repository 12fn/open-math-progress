import OddGeo
open Finset OMA.S_oeis_a268298
namespace A268298

lemma stride_sum {u r n : ℕ} {f : ℕ → ℤ} {z : ℤ} (hu : 0 < u) (hr : r=u*n)
    (h0 : ∀ i, 0 < i → i < r → ¬u ∣ i → f i ≡ 0 [ZMOD z]) :
    (∑ j ∈ range (r-1), f (j+1)) ≡ ∑ j ∈ range (n-1), f (u*(j+1)) [ZMOD z] := by
  let S := (range (n-1)).image fun j => u*(j+1)-1
  have hs : S ⊆ range (r-1) := by
    intro i hi
    obtain ⟨j,hj,rfl⟩ := mem_image.mp hi
    have h := mem_range.mp hj
    have := Nat.mul_lt_mul_of_pos_left (by omega : j+1<n) hu
    have huj : 0 < u*(j+1) := by positivity
    exact mem_range.mpr (by omega)
  have h : (∑ j ∈ range (r-1), f (j+1)) ≡ ∑ j ∈ S, f (j+1) [ZMOD z] := by
    apply Int.ModEq.trans (b:= ∑ i ∈ range (r-1), if i ∈ S then f (i+1) else 0)
    · apply Int.ModEq.sum
      intro i hi
      split
      · exact Int.ModEq.refl _
      next hn =>
        have h := mem_range.mp hi
        apply h0 _ (by omega) (by omega)
        rintro ⟨v,hv⟩
        have hv0 : 0 < v := Nat.pos_of_mul_pos_left (by omega : 0 < u*v)
        have hv' : v < n := (Nat.mul_lt_mul_left hu).mp (by omega)
        exact hn (mem_image.mpr ⟨v-1,mem_range.mpr (by omega),
          by rw [Nat.sub_add_cancel hv0,← hv,Nat.add_sub_cancel]⟩)
    rw [← sum_filter,show (range (r-1)).filter (fun i => i ∈ S)=S by
      ext i;rw [mem_filter];exact and_iff_right_of_imp (fun h => hs h)]
  apply h.trans
  unfold S
  rw [sum_image (by
    intro a _ b _ h
    dsimp only at h
    have ha : 0 < u*(a+1) := by positivity
    have hb : 0 < u*(b+1) := by positivity
    exact Nat.succ.inj (Nat.eq_of_mul_eq_mul_left hu (by omega : u*(a+1)=u*(b+1))))]
  apply Int.ModEq.sum
  intro j _
  rw [Nat.sub_add_cancel (by positivity : 0 < u*(j+1))]
#print axioms stride_sum

lemma stride_geo_term {p b t W u n j : ℕ} (hp : 1 < p) (hu : 0 < u)
    (ht : t=3^(b+4)) (hj : j < n-1) (hw : j+1 ∣ W) (hl : p^(u*n-1) ≤ 3^b) :
    G (t*p^(u*n-u*(j+1))) (p^(u*(j+1))) * (((↑(p^u : ℕ) : ℤ))^W-1) ≡
      -((t:ℤ)*((↑(p^u : ℕ) : ℤ)^(n-(j+1))*geoWeight (p^u) W (j+1)))
        [ZMOD (t:ℤ)*243] := by
  have h1 : u*(j+1) ≤ u*n-1 := by
    have := Nat.mul_lt_mul_of_pos_left (by omega : j+1<n) hu
    omega
  have h := geo_term (m:=u*n-u*(j+1)) hp (by positivity : 0 < u*(j+1))
    (mul_dvd_mul_left u hw) ht ((Nat.pow_le_pow_right (by omega) h1).trans hl)
  have he : geoWeight (p^u) W (j+1) = geoWeight p (u*W) (u*(j+1)) := by
    rw [geoWeight,geoWeight,Nat.mul_div_mul_left _ _ hu,Nat.cast_pow,← pow_mul]
  rw [he,Nat.cast_pow,← pow_mul,← pow_mul,Nat.mul_sub]
  exact h

lemma stride_inner {p r t : ℕ} (hr : 2 ≤ r) :
    inner p (r-2) t 1 = ∑ j ∈ range (r-1), G (t*p^(r-(j+1))) (p^(j+1)) := by
  rw [inner,show r-2+1=r-1 by omega]
  refine sum_congr rfl fun j hj => ?_
  have := mem_range.mp hj
  rw [one_mul,show r-2-j+1=r-(j+1) by omega]
#print axioms stride_geo_term
