import GeoLift
open Finset OMA.S_oeis_a268298
namespace A268298

lemma geom_two_expand (x : ℤ) (n : ℕ) :
    (∑ i ∈ range (2*n), x^i) = (1+x)*(∑ i ∈ range n, (x^2)^i) := by
  by_cases h : x=1
  · subst x;simp
  apply mul_right_cancel₀ (sub_ne_zero.mpr h)
  rw [geom_sum_mul,mul_comm (1+x),mul_assoc,show (1+x)*(x-1)=x^2-1 by ring,
    geom_sum_mul,pow_mul]

lemma geo_product_lift {x y X Y : ℤ} {d b : ℕ}
    (h : x ≡ y [ZMOD (3:ℤ)^d]) (hd : (3:ℤ)^b ∣ X)
    (h' : X ≡ Y [ZMOD (3:ℤ)^(d+b)]) :
    x*X ≡ y*Y [ZMOD (3:ℤ)^(d+b)] := by
  apply Int.ModEq.trans _ (h'.mul_left y)
  rw [Int.modEq_iff_dvd,← sub_mul,pow_add]
  exact mul_dvd_mul h.dvd hd

lemma geom_lift_even {x y : ℤ} {m b d : ℕ} (hx : x^2 ≡ 1 [ZMOD 3])
    (hy : y^2 ≡ 1 [ZMOD 3]) (h : x ≡ y [ZMOD (3:ℤ)^d]) (hm : 3^b ∣ m)
    (he : Even m) :
    (3:ℤ)^b ∣ (∑ i ∈ range m, x^i) ∧
    (∑ i ∈ range m, x^i) ≡ ∑ i ∈ range m, y^i [ZMOD (3:ℤ)^(d+b)] := by
  obtain ⟨n,rfl⟩ := he
  rw [← two_mul] at hm ⊢
  have hn := ((show Nat.Coprime 3 2 by decide).pow_left b).dvd_of_dvd_mul_left hm
  obtain ⟨h1,h2⟩ := geom_lift hx hy (h.pow 2) hn
  rw [geom_two_expand,geom_two_expand]
  exact ⟨dvd_mul_of_dvd_right h1 _,geo_product_lift (h.add_left 1) h1 h2⟩
#print axioms geom_lift_even

lemma geo_weight_lift {p q W i j d : ℕ} (hp : (p:ℤ)^2 ≡ 1 [ZMOD 3])
    (hq : (q:ℤ)^2 ≡ 1 [ZMOD 3]) (h : (p:ℤ) ≡ q [ZMOD (3:ℤ)^d])
    (hd : 0 < d) (hw : 0 < W) (hW : 3^j ∣ W) (he : Even W) (hi : i ∣ W)
    {X Y : ℤ} (hxy : X ≡ Y [ZMOD (3:ℤ)^(d+padicValNat 3 i)]) :
    X*geoWeight p W i ≡ Y*geoWeight q W i [ZMOD (3:ℤ)^(j+d)] := by
  let a := padicValNat 3 i
  let b := padicValNat 3 (W/i)
  have hi' := Nat.mul_div_cancel' hi
  have hpos : i*(W/i) ≠ 0 := by rw [hi'];omega
  have hle : j ≤ a+b := by
    dsimp [a,b]
    rw [← padicValNat.mul (left_ne_zero_of_mul hpos) (right_ne_zero_of_mul hpos),
      hi',← padicValNat_dvd_iff_le hw.ne']
    exact hW
  have h1 := three_power_diff hd h (show 3^a ∣ i from pow_padicValNat_dvd)
  have h2 : 3^b ∣ W/i := pow_padicValNat_dvd
  have h3 : (3:ℤ)^b ∣ geoWeight p W i ∧
      geoWeight p W i ≡ geoWeight q W i [ZMOD (3:ℤ)^(d+a+b)] := by
    by_cases hm : Even i
    · obtain ⟨s,hs⟩ := hm
      rw [← two_mul] at hs
      have hp' : (p:ℤ)^i ≡ 1 [ZMOD 3] := by rw [hs,pow_mul];simpa using hp.pow s
      have hq' : (q:ℤ)^i ≡ 1 [ZMOD 3] := by rw [hs,pow_mul];simpa using hq.pow s
      exact geom_lift hp' hq' h1 h2
    have hm' : Even (W/i) := by
      have hh : Even (i*(W/i)) := by rwa [hi']
      exact (Nat.even_mul.mp hh).resolve_left hm
    have hp' : ((p:ℤ)^i)^2 ≡ 1 [ZMOD 3] := by
      rw [← pow_mul,mul_comm i,pow_mul];simpa using hp.pow i
    have hq' : ((q:ℤ)^i)^2 ≡ 1 [ZMOD 3] := by
      rw [← pow_mul,mul_comm i,pow_mul];simpa using hq.pow i
    exact geom_lift_even hp' hq' h1 h2 hm'
  exact (geo_product_lift hxy h3.1 h3.2).of_dvd
    (pow_dvd_pow _ (by omega : j+d ≤ d+a+b))
#print axioms geo_weight_lift
