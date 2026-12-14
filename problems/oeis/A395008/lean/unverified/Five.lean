
namespace ModThreeSpread

theorem five_geometric_large {x y z : ℤ} (hz : 0 ≤ z) (hzy : z ≤ y) (hyx : y ≤ x)
    (hxz : 3*z < x) (hxy : x ≤ 2*y) :
    2*span (4*x-3*z) (3*x+4*z) (5*y) ≤ 5*x := by
  have ha : 0 ≤ 4*x-3*z := by omega
  have hb : 0 ≤ 3*x+4*z := by omega
  have hc : 0 ≤ 5*y := by omega
  rw [span,abs_of_nonneg ha,abs_of_nonneg hb,abs_of_nonneg hc]
  omega

theorem five_geometric_small {x y z : ℤ} (hz : 0 ≤ z) (hzy : z ≤ y) (hyx : y ≤ x)
    (hxz : 3*z < x) (hxy : 2*y < x) :
    span (4*x-3*z) (3*x+4*z) (5*y) ≤ 4*(x-z) := by
  have ha : 0 ≤ 4*x-3*z := by omega
  have hb : 0 ≤ 3*x+4*z := by omega
  have hc : 0 ≤ 5*y := by omega
  rw [span,abs_of_nonneg ha,abs_of_nonneg hb,abs_of_nonneg hc]
  omega

theorem five_rep_norm (x y z : ℤ) :
    (4*x-3*z)^2+(3*x+4*z)^2+(5*y)^2=25*(x^2+y^2+z^2) := by ring

theorem five_rep_bound {n x y z : ℤ} (he : x^2+y^2+z^2=n)
    (hz : 0 ≤ z) (hzy : z ≤ y) (hyx : y ≤ x) :
    Balanced (25*n) ∨ ∃ a b c : ℤ,
      a^2+b^2+c^2=25*n ∧ span a b c ≤ 4*(x-z) := by
  have hx : 0 ≤ x := by omega
  have hy : 0 ≤ y := by omega
  by_cases h : x ≤ 3*z
  · left
    refine ⟨5*x,5*y,5*z,by nlinarith only [he],?_⟩
    rw [span_ordered (by omega) (by omega) (by omega)]
    have hprod : 0 ≤ x*(4*z-x) := mul_nonneg hx (by omega)
    have hyz : z^2 ≤ y^2 := sq_le_sq₀ hz hy |>.mpr hzy
    nlinarith only [he,hprod,hyz]
  by_cases h' : x ≤ 2*y
  · left
    have hs := five_geometric_large hz hzy hyx (by omega) h'
    refine ⟨4*x-3*z,3*x+4*z,5*y,by rw [five_rep_norm,he],?_⟩
    have hw := span_nonneg (4*x-3*z) (3*x+4*z) (5*y)
    have hp : 0 ≤ (5*x-2*span (4*x-3*z) (3*x+4*z) (5*y)) *
        (5*x+2*span (4*x-3*z) (3*x+4*z) (5*y)) := mul_nonneg (by omega) (by omega)
    nlinarith [sq_nonneg y,sq_nonneg z]
  · exact Or.inr ⟨4*x-3*z,3*x+4*z,5*y,by rw [five_rep_norm,he],
      five_geometric_small hz hzy hyx (by omega) (by omega)⟩

theorem five_zero_coordinate {x y z : ℤ} (h : 5 ∣ x^2+y^2+z^2) :
    5 ∣ x ∨ 5 ∣ y ∨ 5 ∣ z := by
  have tab : ∀ a b c : Fin 5, ((a.val:ℤ)^2+(b.val:ℤ)^2+(c.val:ℤ)^2)%5=0 →
      (a.val:ℤ)=0 ∨ (b.val:ℤ)=0 ∨ (c.val:ℤ)=0 := by decide +kernel
  have hm := (((Int.mod_modEq x 5).pow 2).add ((Int.mod_modEq y 5).pow 2)).add
    ((Int.mod_modEq z 5).pow 2)
  have hh : ((x%5)^2+(y%5)^2+(z%5)^2)%5=0 := (show _=_ from hm).trans
    (Int.dvd_iff_emod_eq_zero.mp h)
  have ht := tab ⟨(x%5).toNat,by omega⟩ ⟨(y%5).toNat,by omega⟩ ⟨(z%5).toNat,by omega⟩
  have hxt : ((x%5).toNat:ℤ)=x%5 := Int.toNat_of_nonneg (Int.emod_nonneg _ (by decide))
  have hyt : ((y%5).toNat:ℤ)=y%5 := Int.toNat_of_nonneg (Int.emod_nonneg _ (by decide))
  have hzt : ((z%5).toNat:ℤ)=z%5 := Int.toNat_of_nonneg (Int.emod_nonneg _ (by decide))
  simp only [hxt,hyt,hzt] at ht
  have ho := ht hh
  simp only [Int.dvd_iff_emod_eq_zero]
  omega

theorem five_binary_div {x y : ℤ} (hn : 5 ∣ x^2+y^2) (hx : 5 ∣ x) : 5 ∣ y := by
  have hp : Prime (5:ℤ) := by norm_num
  have hy2 : 5 ∣ y^2 := by simpa only [add_sub_cancel_left] using dvd_sub hn (dvd_pow hx (by decide : 2≠0))
  exact hp.dvd_of_dvd_pow hy2

theorem twentyfive_rotation {x y : ℤ} (hn : 25 ∣ x^2+y^2) (hx : ¬5∣x) :
    (25 ∣ 3*x-4*y ∧ 25 ∣ 4*x+3*y) ∨
    (25 ∣ 3*x+4*y ∧ 25 ∣ -4*x+3*y) := by
  have tab : ∀ a b : Fin 25,
      ((a.val:ℤ)^2+(b.val:ℤ)^2)%25=0 → (a.val:ℤ)%5≠0 →
      ((3*(a.val:ℤ)-4*b.val)%25=0 ∧ (4*(a.val:ℤ)+3*b.val)%25=0) ∨
      ((3*(a.val:ℤ)+4*b.val)%25=0 ∧ (-4*(a.val:ℤ)+3*b.val)%25=0) := by decide +kernel
  have hm := ((Int.mod_modEq x 25).pow 2).add ((Int.mod_modEq y 25).pow 2)
  have hh : ((x%25)^2+(y%25)^2)%25=0 := (show _=_ from hm).trans
    (Int.dvd_iff_emod_eq_zero.mp hn)
  have ht := tab ⟨(x%25).toNat,by omega⟩ ⟨(y%25).toNat,by omega⟩
  have hxt : ((x%25).toNat:ℤ)=x%25 := Int.toNat_of_nonneg (Int.emod_nonneg _ (by decide))
  have hyt : ((y%25).toNat:ℤ)=y%25 := Int.toNat_of_nonneg (Int.emod_nonneg _ (by decide))
  simp only [hxt,hyt] at ht
  have hhx : (x%25)%5≠0 := by
    have : x%5≠0 := by simpa only [Int.dvd_iff_emod_eq_zero] using hx
    omega
  have ho := ht hh hhx
  simp only [Int.dvd_iff_emod_eq_zero]
  omega

theorem descent_twentyfive_plane {n x y z : ℤ} (he : x^2+y^2+z^2=25*n)
    (hz : 5 ∣ z) : ∃ a b c : ℤ, a^2+b^2+c^2=n := by
  obtain ⟨c,rfl⟩ := hz
  have hn : 25 ∣ x^2+y^2 := ⟨n-c^2,by nlinarith only [he]⟩
  by_cases hx : 5∣x
  · have hy : 5∣y := five_binary_div (dvd_trans (by norm_num : (5:ℤ)∣25) hn) hx
    obtain ⟨a,rfl⟩ := hx
    obtain ⟨b,rfl⟩ := hy
    exact ⟨a,b,c,by nlinarith only [he]⟩
  · rcases twentyfive_rotation hn hx with ⟨⟨a,ha⟩,⟨b,hb⟩⟩ | ⟨⟨a,ha⟩,⟨b,hb⟩⟩
    · refine ⟨a,b,c,?_⟩
      have ha2 := congrArg (fun t:ℤ => t^2) ha
      have hb2 := congrArg (fun t:ℤ => t^2) hb
      nlinarith only [he,ha2,hb2]
    · refine ⟨a,b,c,?_⟩
      have ha2 := congrArg (fun t:ℤ => t^2) ha
      have hb2 := congrArg (fun t:ℤ => t^2) hb
      nlinarith only [he,ha2,hb2]

theorem descent_twentyfive (n : ℤ) (hrep : ∃ x y z : ℤ, x^2+y^2+z^2=25*n) :
    ∃ x y z : ℤ, x^2+y^2+z^2=n := by
  obtain ⟨x,y,z,he⟩ := hrep
  have h5 : 5 ∣ x^2+y^2+z^2 := ⟨5*n,by omega⟩
  rcases five_zero_coordinate h5 with hx | hy | hz
  · exact descent_twentyfive_plane (x:=y) (y:=z) (z:=x) (by nlinarith only [he]) hx
  · exact descent_twentyfive_plane (x:=x) (y:=z) (z:=y) (by nlinarith only [he]) hy
  · exact descent_twentyfive_plane he hz

end ModThreeSpread
