
namespace ModThreeSpread

set_option maxHeartbeats 0 in
theorem seven_descent_certificate (x y z : ℤ) (h : 49 ∣ x^2+y^2+z^2) :
    SevenDescent.Certificate x y z := by
  have hm := (((Int.mod_modEq x 49).pow 2).add ((Int.mod_modEq y 49).pow 2)).add
    ((Int.mod_modEq z 49).pow 2)
  have hh : ((x%49)^2+(y%49)^2+(z%49)^2)%49=0 := (show _=_ from hm).trans
    (Int.dvd_iff_emod_eq_zero.mp h)
  have ht := SevenDescent.residue_certificate ⟨(x%49).toNat,by omega⟩
    ⟨(y%49).toNat,by omega⟩ ⟨(z%49).toNat,by omega⟩
  have hxt : ((x%49).toNat:ℤ)=x%49 := Int.toNat_of_nonneg (Int.emod_nonneg _ (by decide))
  have hyt : ((y%49).toNat:ℤ)=y%49 := Int.toNat_of_nonneg (Int.emod_nonneg _ (by decide))
  have hzt : ((z%49).toNat:ℤ)=z%49 := Int.toNat_of_nonneg (Int.emod_nonneg _ (by decide))
  simp only [hxt,hyt,hzt] at ht
  have ho := ht hh
  have hx7 : (x%49)%7=x%7 := by omega
  have hy7 : (y%49)%7=y%7 := by omega
  have hz7 : (z%49)%7=z%7 := by omega
  simpa only [SevenDescent.Certificate,Int.add_emod,Int.mul_emod,Int.sub_emod,
    Int.neg_emod,Int.emod_emod,hx7,hy7,hz7] using ho

theorem descent_fortynine (n : ℤ) (hrep : ∃ x y z : ℤ, x^2+y^2+z^2=49*n) :
    ∃ x y z : ℤ, x^2+y^2+z^2=n := by
  obtain ⟨x,y,z,he⟩ := hrep
  have hh := seven_descent_certificate x y z ⟨n,he⟩
  unfold SevenDescent.Certificate at hh
  simp only [← Int.dvd_iff_emod_eq_zero] at hh
  rcases hh with h | h | h | h | h | h | h | h | h
  · obtain ⟨⟨a,rfl⟩,⟨b,rfl⟩,⟨c,rfl⟩⟩ := h
    exact ⟨a,b,c,by nlinarith only [he]⟩
  · obtain ⟨⟨a,ha⟩,⟨b,hb⟩,⟨c,hc⟩⟩ := h
    refine ⟨a,b,c,?_⟩
    have ha2 := congrArg (fun t:ℤ => t^2) ha
    have hb2 := congrArg (fun t:ℤ => t^2) hb
    have hc2 := congrArg (fun t:ℤ => t^2) hc
    nlinarith only [he,ha2,hb2,hc2]
  · obtain ⟨⟨a,ha⟩,⟨b,hb⟩,⟨c,hc⟩⟩ := h
    refine ⟨a,b,c,?_⟩
    have ha2 := congrArg (fun t:ℤ => t^2) ha
    have hb2 := congrArg (fun t:ℤ => t^2) hb
    have hc2 := congrArg (fun t:ℤ => t^2) hc
    nlinarith only [he,ha2,hb2,hc2]
  · obtain ⟨⟨a,ha⟩,⟨b,hb⟩,⟨c,hc⟩⟩ := h
    refine ⟨a,b,c,?_⟩
    have ha2 := congrArg (fun t:ℤ => t^2) ha
    have hb2 := congrArg (fun t:ℤ => t^2) hb
    have hc2 := congrArg (fun t:ℤ => t^2) hc
    nlinarith only [he,ha2,hb2,hc2]
  · obtain ⟨⟨a,ha⟩,⟨b,hb⟩,⟨c,hc⟩⟩ := h
    refine ⟨a,b,c,?_⟩
    have ha2 := congrArg (fun t:ℤ => t^2) ha
    have hb2 := congrArg (fun t:ℤ => t^2) hb
    have hc2 := congrArg (fun t:ℤ => t^2) hc
    nlinarith only [he,ha2,hb2,hc2]
  · obtain ⟨⟨a,ha⟩,⟨b,hb⟩,⟨c,hc⟩⟩ := h
    refine ⟨a,b,c,?_⟩
    have ha2 := congrArg (fun t:ℤ => t^2) ha
    have hb2 := congrArg (fun t:ℤ => t^2) hb
    have hc2 := congrArg (fun t:ℤ => t^2) hc
    nlinarith only [he,ha2,hb2,hc2]
  · obtain ⟨⟨a,ha⟩,⟨b,hb⟩,⟨c,hc⟩⟩ := h
    refine ⟨a,b,c,?_⟩
    have ha2 := congrArg (fun t:ℤ => t^2) ha
    have hb2 := congrArg (fun t:ℤ => t^2) hb
    have hc2 := congrArg (fun t:ℤ => t^2) hc
    nlinarith only [he,ha2,hb2,hc2]
  · obtain ⟨⟨a,ha⟩,⟨b,hb⟩,⟨c,hc⟩⟩ := h
    refine ⟨a,b,c,?_⟩
    have ha2 := congrArg (fun t:ℤ => t^2) ha
    have hb2 := congrArg (fun t:ℤ => t^2) hb
    have hc2 := congrArg (fun t:ℤ => t^2) hc
    nlinarith only [he,ha2,hb2,hc2]
  · obtain ⟨⟨a,ha⟩,⟨b,hb⟩,⟨c,hc⟩⟩ := h
    refine ⟨a,b,c,?_⟩
    have ha2 := congrArg (fun t:ℤ => t^2) ha
    have hb2 := congrArg (fun t:ℤ => t^2) hb
    have hc2 := congrArg (fun t:ℤ => t^2) hc
    nlinarith only [he,ha2,hb2,hc2]

theorem balanced_fortynine {n : ℤ} (hdiv : 49 ∣ n)
    (hrep : ∃ x y z : ℤ, x^2+y^2+z^2=n) : Balanced n := by
  obtain ⟨m,rfl⟩ := hdiv
  obtain ⟨x,y,z,hm⟩ := exists_maximizer (descent_fortynine m hrep)
  obtain ⟨hy,hyx,hzy⟩ := maximizer_ordered hm
  have he : x^2+y^2+|z|^2=m := by simpa only [sq_abs] using hm.1
  exact seven_rep_bound he (abs_nonneg _) hzy hyx

end ModThreeSpread
