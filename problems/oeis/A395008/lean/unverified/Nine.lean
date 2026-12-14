
namespace ModThreeSpread

theorem residues_zero_three {x y z : ℤ} (h : 3 ∣ x^2+y^2+z^2) :
    (3 ∣ x ∧ 3 ∣ y ∧ 3 ∣ z) ∨ (¬3 ∣ x ∧ ¬3 ∣ y ∧ ¬3 ∣ z) := by
  have hx : x%3=0 ∨ x%3=1 ∨ x%3=2 := by omega
  have hy : y%3=0 ∨ y%3=1 ∨ y%3=2 := by omega
  have hz : z%3=0 ∨ z%3=1 ∨ z%3=2 := by omega
  have hm := (((Int.mod_modEq x 3).pow 2).add ((Int.mod_modEq y 3).pow 2)).add
    ((Int.mod_modEq z 3).pow 2)
  have hm' : ((x%3)^2+(y%3)^2+(z%3)^2)%3=0 := (show _ = _ from hm).trans (Int.dvd_iff_emod_eq_zero.mp h)
  rcases hx with hx | hx | hx <;> rcases hy with hy | hy | hy <;>
    rcases hz with hz | hz | hz <;> norm_num [hx,hy,hz] at hm' <;>
    simp only [Int.dvd_iff_emod_eq_zero] <;> omega

theorem sign_residue_one (x : ℤ) (hx : ¬3∣x) :
    ∃ a : ℤ, a^2=x^2 ∧ a%3=1 := by
  by_cases h : x%3=1
  · exact ⟨x,rfl,h⟩
  · refine ⟨-x,by ring,?_⟩
    have : x%3≠0 := by simpa only [Int.dvd_iff_emod_eq_zero] using hx
    omega

theorem descent_nine (n : ℤ) (hrep : ∃ x y z : ℤ, x^2+y^2+z^2=9*n) :
    ∃ x y z : ℤ, x^2+y^2+z^2=n := by
  obtain ⟨x,y,z,he⟩ := hrep
  have h3 : 3 ∣ x^2+y^2+z^2 := ⟨3*n, by omega⟩
  rcases residues_zero_three h3 with h | h
  · obtain ⟨⟨a,ha⟩,⟨b,hb⟩,⟨c,hc⟩⟩ := h
    refine ⟨a,b,c,?_⟩
    subst x y z
    nlinarith only [he]
  · obtain ⟨a,ha,ha3⟩ := sign_residue_one x h.1
    obtain ⟨b,hb,hb3⟩ := sign_residue_one y h.2.1
    obtain ⟨c,hc,hc3⟩ := sign_residue_one z h.2.2
    have hn : a^2+b^2+c^2=9*n := by omega
    have hsum : 3 ∣ a+b+c := by omega
    have hr := reflection_rep a b c hsum
    have hdiv : 3 ∣ (-a+2*b+2*c)/3 ∧ 3 ∣ (2*a-b+2*c)/3 ∧ 3 ∣ (2*a+2*b-c)/3 := by
      obtain ⟨u,hu⟩ : 3 ∣ a-1 := by omega
      obtain ⟨v,hv⟩ : 3 ∣ b-1 := by omega
      obtain ⟨w,hw⟩ : 3 ∣ c-1 := by omega
      have hm : 3 ∣ 1+2*(u+v+w) := by
        refine ⟨n-(u^2+v^2+w^2),?_⟩
        have ea : a=3*u+1 := by omega
        have eb : b=3*v+1 := by omega
        have ec : c=3*w+1 := by omega
        rw [ea,eb,ec] at hn
        nlinarith only [hn]
      obtain ⟨k,hk⟩ := hm
      refine ⟨⟨k-u,?_⟩,⟨k-v,?_⟩,⟨k-w,?_⟩⟩ <;> omega
    obtain ⟨⟨u,hu⟩,⟨v,hv⟩,⟨w,hw⟩⟩ := hdiv
    refine ⟨u,v,w,?_⟩
    rw [hu,hv,hw,hn] at hr
    nlinarith only [hr]

theorem balanced_nine_of_rep {n : ℤ} (hrep : ∃ x y z : ℤ, x^2+y^2+z^2=n) :
    Balanced (9*n) := by
  obtain ⟨x,y,z,hm⟩ := exists_maximizer hrep
  obtain ⟨hy,hyx,hzy⟩ := maximizer_ordered hm
  have he : (3*x)^2+(3*y)^2+(3*|z|)^2=9*n := by
    have hz2 := sq_abs z
    nlinarith only [hm.1,hz2]
  apply ordered_balanced he (by positivity) (by omega) (by omega)
  exact Or.inl ⟨x-y+|z|,by ring⟩

theorem balanced_nine {n : ℤ} (hdiv : 9 ∣ n)
    (hrep : ∃ x y z : ℤ, x^2+y^2+z^2=n) : Balanced n := by
  obtain ⟨m,rfl⟩ := hdiv
  exact balanced_nine_of_rep (descent_nine m hrep)

end ModThreeSpread
