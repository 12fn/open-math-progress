import ParityMetric
namespace FourSquareRefinement.Blade
variable {b : Bool} {d p : Spin} {n : ℕ} {r s : ℤ} {f : Spin}

lemma entryFour (hd : cost d % 8=3) (hp : metric b d p=0)
    (hn : metric b p p % 4=3) : entry b d p p % 8=4 := by
  have h := parityMetric hd hp hn
  have h1 := Boost.paritySquare p.a
  have h2 := Boost.paritySquare p.d
  obtain ⟨i,hi⟩ : ∃ i, cost d=3+8*i := ⟨cost d/8,by omega⟩
  have ho : d.a%2=1 := by unfold cost at hd; have := Boost.paritySquare d.a; omega
  have ha : d.a^2%8=1 := by
    rw [sq,Int.mul_emod]
    rw [← Int.emod_emod_of_dvd d.a (show (2:ℤ) ∣ 8 by decide)] at ho
    generalize he : d.a%8=z at *
    have hz : z=1 ∨ z=3 ∨ z=5 ∨ z=7 := by omega
    rcases hz with rfl|rfl|rfl|rfl <;> decide
  obtain ⟨j,hj⟩ : ∃ j, d.a^2=1+8*j := ⟨d.a^2/8,by omega⟩
  obtain ⟨k,hk⟩ : ∃ k, alt b p p=p.a^2+4*p.d^2+8*k := by
    cases b
    · exact ⟨p.b*p.c-p.d^2,by simp [alt,inner,metric,sg]; ring⟩
    exact ⟨-p.b*p.c,by simp [alt,inner,metric,sg]; ring⟩
  obtain ⟨l,hl⟩ : ∃ l, alt b p d=p.a*d.a+4*l :=
    ⟨sg b*(p.d*d.d-p.b*d.c-p.c*d.b),by unfold alt metric inner; ring⟩
  have ht : 8 ∣ entry b d p p-4*(p.a^2+p.d^2) := by
    rw [entry,hi,hk,hl]
    exact ⟨i*(p.a^2+4*p.d^2+8*k)+3*k+p.d^2+j*p.a^2+l*p.a*d.a+2*l^2,by
      linear_combination p.a^2*hj⟩
  omega

lemma entryEq (hf : 0<wt f) (hd : Dir b f d) (hp : On b r s f p)
    (hn : sg b*r^2+6*s^2=(n:ℤ)) : entry b d p p=target n p d := by
  have hpp := (On.metricEq hf hp).trans hn
  have hpd : metric b p d=0 := by simpa using On.polarEq hf hp hd.hom
  simp only [entry,alt,target,hpp,hpd,inner,cost]
  ring

end FourSquareRefinement.Blade
