import SimpleClear3
namespace FourSquareRefinement.Blade
variable {b : Bool} {d p : Spin}

lemma parityMetric (hd : cost d % 8=3) (hp : metric b d p=0)
    (hn : metric b p p % 4=3) : p.a%2+p.d%2=1 := by
  have h (x : ℤ) : x^2%4=x%2 := by
    rw [sq,Int.mul_emod,← Int.emod_emod_of_dvd x (show (2:ℤ) ∣ 4 by decide)]
    generalize he : x%4=z
    have hz : 0≤z ∧ z<4 := by omega
    obtain ⟨hl,hu⟩ := hz
    interval_cases z <;> decide
  have hd' : d.a%2=1 ∧ d.b%2+d.c%2=1 := by
    unfold cost at hd
    have := h d.a
    have := h d.b
    have := h d.c
    omega
  have hp' : (d.a*p.a+d.b*p.b+d.c*p.c)%2=0 := by
    unfold metric at hp
    have ht : 2 ∣ d.a*p.a+d.b*p.b+d.c*p.c :=
      ⟨sg b*(d.b*p.c+d.c*p.b)-sg b*d.d*p.d,by linear_combination hp⟩
    omega
  rw [Int.add_emod,Int.add_emod (d.a*p.a),Int.mul_emod d.a,Int.mul_emod d.b,Int.mul_emod d.c,hd'.1] at hp'
  have hs : (p.a^2+p.b^2+p.c^2+2*p.d^2)%4=3 := by
    have he : ∃ k, p.a^2+p.b^2+p.c^2+2*p.d^2=metric b p p+4*k := by
      cases b
      · exact ⟨-p.b*p.c+p.d^2,by simp [metric,sg]; ring⟩
      exact ⟨p.b*p.c,by simp [metric,sg]; ring⟩
    obtain ⟨k,hk⟩ := he
    omega
  have := h p.a
  have := h p.b
  have := h p.c
  have := h p.d
  rcases (show d.b%2=0 ∧ d.c%2=1 ∨ d.b%2=1 ∧ d.c%2=0 by omega) with ⟨he,hf⟩|⟨he,hf⟩ <;>
    rw [he,hf] at hp' <;> simp only [one_mul,zero_mul] at hp' <;> omega

end FourSquareRefinement.Blade
