import SatK5
namespace FourSquareRefinement.Shortest
open Point Collision
variable {p m k : ℕ} {u v w a b : Point} {M d i j r s : ℤ}

open Spin Clifford
variable {f : Spin} {e : ℤ}

lemma not_two (hk : f.K%4=3) (hu : f.Contains u) : u.N%4≠2 := by
  obtain ⟨h₁,h₂⟩ := coord_bits hk hu.choose_spec
  have hx := powers u.x
  have hy := powers u.y
  have hz := powers u.z
  have hw := powers u.w
  unfold N
  omega

lemma opposite (h : NormPlane u w f e) (hn : u.N=(p:ℤ)*m) (hp : p%4=3)
    (hk : f.K=(m:ℤ)^2-d^2) : m%4=3 ∧ d%2=0 ∧ f.K%4=1 := by
  have hm := powers (m:ℤ)
  have hm' := Circle.sq8 (m:ℤ)
  have hd := Circle.sq8 d
  have hn' : u.N%4=(3*((m:ℤ)%4))%4 := by
    rw [hn,Int.mul_emod]
    have hp' : (p:ℤ)%4=3 := by omega
    rw [hp']
  have hh := notFour h.normalized
  by_cases h₁ : f.K%4=3
  · have h₂ := (three_bits h₁).2.2
    have hm₄ : ¬ (4:ℤ) ∣ m := by
      rintro ⟨a,ha⟩
      have : (8:ℤ) ∣ (m:ℤ)^2 := ⟨2*a^2,by rw [ha];ring⟩
      omega
    have hn₂ : u.N%4=2 := by omega
    exfalso
    rcases h.holds with h'|h'
    · exact not_two h₁ h'.1 hn₂
    exact not_two h₁ h'.1 (by rwa [exchangeNorm])
  have hh' : u.N%4≠3 := by
    intro h'
    have := h.residues h'
    omega
  have hd' := powers d
  omega

end FourSquareRefinement.Shortest
