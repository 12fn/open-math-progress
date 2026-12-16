import SatPair5
namespace FourSquareRefinement.Shortest
open Point Collision
variable {p m k : ℕ} {u v w a b : Point} {M d i j r s : ℤ}

open Spin
variable {f g : Spin}

lemma three_bits (hk : f.K%4=3) : f.b%2=1 ∧ f.d%2=1 ∧ f.K%8=3 := by
  have hb := powers f.b
  have hd := powers f.d
  have ht := powers (f.a*f.b+f.c*f.d)
  unfold K at hk ⊢
  have h₁ : f.b%2=1 ∧ f.d%2=1 ∧ (f.a*f.b+f.c*f.d)%2=1 := by omega
  have ha := powers f.a
  have hc := powers f.c
  have hl := powers (f.a*f.b-f.c*f.d)
  have h₂ := prodBit f.a f.b
  have h₃ := prodBit f.c f.d
  omega

lemma coord_bits (hk : f.K%4=3) (hu : f.Produces g u) :
    u.x%2=u.y%2 ∧ u.x%2=u.z%2 := by
  obtain ⟨hb,hd,_⟩ := three_bits hk
  have hh : (f.a*f.b+f.c*f.d)%2=1 := by
    have h₁ := powers f.b
    have h₂ := powers f.d
    have h₃ := powers (f.a*f.b+f.c*f.d)
    unfold K at hk
    omega
  obtain ⟨h,hx,hy,hz,hw,_⟩ := hu
  unfold omegaPair at h
  unfold X at hx
  unfold Y at hy
  unfold Z at hz
  unfold W at hw
  rw [← hx,← hy,← hz]
  have bit (a b : ℤ) := Int.mul_emod a b 2
  have ha := bit f.a f.b
  have hc := bit f.c f.d
  have hm := bit f.b g.d
  have hn := bit f.d g.b
  rw [hb] at ha hm
  rw [hd] at hc hn
  simp only [mul_one,one_mul,Int.emod_emod] at ha hc hm hn
  rcases (show f.a%2=0 ∧ f.c%2=1 ∨ f.a%2=1 ∧ f.c%2=0 by omega) with
    ⟨h₁,h₂⟩|⟨h₁,h₂⟩ <;>
    have hi := congrArg (fun a : ℤ => a%2) h <;>
    simp only [Int.sub_emod,Int.add_emod,Int.mul_emod,h₁,h₂,hb,hd,
      one_mul,zero_mul,Int.emod_emod] at hi ⊢ <;> omega

end FourSquareRefinement.Shortest
