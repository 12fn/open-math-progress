import RotorStart4
namespace FourSquareRefinement.Rotor
open Quaternion
variable {p n m : ℕ}
variable {w v t a b : ℍ[ℤ]} {s r : ℤ}

def quotient (s : ℤ) (t : ℍ[ℤ]) : ℍ[ℤ] := ⟨t.re/s,t.imI/s,t.imJ/s,t.imK/s⟩

lemma quotient_exact (hs : 0<s) (t : ℍ[ℤ]) : quotient s (s • t)=t := by
  apply Quaternion.ext <;> simp [quotient,hs.ne']

def test (u : ℤ × ℍ[ℤ]) : Prop :=
  ∃ e : ℍ[ℤ], normSq e=u.1 ∧
    u.2*star e=u.1 • quotient u.1 (u.2*star e) ∧ accepts (quotient u.1 (u.2*star e))

lemma unscale {u : ℤ × ℍ[ℤ]} {e : ℍ[ℤ]} (hu : Terminal n s u)
    (he : normSq e=u.1) (h : u.2*star e=u.1 • w) : normSq w=n := by
  have hh := congrArg normSq h
  rw [map_mul,normSq_smul,normSq_star,he,hu.norm] at hh
  apply mul_left_cancel₀ (pow_ne_zero 2 hu.positive.ne')
  linear_combination -hh

lemma test_good {u : ℤ × ℍ[ℤ]} (hu : Terminal n s u) (h : test u) : Good n := by
  obtain ⟨e,he,h₁,h₂⟩ := h
  exact good_of (unscale hu he h₁) h₂

lemma test_of (hn : 0<n) (hw : normSq w=n) (hs : 0<s) (ht : normSq t=(n:ℤ)*s)
    (he : t=w*b) (ha : accepts w) : test (reduce n s t) := by
  obtain ⟨e,hee,hef⟩ := extraction hn hw hs ht he
  refine ⟨e,hee,?_⟩
  rw [hef,quotient_exact (finish hs ht).positive]
  exact ⟨rfl,ha⟩


end FourSquareRefinement.Rotor
