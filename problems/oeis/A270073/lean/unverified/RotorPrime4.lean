import RotorCover4
namespace FourSquareRefinement.Rotor
open Quaternion
variable {p n m : ℕ}
variable {w v t a b : ℍ[ℤ]} {s r : ℤ}

lemma short (hu : 16*(n:ℤ)*s^2<(n.minFac:ℤ)^2) (ha : small n a) :
    s*normSq a<n.minFac := by
  have hh : (s*normSq a)^2<(n.minFac:ℤ)^2 := by
    rw [mul_pow,mul_comm]
    exact lt_of_le_of_lt (mul_le_mul_of_nonneg_right ha.2 (sq_nonneg s)) hu
  nlinarith [Int.natCast_nonneg n.minFac]

lemma prime_short (hp : p.Prime) (hl : 16<p) (ha : small p a) :
    1*normSq a<p.minFac := by
  apply short _ ha
  rw [hp.minFac_eq,one_pow,mul_one]
  have hh : 16<(p:ℤ) := by omega
  nlinarith

lemma run_one (hp : p.Prime) (hl : 16<p) (hv : normSq v=p) (ha : small p a) :
    (run p 1 v a).1=1 ∧ normSq (run p 1 v a).2=p := by
  have h := run_end (show (0:ℤ)<1 by decide) (by rwa [mul_one] : normSq v=(p:ℤ)*1) ha
  have h₁ := unity h (prime_short hp hl ha)
  exact ⟨h₁,by rw [h.norm,h₁,mul_one]⟩

theorem prime_cover (hp : p.Prime) (hl : 16<p) (hv : normSq v=p) (hw : normSq w=p) :
    ∃ a e : ℍ[ℤ], small p a ∧ normSq e=1 ∧ (run p 1 v a).2*e=w := by
  obtain ⟨a,e,ha,he,hh⟩ := cover hp.squarefree (show (0:ℤ)<1 by decide)
    (by rwa [mul_one] : normSq v=(p:ℤ)*1) hw
  rw [(run_one hp hl hv ha).1] at he hh
  exact ⟨a,star e,ha,by rwa [normSq_star],by rwa [one_smul] at hh⟩


end FourSquareRefinement.Rotor
