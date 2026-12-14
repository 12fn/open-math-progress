import SatCramer5
namespace FourSquareRefinement.Shortest
open Point Collision
variable {p m k : ℕ} {u v w a b : Point} {M d i j r s : ℤ}
namespace Setup
variable (h : Setup p m a)
include h

lemma det_prime {b' : Point} {A B C D l : ℤ}
    (hu : Near p m a u) (hv : Near p m a v) (hne : u≠v)
    (h₁ : u=b.comb b' A B) (h₂ : v=u.comb (b.comb b' C D) l p)
    (hd : A*D-B*C≠0) : A*D-B*C ∣ (p:ℤ) := by
  obtain ⟨hB,hD⟩ := h.det_dvd hu hv hne h₁ h₂ hd
  have sw (x y : ℤ) : b.comb b' x y=b'.comb b y x := by simp [comb,add_comm]
  rw [sw] at h₁ h₂
  obtain ⟨hA,hC⟩ := h.det_dvd hu hv hne h₁ h₂ (by omega)
  rw [show B*C-A*D= -(A*D-B*C) by ring,neg_dvd] at hA hC
  rw [← mul_dvd_mul_iff_left hd]
  rw [show (A*D-B*C)*p=A*((p:ℤ)*D)-B*((p:ℤ)*C) by ring]
  exact dvd_sub (mul_dvd_mul hA hD) (mul_dvd_mul hB hC)

lemma det_unit {b' : Point} {A B C D l : ℤ}
    (hu : Near p m a u) (hv : Near p m a v) (hne : u≠v)
    (h₁ : u=b.comb b' A B) (h₂ : v=u.comb (b.comb b' C D) l p)
    (hd : A*D-B*C≠0) (hb : (A*D-B*C)^2<(p:ℤ)^2) : (A*D-B*C)^2=1 := by
  have he := Int.natAbs_dvd_natAbs.mpr (h.det_prime hu hv hne h₁ h₂ hd)
  rw [Int.natAbs_natCast] at he
  rcases (Nat.dvd_prime h.prime).mp he with ht|ht
  · rw [← sq_abs,← Int.natCast_natAbs,ht];norm_num
  rw [← sq_abs,← Int.natCast_natAbs,ht] at hb
  exact (lt_irrefl _ hb).elim

end Setup
end FourSquareRefinement.Shortest
