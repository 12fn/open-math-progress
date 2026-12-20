import Bases
import Orbit
import Model
namespace Plane

theorem twelve :
    ∃ (d : ℝ) (X : Fin 3 × Fin 4 → V5), 0 < d ∧
      Code simple5 prod5 X (d * (3*(1+Real.sqrt 3)-1)) d := by
  obtain ⟨Z,hz⟩ := model_exists
  have hs := Real.sq_sqrt (show (0:ℝ) ≤ 3 by norm_num)
  have he : c (Real.sqrt 3) * (3*(1+Real.sqrt 3)-1) = 2+t (Real.sqrt 3) := by
    unfold c t
    nlinarith
  refine ⟨c (Real.sqrt 3), fun q => turn (phase (Real.sqrt 3) q.1) (Z q.2), ?_, ?_⟩
  · unfold c
    nlinarith [Real.sqrt_nonneg 3]
  · rw [he]
    exact orbit hs hz

#print axioms Plane.twelve
end Plane

namespace Plane
theorem twelve_bases : Realized 5 (Fin 3 × Fin 4) 3 := by
  obtain ⟨d,X,hd,hp,hdg,hoff⟩ := twelve
  refine ⟨d, fun j => columns5 (X j), hd, ?_, ?_⟩
  · intro i
    rw [cb5, lift5 _ (hp i), hdg]
  · intro i j h
    rw [cb5, lift5 _ (hp i), lift5 _ (hp j)]
    exact hoff i j h

#print axioms Plane.twelve_bases
end Plane
