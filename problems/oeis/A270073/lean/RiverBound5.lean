import RiverSign5
namespace FourSquareRefinement.River
open Spin Sector
variable {n : ℕ} {x y a b c d D : ℤ} {f : Spin}

variable {s t : State}

lemma final_bound (hd : disc s=x*y) (he : score n x y s) :
    x*y≤(n:ℤ) ∧ s.B^2≤(n:ℤ) := by
  unfold disc at hd
  have hx : 0≤x^2+y^2-x*y := by nlinarith [sq_nonneg (x-y)]
  rcases he with h|h
  · constructor <;> linarith [sq_nonneg s.A,sq_nonneg s.C,sq_nonneg (2*s.A-s.C)]
  constructor <;> linarith [sq_nonneg s.A,sq_nonneg s.C,sq_nonneg (2*s.C-s.A)]

lemma before_bound (hx : 0≤x) (hy : 0≤y) (l l' : List Bool)
    (he : score n x y (run (start x y) (l++l'))) :
    let u := run (start x y) l
    u.B^2≤(n:ℤ) ∧ |u.A*u.C|≤(n:ℤ) := by
  obtain ⟨h₁,h₂⟩ := final_bound (invariant_start x y _) he
  have hd := invariant_start x y l
  unfold disc at hd
  have hh : (run (start x y) l).B^2≤(n:ℤ) := by
    rcases run_order (s:=start x y) (.inl ⟨neg_nonpos.mpr hx,hy⟩) l with h|h
    · have ht := mul_nonpos_of_nonpos_of_nonneg h.1 h.2
      linarith
    rw [show run (start x y) (l++l')=run (run (start x y) l) l' by
      simp [run,List.foldl_append]] at h₂
    exact (aligned_run h l').trans h₂
  refine ⟨hh,abs_le.mpr ?_⟩
  constructor <;> linarith only [hh,h₁,hd,mul_nonneg hx hy,sq_nonneg (run (start x y) l).B]

end FourSquareRefinement.River
