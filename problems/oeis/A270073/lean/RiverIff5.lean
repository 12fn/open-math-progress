import RiverEquiv5
namespace FourSquareRefinement.River
open Spin Sector
variable {n : ℕ} {x y a b c d D : ℤ} {f : Spin}

theorem unit_iff : unitTest n x y ↔ ∃ l, score n x y (run (start x y) l) := by
  constructor
  · rintro ⟨⟨a,b,c,d⟩,hp,he⟩
    have hs : score n x y (base x y ⟨|a|,|b|,|c|,|d|⟩) := by
      left
      simp only [base,Sector.left,Sector.right,sq_abs]
      rw [cost] at he
      rcases hp with h|h <;> rw [h] at he <;>
        simp only [Sector.left,Sector.right] at he <;> linarith
    change a*b-c*d=1 ∨ a*b-c*d= -1 at hp
    rcases unit_abs hp with h|h
    · obtain ⟨l,hl⟩ := build x y |a| |b| |c| |d| (abs_nonneg _) (abs_nonneg _)
        (abs_nonneg _) (abs_nonneg _) h
      exact ⟨l,by rw [hl];exact hs⟩
    obtain ⟨l,hl⟩ := build x y |d| |c| |b| |a| (abs_nonneg _) (abs_nonneg _)
      (abs_nonneg _) (abs_nonneg _) (by linarith only [h])
    exact ⟨l,by rw [hl];exact (swap (n:=n) ⟨|a|,|b|,|c|,|d|⟩ x y).mp hs⟩
  rintro ⟨l,hl⟩
  obtain ⟨f,hf,he⟩ := reach_unit (x:=x) (y:=y) l
  rw [he] at hl
  exact unit_of_score hf hl

end FourSquareRefinement.River
