import MinimumFactor5
namespace FourSquareRefinement.Minimum
open Sector Spin
variable {a b c D T x y i r M : ℤ} {n : ℕ} {f : Spin}

theorem test.good (h : test n f) : Good n := by
  obtain ⟨hm,hw,r,⟨d,hd⟩,ha,he⟩ := h
  obtain ⟨x,y,hx⟩ := (test_result hm hw).witness
  rw [he] at hx
  unfold form at hx
  apply Avoid.pureTest.good
  have hp : Prime (2:ℤ) := by norm_num
  rcases hp.dvd_mul.mp (show (2:ℤ) ∣ r*d from ⟨_,hd.symm⟩) with ⟨M,hM⟩|⟨k,hk⟩
  · have h₁ : M ∣ pivot f := ⟨d,by rw [hM,mul_assoc] at hd;exact mul_left_cancel₀ hp.ne_zero hd⟩
    refine ⟨f,M,x,y,h₁,hm,hw,inherit_allowed ha ⟨4,by rw [hM]; ring⟩,?_⟩
    rw [hx,hM];ring
  have h₁ : r ∣ pivot f := by
    rw [hk,mul_left_comm] at hd
    exact ⟨k,mul_left_cancel₀ hp.ne_zero hd⟩
  exact ⟨f,r,2*x,2*y,h₁,hm,hw,ha,by linear_combination 4*hx⟩

theorem iff_test (hs : Squarefree n) (hn : 1<n) :
    Good n ↔ ∃ f, test n f := by
  refine ⟨?_,fun ⟨_,h⟩ => h.good⟩
  intro h
  exact of_pure hs (by omega) ((Avoid.all_iff hn hs).mp h)

end FourSquareRefinement.Minimum
