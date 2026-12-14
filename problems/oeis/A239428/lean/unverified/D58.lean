import D57
namespace A239428.Spectrum
open Finset Filter Moment
open Triple (base base_pos)
open Real (log)
open scoped Classical ComplexConjugate
noncomputable section
variable {P : ℕ} [NeZero P] {A : Finset ℕ} {N Y K v r : ℕ}


open Metric ZMod

theorem phase_coloring {ρ : ℝ} (hr : 0 < ρ) (R : ℕ) :
    ∃ J : ℕ, ∀ (P : ℕ) [NeZero P] (T : Finset (ZMod P)), T.card ≤ R →
      ∃ f : ℕ → Fin J, ∀ x y : ℕ, f x = f y →
        ∀ z ∈ T, dist (stdAddChar (z*(y:ZMod P))) (stdAddChar (z*(x:ZMod P))) ≤ ρ := by
  obtain ⟨S,_,hs,h⟩ := (isCompact_closedBall (0:ℂ) 1).finite_cover_balls (half_pos hr)
  let U := hs.toFinset
  have hx (w : {z:ℂ // ‖z‖ = 1}) : ∃ i : U, dist w.val i.val < ρ/2 := by
    obtain ⟨z,hz⟩ := Set.mem_iUnion.mp (h (show w.val ∈ closedBall (0:ℂ) 1 by
      simp [mem_closedBall,w.property]))
    obtain ⟨hz,hd⟩ := Set.mem_iUnion.mp hz
    exact ⟨⟨z,hs.mem_toFinset.mpr hz⟩,mem_ball.mp hd⟩
  choose c hc using hx
  refine ⟨(U.card+1)^R,?_⟩
  intro P _ T hT
  let code := fun (x:ℕ) (z:T) => c ⟨stdAddChar (z.val*(x:ZMod P)),AddChar.norm_apply ..⟩
  have hn : Fintype.card (↥T → ↥U) ≤ (U.card+1)^R := by
    rw [Fintype.card_fun,Fintype.card_coe,Fintype.card_coe]
    exact (Nat.pow_le_pow_left (Nat.le_succ _) _).trans (Nat.pow_le_pow_right (by omega) hT)
  let e := (Fintype.equivFin (↥T → ↥U)).toEmbedding.trans (Fin.castLEEmb hn)
  refine ⟨fun x => e (code x),?_⟩
  intro x y hxy z hz
  have he := congrFun (e.injective hxy) (⟨z,hz⟩ : T)
  have hd (a : ℕ) : dist (stdAddChar (z*(a:ZMod P))) (code a ⟨z,hz⟩).val < ρ/2 :=
    hc ⟨_,AddChar.norm_apply ..⟩
  apply (dist_triangle_right _ _ (code x ⟨z,hz⟩).val).trans
  have hy := hd y
  rw [← he] at hy
  linarith [hd x]

end

end A239428.Spectrum
