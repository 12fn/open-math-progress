import WtActual

namespace A262954.LogMean
open Finset Sift DivSum Real
open scoped Classical
noncomputable section
variable {c n M R T U d a i b L H A X W q V k j m s h p r e Y Z g D x y P Q : ℕ}
variable {t u v : ℝ}

variable {f f₁ f₂ f₃ : AF}
open SplitSieve (point)
open OMA.S_oeis_a262954 (P)
variable {S : Finset ℕ}

def emptyLine (n b L : ℕ) := ∀ i<L, ¬∃ y, OMA.S_oeis_a262954.P n (point n (b+i)) y

theorem empty_half (hf : ¬GoalAt n) (L : ℕ) :
    emptyLine n 0 L ∨ emptyLine n L L := by
  by_cases h : emptyLine n 0 L
  · exact .inl h
  unfold emptyLine at h
  push Not at h
  obtain ⟨i,hi,y,hy⟩ := h
  right
  rintro j hj ⟨z,hz⟩
  exact hf (ofTwo hy hz (.inl (by unfold point;omega)))

theorem empty_score (hf : ¬GoalAt n) (hn : (2*H)^4≤n) (hh : b+L≤H)
    (he : emptyLine n b L) (hi : i<L) (X : ℕ) :
    score n X (res n (point n (b+i))) = 0 := by
  have hu : b+i<H := by omega
  have hs := MainWeight.miss_zero hf hn hu (he i hi)
  let m := res n (point n (b+i))
  have hm : m+8*point n (b+i)^4=8*n+1 := by
    have hx : point n (b+i)^4<n := (phase_spec hn hu).1
    unfold m res;omega
  have h₀ : m%8=1 := by unfold m res;omega
  change score n X m=0
  by_cases hc : clear n m
  · change sigma 1 m=0 at hs
    rw [hc.score_eq h₀,hs,Int.cast_zero,zero_mul]
  unfold clear at hc
  push Not at hc
  obtain ⟨p,hp,hd,ha⟩ := hc
  exact score_zero hp ha (common_square hp ha hd hm) (by omega) X

def hits (n d b L : ℕ) :=
    (range L).filter fun i => point n (b+i)%d ∈ blocked n d

theorem score_hits (hn : (2*H)^4≤n) (hh : b+L≤H) (hx : 8*n+1≤X) :
    ∑ i∈range L,score n X (res n (point n (b+i))) =
    ∑ d∈Icc 1 X,(hits n d b L).card * (weight n d*kernel X d) := by
  have he (i) (hi : i∈range L) :
      (res n (point n (b+i))).divisors =
      (Icc 1 X).filter (fun d => point n (b+i)%d ∈ blocked n d) := by
    have hu : b+i<H := by have := mem_range.mp hi;omega
    have ht : point n (b+i)^4<n := (phase_spec hn hu).1
    have hm : 0<res n (point n (b+i)) := by unfold res;omega
    have hl : res n (point n (b+i))≤X := by unfold res;omega
    ext d
    rw [Nat.mem_divisors,mem_filter,mem_Icc]
    by_cases hd : 0<d
    · rw [Straight.block_iff hd ht]
      exact ⟨fun h => ⟨⟨hd,(Nat.le_of_dvd hm h.1).trans hl⟩,h.1⟩,fun h => ⟨h.2,hm.ne'⟩⟩
    exact ⟨fun h => (hd (Nat.pos_of_dvd_of_pos h.1 hm)).elim,fun h => (hd h.1.1).elim⟩
  unfold score
  have eq (i) (hi : i∈range L) := congrArg (fun s : Finset ℕ => ∑ d∈s, weight n d*kernel X d) (he i hi)
  rw [sum_congr rfl eq]
  simp only [sum_filter]
  rw [sum_comm]
  apply sum_congr rfl
  intro d hd
  rw [← sum_filter,sum_const,nsmul_eq_mul]
  rfl

end
end A262954.LogMean

