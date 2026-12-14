import D16
namespace A239428.Runs
open Finset Ramp OMA.S_oeis_a239428
open scoped Classical

noncomputable def corners (n t : ℕ) := ∑ x ∈ tails n, spike (back x + back (n-x)) 2 t
noncomputable def turns (n t : ℕ) := ∑ x ∈ ordered n, edgeHit n t x

theorem decomposition (n t : ℕ) :
    bend (residual n) t = corners n t - 2*turns n t := by
  rw [bend_sum]
  rw [sum_congr rfl (fun x hx => pieces hx t)]
  simp only [sum_sub_distrib,sum_add_distrib,reflect]
  have he := cancel n t
  rw [predSet,succSet,sum_filter,sum_filter] at he
  rw [he,corners,tails,sum_filter,turns]
  ring

theorem turns_nonneg (n t : ℕ) : 0 ≤ turns n t := by
  apply sum_nonneg
  intro x hx
  unfold edgeHit
  split
  · exact spike_nonneg ..
  · exact le_rfl

theorem positive {n t : ℕ} (h : 0 < bend (residual n) t) :
    ∃ x ∈ tails n, back x + back (n-x) = t+2 := by
  rw [decomposition] at h
  by_contra! he
  have hz : corners n t = 0 := sum_eq_zero fun x hx => if_neg (Ne.symm (he x hx))
  have := turns_nonneg n t
  omega

theorem unique_positive {n r s : ℕ} (ha : a n ≤ 1)
    (hr : 0 < bend (residual n) r) (hs : 0 < bend (residual n) s) : r = s := by
  obtain ⟨x,hx,h₁⟩ := positive hr
  obtain ⟨y,hy,h₂⟩ := positive hs
  rcases collapse ha (mem_filter.mp hx).1 (mem_filter.mp hy).1 with h|h
  · subst y
    omega
  · rw [show n-x=y by omega] at h₁
    rw [show n-y=x by omega] at h₂
    omega

end A239428.Runs
