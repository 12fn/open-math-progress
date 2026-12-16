import D108
namespace A239428.Runs
open Finset Ramp OMA.S_oeis_a239428
open scoped Classical

theorem tent_symm (l r d : ℕ) : tent l r d = tent r l d := by unfold tent; omega

theorem last_profile {n x : ℕ} (hx : x ∈ ordered n) (hl : x+1 ∉ ordered n) (d : ℕ) :
    profile n x d = (tent (back x) (back (n-x)) d : ℤ) := by
  by_cases he : endsAt x
  · rw [profile,choices_end he]
  have hp := back_pos (mem_ordered.mp hx).2
  have hh : back (n-x) = 1 := by
    by_contra hh
    exact hl ((next_iff hx).mpr ⟨he,by omega⟩)
  rw [profile,choices_inner he (mem_ordered.mp hx).2,hh]
  unfold tent
  split <;> omega

theorem pair_set {n x y : ℕ} (ha : a n ≤ 1) (he : x+y=n)
    (hx : (intervalCount x).Prime) (hy : (intervalCount y).Prime) :
    ordered n = {x,y} := by
  have h₁ : x ∈ ordered n := mem_ordered.mpr ⟨hx,by rwa [show n-x=y by omega]⟩
  have h₂ : y ∈ ordered n := mem_ordered.mpr ⟨hy,by rwa [show n-y=x by omega]⟩
  ext k
  simp only [mem_insert,mem_singleton]
  constructor
  · intro h
    have := collapse ha h h₁
    omega
  rintro (rfl|rfl) <;> assumption

theorem at_diagonal {n x : ℕ} (ha : a n ≤ 1) (he : x+x=n) (hx : (intervalCount x).Prime)
    (d : ℕ) : residual n d = (tent (back x) (back x) d : ℤ) := by
  have hh : ordered n = {x} := by simpa using pair_set ha he hx hx
  have h : x ∈ ordered n := by simp [hh]
  rw [residual_sum,hh,sum_singleton,last_profile h (by simp [hh]),show n-x=x by omega]

theorem apart {n x y : ℕ} (ha : a n ≤ 1) (he : x+y=n)
    (hx : (intervalCount x).Prime) (hy : (intervalCount y).Prime)
    (hl : x+1 < y) (d : ℕ) :
    residual n d = 2*(tent (back x) (back y) d : ℤ) := by
  have hh := pair_set ha he hx hy
  have h₁ : x ∈ ordered n := by simp [hh]
  have h₂ : y ∈ ordered n := by simp [hh]
  have h₃ : x+1 ∉ ordered n := by simp [hh]; omega
  have h₄ : y+1 ∉ ordered n := by simp [hh]; omega
  rw [residual_sum,hh,sum_pair (by omega : x ≠ y),last_profile h₁ h₃,last_profile h₂ h₄,
    show n-x=y by omega,show n-y=x by omega,tent_symm (back y),two_mul]

end A239428.Runs
