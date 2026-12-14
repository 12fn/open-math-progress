import LossLink
open OMA.S_oeis_a261310 Finset
namespace ZeroSpacing
variable {b n i j s t u v q r d e : ℕ}

variable {k f : ℕ}

structure Nearest (b n i j k : ℕ) : Prop where
  mid : j ∈ events b n
  last : k ∈ events b n
  first : prevJump b n j = i
  later : prevJump b n k = j

namespace Nearest
variable (w : Nearest b n i j k)
include w

theorem indices : b ≤ i ∧ i < j ∧ j < k ∧ k < n := by
  have h1 : b≤prevJump b n j ∧ prevJump b n j < j :=
    previousAt_bound _ (mem_events.mp w.mid).1.1
  have h2 : prevJump b n k < k := (previousAt_bound _ (mem_events.mp w.last).1.1).2
  rw [w.first] at h1
  rw [w.later] at h2
  exact ⟨h1.1,h1.2,h2,(mem_events.mp w.last).1.2⟩

theorem times : gapTime b n j=j-i ∧ gapTime b n k=k-j := by
  change j-prevJump b n j=j-i ∧ k-prevJump b n k=k-j
  rw [w.first,w.later];simp

theorem intermediate (h : Cycle b n) : drift (i+1) k=g j-1 := by
  obtain ⟨hl,hm,ht,hn⟩ := w.indices
  have h₁ := (h.previous_candidate (mem_events.mp w.mid).1.1 (by omega)).2
  have h₂ := (h.previous_candidate (mem_events.mp w.last).1.1 hn.le).2
  rw [w.first] at h₁
  rw [w.later] at h₂
  have h₃ := h.shift_single (mem_events.mp w.mid).1.1 (by omega)
  have := h.shift_candidate (i:=i+1) (by omega) (show i+1≤k by omega) hn.le
  omega

theorem aligned (h : Cycle b n) :
    heightAfter i*(j-i)=denom i+detGap i j*g j ∧
    heightAfter i*(k-i)+denom i*(g j-1)=denom i+detGap i k*g k := by
  obtain ⟨hl,hm,ht,hn⟩ := w.indices
  have h₁ := (h.neighbor_equations w.mid).2.1
  rw [w.first,w.times.1] at h₁
  have h₂ := (h.gap_equations hl (hm.trans ht) hn).2.1
  rw [w.intermediate h] at h₂
  exact ⟨h₁,h₂⟩

theorem change_loss (h : Cycle b n) (he : j-i+e=g j) (hf : k-j+f=g k) :
    detGap i k*g k+10*postNum i*g j+heightAfter i*f =
    heightAfter i*g k+2*detGap i j*g j+heightAfter i*e := by
  obtain ⟨h₁,h₂⟩ := w.aligned h
  obtain ⟨hl,hm,ht,hn⟩ := w.indices
  have hg := (mem_events.mp w.mid).2
  have hp := congrArg (heightAfter i * ·) (show k-i+f+e=g j+g k by omega)
  have hq := congrArg (heightAfter i * ·) he
  have hr := congrArg (denom i * ·) (show g j-1+1=g j by omega)
  have hs := congrArg (· * g j) (show heightAfter i=denom i+10*postNum i by rfl)
  linarith only [h₁,h₂,hp,hq,hr,hs]

end Nearest
end ZeroSpacing


