import AtLevel
open OMA.S_oeis_a261310 Finset
namespace ZeroSpacing
variable {b n i j s t u v q r d e : ℕ}

namespace Cycle
variable (h : Cycle b n)
include h

theorem lifting_more (hp : (X b).Prime) (w : LiftStep b n i j)
    (hi : i ∈ events b n) (he : jumpLevel i=6*X b) :
    j=i+g j ∧ jumpLevel j=6*X b+5 ∧ g j ∣ 12*(i-b)-1 ∧ (g j).Prime := by
  have hv := (h.shift_step w.jump w.prev).2.1
  have hs := w.stays
  have hf : shortfall b n j=0 := by
    by_contra! hn
    have hg := h.level_three hp w.jump (by omega)
    have hg' := h.level_three hp hi he
    obtain ⟨⟨hl,hn⟩,_⟩ := mem_events.mp w.jump
    have hc := (h.previous_candidate hl hn.le).2
    rw [w.prev] at hc
    have := h.neighbors_coprime hi hc
    rw [hg,hg'] at this
    exact absurd this (by decide)
  have ht : gapTime b n j=j-i := by change j-prevJump b n j=_;rw [w.prev]
  have ha := short_add h w.jump
  have hg := (mem_events.mp w.jump).2
  have hm := h.wait_minFac w.jump
  have hh := Nat.minFac_le (g_positive j)
  have hprime := Nat.minFac_prime hg.ne'
  have hp' : (g j).minFac=g j := by omega
  obtain ⟨⟨hl,hn⟩,_⟩ := mem_events.mp hi
  have hd := (h.shift_scale hl.le hn).1
  have he' := (h.shift_scale hl.le hn).2
  have hu : postShift i=12*(i-b) := by omega
  have hx := h.shift_divisor w.jump w.prev
  rw [hu,hf,mul_zero,add_zero] at hx
  exact ⟨by omega,by omega,(Nat.modEq_iff_dvd' (by omega)).mp hx.symm,
    hp' ▸ hprime⟩

theorem lift_known (hp : (X b).Prime) (w : LiftStep b n i j)
    (hi : i ∈ events b n) (he : jumpLevel i=6*X b) (ht : i=b+t)
    (hq : q.Prime) (hd : 12*t-1 ∣ q*10) :
    j=b+(t+q) ∧ g j=q ∧ jumpLevel j=6*X b+5 := by
  obtain ⟨ha,hb,hc,hp'⟩ := h.lifting_more hp w hi he
  rw [ht,Nat.add_sub_cancel_left] at hc
  have hg := (size_clean j).dvd_of_dvd_mul_right (hc.trans hd)
  have := ((Nat.dvd_prime hq).mp hg).resolve_left hp'.ne_one
  exact ⟨by omega,this,hb⟩


theorem lift_back (w : LiftStep b n i j) (hi : i ∈ events b n)
    (he : jumpLevel i=6*X b+5) (ht : i=b+t) (ht' : t%3=1) (hp : X b%3=1) :
    j=b+(t+1) ∧ g j=3 ∧ jumpLevel j=6*X b := by
  obtain ⟨⟨hl,hn⟩,_⟩ := mem_events.mp hi
  obtain ⟨⟨hl',hn'⟩,hg⟩ := mem_events.mp w.jump
  have hx := h.past_shift hl.le hn ht (u:=1) he
  obtain ⟨_,ha,hb⟩ := h.shift_step w.jump w.prev
  have h3 : 3 ∣ C j := by unfold X at hb hp;omega
  have := h.gap_window hl' hn'.le _ (by decide : 1<3) h3
  have hh := w.stays
  have hva := short_add h w.jump
  have := rate_shape hg (size_clean j)
  have hg' : g j=3 := by omega
  have hdx := size_X j
  rw [hg'] at hdx
  have hh' := gapPos w.jump
  have hu : gapTime b n j=j-i := by change j-prevJump b n j=_;rw [w.prev]
  have hj : j=b+(t+1) := by unfold X at hp hdx;omega
  exact ⟨hj,hg',by omega⟩

end Cycle
end ZeroSpacing

