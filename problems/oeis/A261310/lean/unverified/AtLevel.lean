import ShortBranch
open OMA.S_oeis_a261310 Finset
namespace ZeroSpacing
variable {b n i j s t u v w q r d e : ℕ}

structure LiftStep (b n i j : ℕ) : Prop where
  jump : j ∈ events b n
  prev : prevJump b n j=i
  stays : 6*X b ≤ jumpLevel j

namespace Cycle
variable (h : Cycle b n)
include h

theorem below_reset (hj : j ∈ events b n) : g j < X b := by
  obtain ⟨⟨hl,hn⟩,hg⟩ := mem_events.mp hj
  have := h.advance hl hn
  have := h.decrease (i:=b+1) (by omega) hl hn.le
  have := reset h.pos h.start
  by_contra! hh
  have he : j=b+1 := by omega
  have hb : g j = X b := by omega
  have hd := size_X j
  rw [hb,he] at hd
  have ht := Nat.dvd_sub hd (dvd_refl (X b))
  rw [show X (b+1)-X b=10 by unfold X;omega] at ht
  have := (x_coprime b).eq_one_of_dvd ht
  omega

theorem level_three (hp : (X b).Prime) (hj : j ∈ events b n)
    (he : jumpLevel j=6*X b) : g j=3 := by
  have hv := (h.level_at_jump hj).2
  rw [he] at hv
  have hq := h.below_reset hj
  have hc := hp.coprime_iff_not_dvd.mpr (fun hd : X b ∣ g j =>
    hq.not_ge (Nat.le_of_dvd (g_positive j) hd))
  have hd : g j ∣ 6 := hc.symm.dvd_of_dvd_mul_right hv
  have hx := Nat.le_of_dvd (by decide : 0<6) hd
  have := rate_shape (mem_events.mp hj).2 (size_clean j)
  omega

theorem past_shift (hi : b ≤ i) (hn : i < n)
    (ht : i=b+t) (he : jumpLevel i=6*X b+5*u) :
    postShift i+u=12*t := by
  obtain ⟨ha,hb⟩ := h.shift_scale hi hn
  omega

theorem lifting_start (w : LiftStep b n b j) :
    j=b+2 ∧ g j=3 ∧ jumpLevel j=6*X b ∧ X b%3=1 := by
  have hf : jumpLevel b=6*X b := by rw [jumpLevel,reset h.pos h.start];omega
  have hv := (h.shift_step w.jump w.prev).2.1
  have hs := w.stays
  have hh := h.shift_divisor w.jump w.prev
  rw [postShift,reset h.pos h.start, Nat.sub_self] at hh
  have h1 := (Nat.modEq_iff_dvd' (Nat.zero_le _)).mp hh
  rw [Nat.sub_zero] at h1
  have := Nat.le_of_dvd (show 0 < 1+11*shortfall b n j by omega) h1
  have h2 := (mem_events.mp w.jump).2
  have h3 : shortfall b n j=1 := by omega
  rw [h3] at h1
  have h4 : g j ∣ 3 := by
    have hco := (size_clean j).pow_right 2
    have hd : g j ∣ 3*10^2 := h1.trans (by decide)
    exact hco.dvd_of_dvd_mul_right hd
  have hg : g j=3 := ((Nat.dvd_prime (by decide : Nat.Prime 3)).mp h4).resolve_left h2.ne'
  have ha := short_add h w.jump
  have hx := size_X j
  have ht : gapTime b n j=j-b := by change j-prevJump b n j=_;rw [w.prev]
  rw [hg] at hx
  unfold X at *
  omega

end Cycle
end ZeroSpacing

