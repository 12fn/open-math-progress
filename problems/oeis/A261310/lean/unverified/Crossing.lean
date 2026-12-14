import SpanProduct
open OMA.S_oeis_a261310 Finset
namespace ZeroSpacing

structure CrossesAt (b n p q j : ℕ) : Prop where
  jump : j ∈ events b n
  before : p * X (prevJump b n j) ≤ q * a (prevJump b n j + 1)
  after : q * a (j+1) < p * X j

namespace Cycle
variable {b n : ℕ} (h : Cycle b n)
include h

theorem previous_value {t : ℕ} (ht : b < t) (hn : t ≤ n) :
    a (prevJump b n t+1) + 1 = a t + gapTime b n t := by
  have he := (h.previous_candidate ht hn).2
  have := previousAt_bound (events b n) ht
  unfold C X prevJump at he
  unfold gapTime prevJump
  omega

theorem final_post (hc : ¬(X n).Prime) :
    a (prevJump b n n+1) < B b := by
  have hn : 1 < X n := by unfold X;omega
  have hp := (Nat.minFac_prime hn.ne').one_lt
  have he : C n = X n := by rw [C,h.stop,mul_zero,add_zero]
  have hq : (X n).minFac ≤ B b :=
    Nat.le_sqrt'.mpr ((Nat.minFac_sq_le_self (by omega) hc).trans
      (he ▸ h.candidate_cap h.lt le_rfl : X n ≤ 11*X b+10))
  have hv := h.gap_window h.lt le_rfl _ hp (by rw [he];exact Nat.minFac_dvd _)
  have := h.previous_value h.lt le_rfl
  rw [h.stop] at this
  omega


theorem cross_exists (hc : ¬(X n).Prime) {p q : ℕ} (hp : p ≤ q)
    (hq : q * B b < p * X b) : ∃ j, CrossesAt b n p q j := by
  let S := (events b n).filter (fun j => q * a (j+1) < p * X j)
  have hb : p * X b ≤ q * a (b+1) := by
    rw [reset h.pos h.start]
    exact Nat.mul_le_mul_right _ hp
  have hne : S.Nonempty := by
    let t := prevJump b n n
    have he : b ≤ t := (previousAt_bound (events b n) h.lt).1
    have hlt : q * a (t+1) < p * X t :=
      lt_of_le_of_lt (Nat.mul_le_mul_left _ (h.final_post hc).le)
        (lt_of_lt_of_le hq (Nat.mul_le_mul_left p (by unfold X;omega)))
    refine ⟨t,mem_filter.mpr ⟨?_,hlt⟩⟩
    rcases (h.previous_candidate h.lt le_rfl).1 with htb|ht
    · change t = b at htb
      rw [htb] at hlt
      exact (not_lt_of_ge hb hlt).elim
    · exact ht
  let j := S.min' hne
  obtain ⟨hj,hlt⟩ := mem_filter.mp (S.min'_mem hne)
  refine ⟨j,hj,?_,hlt⟩
  obtain ⟨⟨hl,hr⟩,_⟩ := mem_events.mp hj
  rcases (h.previous_candidate hl hr.le).1 with htb|ht
  · rw [htb]; exact hb
  · by_contra! hh
    have he : prevJump b n j ∈ S := mem_filter.mpr ⟨ht,hh⟩
    exact (not_le_of_gt (previousAt_bound (events b n) hl).2) (S.min'_le _ he)


theorem crossing_data {p q j : ℕ} (hj : CrossesAt b n p q j) :
    q * postNum j < p * denom j ∧
    p * denom j * g j + q ≤ q * (postNum j + 1) * g j + (q+10*p) * gapTime b n j := by
  obtain ⟨⟨hl,hr⟩,_⟩ := mem_events.mp hj.jump
  constructor
  · have ha := hj.after
    rw [h.post_eq hl.le hr,denom_eq j,← mul_assoc,← mul_assoc] at ha
    exact Nat.lt_of_mul_lt_mul_right ha
  · have hx : X j = X (prevJump b n j) + 10 * gapTime b n j := by
      have := previousAt_bound (events b n) hl
      unfold X prevJump gapTime; omega
    rw [mul_assoc,←denom_eq,mul_assoc q,←h.pre_eq hl hr]
    have hv := h.previous_value hl hr.le
    linarith only [hj.before,congrArg (q * ·) hv,congrArg (p * ·) hx]

theorem wait_minFac {j : ℕ} (hj : j ∈ events b n) : gapTime b n j ≤ (g j).minFac := by
  obtain ⟨⟨hl,hr⟩,hg⟩ := mem_events.mp hj
  have hw := h.gap_window hl hr.le _ (Nat.minFac_prime hg.ne').one_lt
    ((Nat.minFac_dvd _).trans (jump_coords.mp (dvd_refl (g j))).2)
  omega


theorem prime_or_small {j A : ℕ} (hj : j ∈ events b n)
    (ha : g j < A * gapTime b n j) : (g j).Prime ∨ g j < A^2 := by
  by_cases hp : (g j).Prime
  · exact .inl hp
  have hg := (mem_events.mp hj).2
  have hs := Nat.minFac_sq_le_self (by omega : 0 < g j) hp
  have hu := h.wait_minFac hj
  have hv := Nat.mul_self_le_mul_self hu
  have hd : gapTime b n j < A := by
    by_contra! hle
    have := Nat.mul_le_mul_right (gapTime b n j) hle
    rw [sq] at hs
    omega
  exact .inr (ha.trans_le (by rw [sq];exact Nat.mul_le_mul_left _ hd.le))

theorem crossing_run {p q j : ℕ} (hj : CrossesAt b n p q j) (hq : 0 < q)
    (hr : q * (postNum j+1) < p * denom j) :
    let u := p * denom j - q * (postNum j+1)
    u * g j + q ≤ (q+10*p) * gapTime b n j ∧ u < q+10*p ∧
    g j < (q+10*p) * gapTime b n j ∧ ((g j).Prime ∨ g j < (q+10*p)^2) := by
  intro u
  have hu : 0 < u := Nat.sub_pos_of_lt hr
  have he : u * g j + q ≤ (q+10*p) * gapTime b n j := by
    have := (h.crossing_data hj).2
    have := Nat.mul_le_mul_right (g j) hr.le
    unfold u;rw [Nat.sub_mul]
    omega
  have ha : g j < (q+10*p) * gapTime b n j := by
    have := Nat.le_mul_of_pos_left (g j) hu
    omega
  refine ⟨he,?_,ha,h.prime_or_small hj.jump ha⟩
  have := Nat.mul_le_mul_left (q+10*p) (h.gap_control hj.jump).1
  exact Nat.lt_of_mul_lt_mul_right (by omega : u * g j < (q+10*p) * g j)

end Cycle
end ZeroSpacing
