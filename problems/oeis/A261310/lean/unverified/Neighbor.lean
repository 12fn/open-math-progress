import Coordinates
open OMA.S_oeis_a261310 Finset
namespace ZeroSpacing

def prevJump (b n t : ℕ) := previousAt (events b n) b t

namespace Cycle
variable {b n : ℕ} (h : Cycle b n)
include h

theorem previous_candidate {t : ℕ} (ht : b < t) (hn : t ≤ n) :
    (prevJump b n t = b ∨ prevJump b n t ∈ events b n) ∧
    C (prevJump b n t+1) = C t := by
  unfold prevJump
  induction t,ht using Nat.le_induction with
  | base => rw [previousAt_base _ le_rfl];exact ⟨.inl rfl,rfl⟩
  | succ t ht ih =>
    rw [previousAt.eq_2]
    split
    · rename_i he
      exact ⟨.inr he.2.1,rfl⟩
    · rename_i he
      have hg : g t=1 := by
        have := g_positive t
        by_contra! hne
        have hh : 1 < g t := by omega
        exact he ⟨ht,mem_events.mpr ⟨⟨ht,hn⟩,hh⟩,hh⟩
      specialize ih (by omega)
      have hc := h.shift_single ht hn
      rw [hg] at hc
      exact ⟨ih.1,ih.2.trans (by omega)⟩

theorem gap_equations {i j : ℕ} (hi : b ≤ i) (hij : i < j) (hn : j < n) :
    0 < detGap i j ∧
    heightAfter i * (j-i) + denom i * drift (i+1) j = denom i + detGap i j*g j ∧
    heightBefore j * (j-i) + denom j * drift (i+1) j = denom j + detGap i j*g i := by
  have hb : b < j := by omega
  have he := h.shift_candidate (by omega : b < i+1) hij hn.le
  have hv : postNum i*g i + 1 = (postNum j+1)*g j+(j-i)+drift (i+1) j := by
    rw [←h.post_eq hi (hij.trans hn),←h.pre_eq hb hn]
    unfold C X at he;omega
  have hx : denom i*g i+10*(j-i)=denom j*g j := by
    rw [←denom_eq,←denom_eq];unfold X;omega
  rw [heightBefore,heightAfter,heightAfter,show denom j+10*postNum j+10=denom j+10*(postNum j+1) by omega]
  exact chord_link (Nat.succ_pos _) (Nat.sub_pos_of_lt hij) hx hv

theorem neighbor_equations {j : ℕ} (hj : j ∈ events b n) :
    let i := prevJump b n j
    0 < detGap i j ∧
    heightAfter i * gapTime b n j = denom i + detGap i j*g j ∧
    heightBefore j * gapTime b n j = denom j + detGap i j*g i := by
  obtain ⟨⟨hl,hn⟩,_⟩ := mem_events.mp hj
  obtain ⟨hi,hij⟩ := previousAt_bound (events b n) hl
  have hv := h.gap_equations hi hij hn
  have hc := (h.previous_candidate hl hn.le).2
  have he := h.shift_candidate (by omega : b < previousAt (events b n) b j+1) hij hn.le
  unfold prevJump at hc
  have hz : drift (previousAt (events b n) b j + 1) j = 0 := by omega
  rw [hz,mul_zero,add_zero,mul_zero,add_zero] at hv
  exact hv


theorem first_ratio {j : ℕ} (hj : j ∈ events b n) (hb : prevJump b n j = b) :
    g j < 11 * gapTime b n j := by
  have hv := h.neighbor_equations hj
  dsimp only at hv
  rw [hb,h.start_coordinates.1,h.start_coordinates.2.2] at hv
  have := Nat.le_mul_of_pos_left (g j) hv.1
  omega

theorem high_det {j A : ℕ} (hj : j ∈ events b n) (ha : A*gapTime b n j ≤ g j) :
    detGap (prevJump b n j) j * A < heightAfter (prevJump b n j) := by
  have hv := (h.neighbor_equations hj).2.1
  have hh := Nat.mul_le_mul_left (detGap (prevJump b n j) j) ha
  have := denom_strict (prevJump b n j)
  apply Nat.lt_of_mul_lt_mul_right (a:=gapTime b n j)
  rw [mul_assoc,hv]
  omega

end Cycle

end ZeroSpacing
