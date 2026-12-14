import Slots
open OMA.S_oeis_a261310 Finset
namespace ZeroSpacing

def clip (V d : ℕ) (f : ℕ → ℕ) (S : Finset ℕ) :=
  ∑ i ∈ S, min V (2^d*f i)

theorem clip_step (V d : ℕ) (f : ℕ → ℕ) (S : Finset ℕ) :
    2*clip V d f S ≤ clip V (d+1) f S + (level 2 V (d+1) f S).card * V := by
  have hs : (level 2 V (d+1) f S).card * V =
      ∑ i ∈ S, if V ≤ 2^(d+1)*f i then V else 0 := by
    rw [← sum_filter,sum_const,smul_eq_mul]; rfl
  rw [hs,clip,clip, mul_sum, ← sum_add_distrib]
  apply sum_le_sum
  intro i _
  rw [show 2^(d+1)*f i = 2*(2^d*f i) by ring]
  split <;> omega

theorem clip_limit {V d : ℕ} {f : ℕ → ℕ} {S : Finset ℕ}
    (hc : ∀ t, 4*(level 2 V (d+t) f S).card ≤ t^2 + 3*t + 2)
    (t : ℕ) : 4*clip V (d+t) f S ≤ (t^2+7*t+14)*V := by
  suffices ∀ k t : ℕ, 4*S.card ≤ k+t → 4*clip V (d+t) f S ≤ (t^2+7*t+14)*V from
    this (4*S.card) t (by omega)
  intro k
  induction k with
  | zero =>
    intro t ht
    have hv : clip V (d+t) f S ≤ S.card*V := by
      simpa [clip] using (sum_le_sum (s:=S) (fun i _ => min_le_left V (2^(d+t)*f i)))
    calc
      _ ≤ 4 * (S.card * V) := by omega
      _ = 4*S.card*V := by ring
      _ ≤ _ := Nat.mul_le_mul_right V (by omega)
  | succ k ih =>
    intro t ht
    have hh := ih (t+1) (by omega)
    have hl := clip_step V (d+t) f S
    rw [Nat.add_assoc] at hl
    have hv := Nat.mul_le_mul_right V (hc (t+1))
    rw [mul_assoc 4] at hv
    have he : ((t+1)^2+7*(t+1)+14)*V + ((t+1)^2+3*(t+1)+2)*V =
        2*((t^2+7*t+14)*V) := by ring
    omega

theorem pivot_count {P d : ℕ} {f : ℕ → ℕ} {S : Finset ℕ}
    (hs : 14*P < 2^d * ∑ i ∈ S, f i) :
    ∃ t k : ℕ, (level 2 (4*P) (d+t) f S).card = k+1 ∧ t*(t+3) ≤ 4*k := by
  by_contra! hh
  have hc (t : ℕ) : 4*(level 2 (4*P) (d+t) f S).card ≤ t^2+3*t+2 := by
    cases he : (level 2 (4*P) (d+t) f S).card with
    | zero => omega
    | succ k =>
      have hv := hh t k he
      have hev : Even (t*(t+3)) := by
        rcases Nat.even_or_odd t with he|ho
        · exact he.mul_right _
        · exact Even.mul_left (ho.add_odd (by decide : Odd 3)) _
      obtain ⟨u,hu⟩ := hev
      rw [show t^2+3*t=t*(t+3) by ring]
      omega
  have hl := clip_limit hc 0
  have he : clip (4*P) d f S = 2^d * ∑ i ∈ S, f i := by
    rw [clip,mul_sum]
    apply sum_congr rfl
    intro i hi
    apply min_eq_right
    by_contra! hv
    have hp : 0 < (level 2 (4*P) (d+0) f S).card :=
      card_pos.mpr ⟨i,mem_filter.mpr ⟨hi,hv.le⟩⟩
    have := hc 0
    omega
  rw [Nat.add_zero,he] at hl
  omega

end ZeroSpacing


