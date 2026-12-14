import Square
open OMA.S_oeis_a261310 Finset
namespace ZeroSpacing.Fine

def level (V d : ℕ) (f : ℕ → ℕ) (S : Finset ℕ) :=
  S.filter fun i => 20^d*V ≤ 21^d*f i

def clip (V d : ℕ) (f : ℕ → ℕ) (S : Finset ℕ) :=
  ∑ i ∈ S, min (20^d*V) (21^d*f i)

theorem clip_step (V d : ℕ) (f : ℕ → ℕ) (S : Finset ℕ) :
    21*clip V d f S ≤ clip V (d+1) f S + (level V (d+1) f S).card * (20^d*V) := by
  have hs : (level V (d+1) f S).card * (20^d*V) =
      ∑ i ∈ S, if 20^(d+1)*V ≤ 21^(d+1)*f i then (20^d*V) else 0 := by
    rw [← sum_filter,sum_const,smul_eq_mul]; rfl
  rw [hs,clip,clip, mul_sum, ← sum_add_distrib]
  apply sum_le_sum
  intro i _
  rw [show 21^(d+1)*f i = 21*(21^d*f i) by ring, show 20^(d+1)*V = 20*(20^d*V) by ring]
  split <;> omega

def ceiling (a t : ℕ) := (t*(t+a)+965)/966

def poly (a t : ℕ) := t^2+(42+a)*t+21*(41+a)+966

def estimate (a : ℕ) : ℕ → ℕ → ℕ
  | 0, t => poly a t
  | k+1, t => (20*estimate a k (t+1)+966*ceiling a (t+1)+20)/21

theorem estimate_middle : estimate 65 60 0 = 2783 := by decide +kernel
theorem estimate_root : estimate 42 60 0 = 2342 := by decide +kernel

variable {V a d : ℕ} {f : ℕ → ℕ} {S : Finset ℕ}
theorem clip_down {t A B : ℕ} (hh : (level V (d+(t+1)) f S).card ≤ ceiling a (t+1))
    (hi : 966*clip V (d+(t+1)) f S ≤ B*(20^(d+(t+1))*V))
    (ha : 20*B+966*ceiling a (t+1) ≤ 21*A) :
    966*clip V (d+t) f S ≤ A*(20^(d+t)*V) := by
  have hs := clip_step V (d+t) f S
  rw [Nat.add_assoc] at hs
  have he := Nat.mul_le_mul_right (20^(d+t)*V) hh
  have hv := Nat.mul_le_mul_right (20^(d+t)*V) ha
  rw [← Nat.add_assoc,pow_succ,Nat.add_assoc d t 1] at hi
  linarith only [hs,hi,he,hv]

theorem clip_poly (h : ∀ t, (level V (d+t) f S).card ≤ ceiling a t)
    (t : ℕ) : 966*clip V (d+t) f S ≤ poly a t*(20^(d+t)*V) := by
  suffices ∀ k t : ℕ, 966*S.card ≤ k+t →
      966*clip V (d+t) f S ≤ poly a t*(20^(d+t)*V) from
    this (966*S.card) t (by omega)
  intro k
  induction k with
  | zero =>
    intro t ht
    have hv : clip V (d+t) f S ≤ S.card*(20^(d+t)*V) := by
      simpa [clip] using (sum_le_sum (s:=S) (fun i _ => min_le_left (20^(d+t)*V) (21^(d+t)*f i)))
    calc
      _ ≤ 966 * (S.card * (20^(d+t)*V)) := by omega
      _ = 966*S.card*(20^(d+t)*V) := by ring
      _ ≤ _ := Nat.mul_le_mul_right _ (by unfold poly; nlinarith)
  | succ k ih =>
    intro t ht
    apply clip_down (h (t+1)) (ih (t+1) (by omega))
    have hm : 966*ceiling a (t+1) ≤ (t+1)*(t+1+a)+965 := by unfold ceiling; omega
    unfold poly
    linarith only [hm]

theorem clip_estimate (h : ∀ t, (level V (d+t) f S).card ≤ ceiling a t)
    (k t : ℕ) : 966*clip V (d+t) f S ≤ estimate a k t*(20^(d+t)*V) := by
  induction k generalizing t with
  | zero => exact clip_poly h t
  | succ k ih =>
    apply clip_down (h (t+1)) (ih (t+1))
    rw [estimate]
    omega

theorem pivot_count (hs : estimate a 60 0 * (20^d*V) < 966*21^d * ∑ i ∈ S, f i) :
    ∃ t k : ℕ, (level V (d+t) f S).card = k+1 ∧ t*(t+a) ≤ 966*k := by
  by_contra! hh
  have hc (t : ℕ) : (level V (d+t) f S).card ≤ ceiling a t := by
    cases he : (level V (d+t) f S).card with
    | zero => omega
    | succ k =>
      have hv := hh t k he
      unfold ceiling
      omega
  have hl := clip_estimate hc 60 0
  have he : clip V d f S = 21^d * ∑ i ∈ S, f i := by
    rw [clip,mul_sum]
    apply sum_congr rfl
    intro i hi
    apply min_eq_right
    by_contra! hv
    have hp : 0 < (level V (d+0) f S).card :=
      card_pos.mpr ⟨i,mem_filter.mpr ⟨hi,hv.le⟩⟩
    have := hc 0
    unfold ceiling at this
    omega
  rw [Nat.add_zero,he,← mul_assoc] at hl
  exact not_lt_of_ge hl hs

end ZeroSpacing.Fine
