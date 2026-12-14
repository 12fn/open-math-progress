import Double
open OMA.S_oeis_a261310

namespace ZeroSpacing


theorem sum_pow {t : ℕ} (ht : 0 < t) (x y : ℕ) : x^t+y^t ≤ (x+y)^t := by
  induction t, ht using Nat.le_induction with
  | base => simp
  | succ t ht ih =>
    rw [pow_succ, pow_succ, pow_succ]
    nlinarith only [Nat.mul_le_mul_right (x+y) ih, Nat.zero_le (x^t*y), Nat.zero_le (y^t*x)]

structure Block (W m Q S E : ℕ) : Prop where
  pos : 0 < Q
  le : Q ≤ W
  cover : W ≤ Q*S
  pay : 2*(Q+2)^(m-1)+1+m*S ≤ E

theorem Block.power {W m Q S E t : ℕ} (h : Block W m Q S E) (ht : 0 < t) :
    Block (W^t) m (Q^t) (S^t) (E^t) := by
  refine ⟨pow_pos h.pos _, Nat.pow_le_pow_left h.le _,
    by rw [← Nat.mul_pow]; exact Nat.pow_le_pow_left h.cover _, ?_⟩
  have h₂ := Nat.le_self_pow ht.ne' 2
  have hq := (Nat.add_le_add_left h₂ (Q^t)).trans (sum_pow ht Q 2)
  have hm := Nat.mul_le_mul h₂ (Nat.pow_le_pow_left hq (m-1))
  rw [← Nat.pow_mul, Nat.mul_comm t, Nat.pow_mul, ← Nat.mul_pow] at hm
  have hv := Nat.mul_le_mul_right (S^t) (Nat.le_self_pow ht.ne' m)
  rw [← Nat.mul_pow] at hv
  apply le_trans _ (Nat.pow_le_pow_left h.pay t)
  apply le_trans _ (sum_pow ht _ _)
  exact Nat.add_le_add ((Nat.add_le_add hm (by simp : 1 ≤ 1^t)).trans (sum_pow ht _ _)) hv

def price (E z : ℕ) : ℕ → ℕ
  | 0 => z
  | i+1 => 2*price E z i+E

theorem price_sum (E z i : ℕ) : price E z i + E = 2^i*(z+E) := by
  induction i with
  | zero => simp [price]
  | succ i ih => rw [price, pow_succ, mul_right_comm, ← ih]; omega


theorem Bounded.grow {b n W k z z' : ℕ} (h : Bounded b n W k z) (hz : z ≤ z') :
    Bounded b n W k z' :=
  fun i hi hin hg => (h i hi hin hg).trans (Nat.mul_le_mul_right _ hz)

theorem Block.iterate {b n W m Q S E k z : ℕ} (f : Block W m Q S E)
    (h : Cycle b n) (hw : W*cost b n ≤ X b) (c : Bounded b n W k z) (i : ℕ) :
    Bounded b n W (k+i*m) (price E z i) := by
  induction i with
  | zero => simpa [price] using c
  | succ i ih =>
    rw [Nat.succ_mul, ← Nat.add_assoc, price]
    exact h.heavy_group ih hw m Q S E f.pos f.le f.cover f.pay

def Scalable (W k z : ℕ) : Prop :=
  ∀ ⦃b n : ℕ⦄, Cycle b n → ∀ {t : ℕ}, 0 < t → W^t*cost b n ≤ X b →
    Bounded b n (W^t) (t*k) ((2*z)^t)

namespace Scalable
variable {W k z m Q S E : ℕ}

theorem start (W : ℕ) : Scalable W 0 1 := by
  intro b n h t ht hw
  rw [mul_zero]
  exact (h.start_group hw).grow (Nat.one_le_pow _ _ (by decide))

theorem next (c : Scalable W k z) (f : Block W m Q S E) :
    Scalable W (k+m) (2*z+E) := by
  intro b n h t ht hw
  rw [Nat.mul_add]
  apply ((f.power ht).iterate h hw (c h ht hw) t).grow
  rw [Nat.mul_pow 2 (2*z+E)]
  exact (Nat.le_add_right _ _).trans ((price_sum _ _ _).le.trans
    (Nat.mul_le_mul_left _ (sum_pow ht _ _)))

theorem steps (c : Scalable W k z) (f : Block W m Q S E) (i : ℕ) :
    Scalable W (k+i*m) (price E z i) := by
  induction i with
  | zero => simpa [price]
  | succ i ih =>
    rw [Nat.succ_mul, ← Nat.add_assoc, price]
    exact ih.next f

theorem finish (c : Scalable W k z) (hz : 2*z < W)
    {b n t : ℕ} (h : Cycle b n) (ht : 0 < t) (hw : W^t*cost b n ≤ X b) :
    t*k < G b n :=
  h.finish_group (c h ht hw) (Nat.pow_lt_pow_left hz ht.ne')

end Scalable


theorem Scalable.advance {W k z : ℕ} (c : Scalable W k z) (m i Q S : ℕ)
    (hq : 0 < Q) (hl : Q ≤ W) (hs : W ≤ Q*S) :
    Scalable W (k+i*m) (price (2*(Q+2)^(m-1)+1+m*S) z i) :=
  c.steps (show Block W m Q S _ from ⟨hq,hl,hs,le_rfl⟩) i

set_option maxHeartbeats 1500000 in
theorem Cycle.at_scale {b n t : ℕ} (h : Cycle b n) (ht : 0 < t)
    (hw : (2^140)^t*cost b n ≤ X b) : t*330 < G b n := by
  have f0 := Scalable.start (2^140)
  have f1 := f0.advance 1 69 (2^140) (2^0) (by decide) (by decide) (by decide)
  have f2 := f1.advance 2 24 (2^70) (2^70) (by decide) (by decide) (by decide)
  have f3 := f2.advance 3 12 (2^47) (2^93) (by decide) (by decide) (by decide)
  have f4 := f3.advance 4 7 (2^35) (2^105) (by decide) (by decide) (by decide)
  have f5 := f4.advance 5 5 (2^28) (2^112) (by decide) (by decide) (by decide)
  have f6 := f5.advance 6 3 (2^23) (2^117) (by decide) (by decide) (by decide)
  have f7 := f6.advance 7 3 (2^20) (2^120) (by decide) (by decide) (by decide)
  have f8 := f7.advance 8 2 (2^18) (2^122) (by decide) (by decide) (by decide)
  have f9 := f8.advance 9 1 (2^16) (2^124) (by decide) (by decide) (by decide)
  have f10 := f9.advance 10 1 (2^14) (2^126) (by decide) (by decide) (by decide)
  have f11 := f10.advance 11 1 (2^13) (2^127) (by decide) (by decide) (by decide)
  have f12 := f11.advance 12 1 (2^12) (2^128) (by decide) (by decide) (by decide)
  have f13 := f12.advance 13 1 (2^11) (2^129) (by decide) (by decide) (by decide)
  have f14 := f13.advance 14 1 (2^10) (2^130) (by decide) (by decide) (by decide)
  exact f14.finish (by decide +kernel) h ht hw

end ZeroSpacing


