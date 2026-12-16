import Mathlib
namespace A401895.Local

/-- Raise by successive powers of a possibly composite divisor of z−1. -/
theorem lift_divisor {m : ℕ} {z : ℤ} (base : (m:ℤ) ∣ z-1) (k : ℕ) :
    (m:ℤ)^(k+1) ∣ z^(m^k)-1 := by
  induction k with
  | zero => simpa using base
  | succ k ih =>
    let w := z^(m^k)
    have mw : (m:ℤ) ∣ w-1 := (dvd_pow_self _ (Nat.succ_ne_zero k)).trans ih
    have sum : (m:ℤ) ∣ ∑ i ∈ Finset.range m, w^i := by
      simpa using dvd_geom_sum₂_self (y:=(1:ℤ)) mw
    have mul := mul_dvd_mul ih sum
    have eq : (w-1)*(∑ i ∈ Finset.range m,w^i)=w^m-1 := mul_geom_sum _ _
    rw [show z^(m^(k+1))=w^m by rw [pow_succ, pow_mul], ←eq, pow_succ (m:ℤ) (k+1)]
    exact mul

private theorem raise_divisor {z D : ℤ} {k : ℕ} (h : D ∣ z^k-1) (v : ℕ) :
    D ∣ z^(k*v)-1 := by
  rw [pow_mul]
  exact h.trans (by simpa using sub_dvd_pow_sub_pow (z^k) (1:ℤ) v)

/-- A common odd exponent makes arbitrarily high neighboring powers divide
the required opposite neighbors. -/
theorem odd_lift {T : ℕ} (tp : 1 ≤ T) (ev : Even T) (n : ℕ) :
    ∃ h : ℕ, Odd h ∧ (T-1:ℤ)^(n+1) ∣ (T:ℤ)^h-1 ∧ (T+1:ℤ)^(n+1) ∣ (T:ℤ)^h+1 := by
  let d := T-1
  let e := T+1
  have dc : (d:ℤ) = (T:ℤ)-1 := by dsimp [d]; omega
  have ec : (e:ℤ) = (T:ℤ)+1 := by simp [e]
  have do' : Odd d := by obtain ⟨i,hi⟩ := ev; exact ⟨i-1,by dsimp [d];omega⟩
  have eo : Odd e := by obtain ⟨i,hi⟩ := ev; exact ⟨i,by dsimp [e];omega⟩
  let h := d^n*e^n
  have ho : Odd h := do'.pow.mul eo.pow
  have minus := lift_divisor (m:=d) (z:=(T:ℤ)) (by rw [dc]) n
  have plus := lift_divisor (m:=e) (z:=-(T:ℤ)) (by rw [ec]; exact ⟨-1,by ring⟩) n
  have m := raise_divisor minus (e^n)
  have p := raise_divisor plus (d^n)
  rw [mul_comm (e^n), show d^n*e^n=h by rfl, ho.neg_pow, ec] at p
  rw [dc] at m
  refine ⟨h,ho,m,?_⟩
  obtain ⟨v,hv⟩ := p
  exact ⟨-v,by linear_combination -hv⟩

/-- A geometric progression with a small relative step hits a given open
interval. -/
theorem geometric_interval {z r lo hi : ℝ} (zl : hi ≤ z) (pos : 0 < lo)
    (bounds : lo < hi) (rpos : 0 < r) (rlt : r < 1) (step : lo < hi*r) :
    ∃ p : ℕ, lo < z*r^p ∧ z*r^p < hi := by
  have zpos : 0 < z := pos.trans_le (bounds.le.trans zl)
  obtain ⟨p,hp⟩ := exists_pow_lt_of_lt_one (show 0 < hi/z from div_pos (pos.trans bounds) zpos) rlt
  have ex : ∃ p : ℕ, z*r^p < hi := ⟨p, by rw [mul_comm]; exact (lt_div_iff₀ zpos).mp hp⟩
  classical
  let n := Nat.find ex
  have hn : z*r^n < hi := Nat.find_spec ex
  have nz : n ≠ 0 := by intro he; simp [he] at hn; linarith
  obtain ⟨i,hi'⟩ := Nat.exists_eq_succ_of_ne_zero nz
  have prev : hi ≤ z*r^i := by
    exact le_of_not_gt (Nat.find_min ex (show i < n by omega))
  refine ⟨n,?_,hn⟩
  rw [hi',pow_succ,←mul_assoc]
  exact step.trans_le (mul_le_mul_of_nonneg_right prev rpos.le)

end A401895.Local
