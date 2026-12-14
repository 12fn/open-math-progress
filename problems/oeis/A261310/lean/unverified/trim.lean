
inductive Reach (q : ℕ) : ℕ → ℕ → ℕ → Prop
  | start : Reach q q 0 0
  | step {c v m r d : ℕ} : Reach q c v m → Prior c v r d →
      Reach q (c+10*(r-1)) (v+d+r) (max m r)

theorem prior_scale {c v r d : ℕ} (hr : Prior c v r d) (ho : c%2 = 1) :
    3*r ≤ c+10*(r-1)-10*(v+d+r) := by
  have h1 := hr.nontriv
  have h2 := hr.room
  let y := c+10*(r-1)-10*(v+d+r)
  have hv : r ∣ c+10*(r-1) := by
    exact hr.exact_gcd.symm.dvd.trans (Nat.gcd_dvd_right _ _)
  have hw : r ∣ v+d+r := by
    exact hr.exact_gcd.symm.dvd.trans (Nat.gcd_dvd_left _ _)
  have hd : r ∣ y := Nat.dvd_sub hv (dvd_mul_of_dvd_right hw 10)
  have hy : y%2 = 1 := by unfold y; omega
  have hl : r < y := by unfold y; omega
  obtain ⟨k,hk⟩ := hd
  have hk3 : 3 ≤ k := by
    by_contra! h
    interval_cases k <;> omega
  change 3*r ≤ y
  rw [hk,mul_comm r]
  exact Nat.mul_le_mul_right r hk3

theorem Reach.bounds {q c v m : ℕ} (h : Reach q c v m) (hq : q%2 = 1) :
    c%2 = 1 ∧ q ≤ c ∧ c-10*v ≤ q ∧ 3*m ≤ q ∧ q+10*m ≤ c+10 := by
  induction h with
  | start => omega
  | @step c v m r d h hr ih =>
    have := prior_scale hr ih.1
    have := hr.measure
    have := hr.nontriv
    omega

theorem Touches.large_rest {q c v m : ℕ} (h : Touches c v) (a : Reach q c v m)
    (hq : q%2 = 1) :
    ∃ x y z, Reach q x y z ∧ x ≤ 12*y ∧ q ≤ 36*(y-z)+30 := by
  induction h generalizing m with
  | near hx =>
    have := a.bounds hq
    exact ⟨_,_,_,a,hx,by omega⟩
  | jump hp _ ih => exact ih (a.step hp)



