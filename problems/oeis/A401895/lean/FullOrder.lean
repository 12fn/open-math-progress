import Order
namespace A401895

private theorem linear_period_gcd {M x : ℤ} {a b : ℕ}
    (ha : M ∣ ((10:ℤ)^a-1)*x) (hb : M ∣ ((10:ℤ)^b-1)*x) :
    M ∣ ((10:ℤ)^(a.gcd b)-1)*x := by
  have cast (k : ℕ) : ((10^k-1:ℕ):ℤ) = (10:ℤ)^k-1 := by
    rw [Int.natCast_sub (Nat.one_le_pow k 10 (by decide))]
    norm_cast
  let A : ℕ := 10^a-1
  let B : ℕ := 10^b-1
  have bez := Nat.gcd_eq_gcd_ab A B
  have g : A.gcd B = 10^(a.gcd b)-1 := Nat.pow_sub_one_gcd_pow_sub_one .. 
  rw [g,cast,show (A:ℤ) = 10^a-1 from cast a,show (B:ℤ) = 10^b-1 from cast b] at bez
  rw [bez,add_mul]
  simpa only [mul_right_comm _ _ x] using dvd_add (ha.mul_right (A.gcdA B)) (hb.mul_right (A.gcdB B))

private theorem no_half_period {s : List ℕ} (ok : ∀ d ∈ s, d < 10)
    (unit : value s % 10 ≠ 0) (pos : 0 < s.length) :
    ¬ ((10 : ℤ)^s.length+1 ∣ (10^s.length-1)*value s) := by
  obtain ⟨r,hr⟩ := Nat.exists_eq_succ_of_ne_zero pos.ne'
  let t := (5:ℤ)*10^r
  have Q : (10:ℤ)^s.length = 2*t := by rw [hr,pow_succ]; dsimp only [t]; ring
  intro h
  rw [Q] at h
  obtain ⟨k,hk⟩ := h
  have d : 2*t+1 ∣ value s := by
    refine ⟨value s-t*(value s-k),?_⟩
    linear_combination t*hk
  have vx := value_nonneg s
  have xp : 0 < value s := by
    by_contra! hn
    have zero : value s = 0 := by omega
    exact unit (by rw [zero]; decide)
  have hle := Int.le_of_dvd xp d
  have lt := value_lt_pow ok
  omega

private theorem no_proper_divisor_period {s : List ℕ} (ok : ∀ d ∈ s, d < 10)
    (unit : value s % 10 ≠ 0) (leng : 6 ≤ s.length)
    (prod : 3*value s*value s.reverse+2 = 2*10^(2*s.length))
    {k : ℕ} (kp : 0 < k) (lt : k < 2*s.length) (div : k ∣ 2*s.length) :
    ¬ ((10 : ℤ)^s.length+1 ∣ (10^k-1)*value s) := by
  intro period
  obtain ⟨c,hc⟩ := div
  have c2 : 2 ≤ c := by
    by_contra! h
    interval_cases c <;> simp_all
  rcases Nat.even_or_odd c with even | odd
  · obtain ⟨u,hu⟩ := even
    have decomp : s.length = k*u := by
      rw [hu,Nat.mul_add] at hc
      omega
    have fact := geom_sum_mul ((10:ℤ)^k) u
    apply no_half_period ok unit (by omega)
    have e : (10:ℤ)^s.length-1 = ((10:ℤ)^k)^u-1 := by rw [decomp,pow_mul]
    rw [e,←fact,mul_assoc,mul_comm]
    exact period.mul_right _
  · obtain ⟨j,hj⟩ := odd
    have ke : Even k := by
      have e : Even (k*c) := hc ▸ even_two_mul s.length
      rcases Nat.even_mul.mp e with h | h
      · exact h
      · obtain ⟨a,ha⟩ := h; omega
    obtain ⟨r,hr⟩ := ke
    have decomp : s.length = r*(2*j+1) := by
      rw [hr,hj,Nat.add_mul] at hc
      omega
    rw [show k=2*r by omega] at period
    exact no_odd_quotient_period ok unit leng prod (by omega) (by omega) decomp period

/-- The rational value x/(10^L+1) of either decimal factor has full
multiplicative period 2L. -/
theorem plus_full_period {s : List ℕ} (ok : ∀ d ∈ s, d < 10)
    (unit : value s % 10 ≠ 0) (leng : 6 ≤ s.length)
    (prod : 3*value s*value s.reverse+2 = 2*10^(2*s.length))
    {k : ℕ} (kp : 0 < k) (lt : k < 2*s.length) :
    ¬ ((10 : ℤ)^s.length+1 ∣ (10^k-1)*value s) := by
  intro per
  have all : (10 : ℤ)^s.length+1 ∣ (10^(2*s.length)-1)*value s := by
    refine ⟨(10^s.length-1)*value s,?_⟩
    rw [Nat.mul_comm 2,pow_mul]; ring
  exact no_proper_divisor_period ok unit leng prod (Nat.gcd_pos_of_pos_left _ kp)
    (lt_of_le_of_lt (Nat.gcd_le_left _ kp) lt) (Nat.gcd_dvd_right ..) (linear_period_gcd per all)

end A401895
