import Plus
namespace A401895

private theorem alternating_factor {T : ℤ} (j : ℕ) :
    T^(2*j+1)+1 = (T+1)*(1+(T-1)*T*∑ i ∈ Finset.range j, (T^2)^i) := by
  have sum := geom_sum_mul (T^2) j
  rw [pow_succ,pow_mul]
  linear_combination -T*sum

/-- Cancellation of T²−1 against T^(2j+1)+1 leaves the alternating
geometric sum. It is 1 modulo T−1. -/
private theorem alternating_dvd {T z : ℤ} (ht : 0 < T) (j : ℕ)
    (h : T^(2*j+1)+1 ∣ (T^2-1)*z) :
    (1+(T-1)*T*∑ i ∈ Finset.range j, (T^2)^i) ∣ z := by
  let S := ∑ i ∈ Finset.range j, (T^2)^i
  let F := 1+(T-1)*T*S
  obtain ⟨v,hv⟩ := h
  rw [alternating_factor j] at hv
  have hc : (T-1)*z=F*v := by
    apply mul_left_cancel₀ (show T+1 ≠ 0 by omega)
    dsimp only [F,S]
    linear_combination hv
  refine ⟨z-T*S*v,?_⟩
  change z=F*(z-T*S*v)
  calc
    z = F*z-T*S*((T-1)*z) := by dsimp only [F]; ring
    _ = F*(z-T*S*v) := by rw [hc]; ring

/-- For a decimal solution of length L ≥ 6, the multiplier 10^(2r)−1
cannot yield a period modulo 10^L+1 if L/r is an odd integer ≥ 3. -/
theorem no_odd_quotient_period {s : List ℕ} (ok : ∀ d ∈ s, d < 10)
    (unit : value s % 10 ≠ 0) (leng : 6 ≤ s.length)
    (prod : 3*value s*value s.reverse+2 = 2*10^(2*s.length))
    {r j : ℕ} (hr : 0 < r) (hj : 0 < j) (decomp : s.length = r*(2*j+1)) :
    ¬ ((10 : ℤ)^s.length+1 ∣ (10^(2*r)-1)*value s) := by
  intro hx
  have le : 2*r ≤ 2*s.length := by rw [decomp]; nlinarith
  have hy := plus_period_transfer ok unit le hx
  let T : ℤ := 10^r
  let S := ∑ i ∈ Finset.range j, (T^2)^i
  let F := 1+(T-1)*T*S
  have tp : 10 ≤ T := by
    simpa [T] using pow_le_pow_right₀ (by decide : (1:ℤ) ≤ 10) hr
  have qidentity : (10:ℤ)^s.length = T^(2*j+1) := by rw [decomp,pow_mul]
  have t2 : (10:ℤ)^(2*r) = T^2 := by rw [mul_comm 2 r,pow_mul]
  rw [qidentity,t2] at hx hy
  have sx := alternating_dvd (by omega : 0 < T) j hx
  have sy := alternating_dvd (by omega : 0 < T) j hy
  have S1 : 1 ≤ S := by
    have h := Finset.single_le_sum (f := fun i => (T^2)^i)
      (fun i (_: i ∈ Finset.range j) => by positivity) (Finset.mem_range.mpr hj)
    simpa [S] using h
  have tprod : 0 ≤ (T-1)*T := mul_nonneg (by omega) (by omega)
  have fp : 0 < F := by
    dsimp only [F]
    have h := mul_nonneg tprod (by omega : 0 ≤ S)
    omega
  have xp : 0 < value s := by
    have hx0 := value_nonneg s
    by_contra! hn
    have hz : value s = 0 := by omega
    exact unit (by rw [hz]; decide)
  have xh : value s < T^(2*j+1)+1 := by have := value_lt_pow ok; rw [qidentity] at this; omega
  have hp : 3*value s*value s.reverse+2 = 2*(T^(2*j+1))^2 := by
    rwa [mul_comm 2 s.length,pow_mul,qidentity] at prod
  have fb : F < 40*(T+1) := plus_factor_bound fp (by omega) (alternating_factor j) xp xh hp sx sy
  have need : 40*(T+1) ≤ F := by
    by_cases j1 : j=1
    · have lr : 2 ≤ r := by subst j; omega
      have big : 100 ≤ T := by
        exact pow_le_pow_right₀ (by decide : (1:ℤ) ≤ 10) lr
      have h := mul_le_mul_of_nonneg_left S1 tprod
      dsimp only [F]
      nlinarith only [h, (mul_nonneg (show 0 ≤ T-100 by omega) (show 0 ≤ T by omega)),big]
    · have j2 : 1 < j := by omega
      have h := Finset.single_le_sum (f := fun i => (T^2)^i)
        (fun i (_: i ∈ Finset.range j) => by positivity) (Finset.mem_range.mpr j2)
      have s100 : 100 ≤ S := by simp only [pow_one] at h; change 100 ≤ ∑ i ∈ _, _; nlinarith
      have b := mul_le_mul_of_nonneg_left s100 tprod
      dsimp only [F]
      nlinarith only [b, (mul_nonneg (show 0 ≤ T-10 by omega) (show 0 ≤ T by omega)), tp]
  omega

end A401895
