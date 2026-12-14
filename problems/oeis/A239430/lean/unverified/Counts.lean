import LocalBase
open OMA.S_oeis_a239430
namespace A239430.Local
noncomputable section
open Filter Real Finset

lemma F_upper (n : ℕ) : intervalCount n ≤ n := by
  have h := (lipschitz (Nat.zero_le n)).1
  have h0 : intervalCount 0 = 0 := by decide
  omega

lemma F_grows : Tendsto intervalCount atTop atTop := by
  rw [tendsto_atTop]
  intro b
  filter_upwards [F_bounds, log_small (r := 1) (ε := 0.5/(b+1:ℝ)) (by norm_num)
    (by positivity), eventually_ge_atTop 2] with n h hl hn
  by_contra! hc
  rw [Real.rpow_one,div_mul_eq_mul_div,le_div_iff₀ (by positivity)] at hl
  have h0 : (0:ℝ) < n := by positivity
  have h1 : (intervalCount n:ℝ) < b+1 := by
    exact_mod_cast (show intervalCount n < b+1 by omega)
  have h2 := Real.log_nonneg (show (1:ℝ) ≤ n by exact_mod_cast (show 1 ≤ n by omega))
  nlinarith [mul_le_mul_of_nonneg_right h1.le h2]

lemma K_lower : ∀ᶠ n : ℕ in atTop,
    0.002 * n ≤ ((primesTo (n/100)).card : ℝ) * (Real.log n)^2 := by
  have ht : Tendsto (fun n : ℕ => n/100) atTop atTop := by
    rw [tendsto_atTop]
    intro b
    filter_upwards [eventually_ge_atTop (100*b)] with n hn
    omega
  filter_upwards [ht.eventually F_bounds, (F_grows.comp ht).eventually theta_all,
    (F_grows.comp ht).eventually (eventually_ge_atTop 2), eventually_ge_atTop 200]
    with n hf hh hm hn
  let z := n/100
  have hz : 0 < z := by unfold z; omega
  have hzn : z ≤ n := Nat.div_le_self _ _
  change 2 ≤ intervalCount z at hm
  have hi := F_upper z
  have hs : 0.920 * intervalCount z ≤
      (Nat.primeCounting (intervalCount z):ℝ) * Real.log (intervalCount z) :=
    hh.1.trans (Chebyshev.theta_le_pi_mul_log _)
  have hz' : (n:ℝ) ≤ 200*z := by
    exact_mod_cast (show n ≤ 200*z by unfold z; omega)
  have hl : 0 ≤ Real.log n := Real.log_nonneg
    (by exact_mod_cast (show 1 ≤ n by omega))
  have h1 : 0.71 * z ≤ (intervalCount z : ℝ) * Real.log n := by
    apply hf.1.trans
    exact mul_le_mul_of_nonneg_left (Real.log_le_log (by positivity)
      (by exact_mod_cast hzn)) (by positivity)
  have h2 : 0.920 * intervalCount z ≤ ((primesTo z).card : ℝ) * Real.log n := by
    apply hs.trans
    exact mul_le_mul (by exact_mod_cast many_primes z)
      (Real.log_le_log (by positivity) (by exact_mod_cast hi.trans hzn))
      (Real.log_nonneg (by exact_mod_cast (show 1 ≤ intervalCount z by omega))) (by positivity)
  have hh' := mul_le_mul_of_nonneg_right h2 hl
  change _ ≤ ((primesTo z).card : ℝ) * (Real.log n)^2
  nlinarith


lemma root_gap (n y : ℕ) (hy : y ≤ 2*n) (hn : 1 ≤ n) :
    (intervalCount y:ℝ) - intervalCount n ≤
      4 * √(n:ℝ) * (↑((intervalCount y).sqrt - (intervalCount n).sqrt : ℕ) + 1) := by
  let u := (intervalCount y).sqrt
  let v := (intervalCount n).sqrt
  have hu : (u:ℝ)^2 ≤ 2 * n := by
    exact_mod_cast (show u^2 ≤ 2*n by
      rw [pow_two]; exact (Nat.sqrt_le _).trans ((F_upper y).trans hy))
  have hv : (v:ℝ)^2 ≤ (intervalCount n:ℝ) := by
    exact_mod_cast (show v^2 ≤ intervalCount n by rw [pow_two]; exact Nat.sqrt_le _)
  have hn' : (1:ℝ) ≤ n := by exact_mod_cast hn
  have h0 := Real.sq_sqrt (show (0:ℝ) ≤ n by positivity)
  have hnn := Real.sqrt_nonneg (n:ℝ)
  have h1 : (u:ℝ) ≤ 2*√(n:ℝ) := by nlinarith
  have h2 : (v:ℝ) ≤ √(n:ℝ) := by
    nlinarith [show (intervalCount n:ℝ) ≤ n by exact_mod_cast F_upper n]
  have h3 : 1 ≤ √(n:ℝ) := by nlinarith
  have hh : (intervalCount y : ℝ) < ((u:ℝ)+1)^2 := by
    exact_mod_cast Nat.lt_succ_sqrt' (intervalCount y)
  have hd : (u:ℝ) + 1 - v ≤ ↑(u-v : ℕ) + (1:ℝ) := by
    have ht : (u:ℝ) ≤ ↑(u-v : ℕ) + (v:ℝ) := by
      exact_mod_cast (show u ≤ u-v+v by omega)
    linarith
  calc
    _ ≤ ((u:ℝ)+1+v)*((u:ℝ)+1-v) := by nlinarith
    _ ≤ ((u:ℝ)+1+v)*(↑(u-v : ℕ) + 1) := mul_le_mul_of_nonneg_left hd (by positivity)
    _ ≤ _ := mul_le_mul_of_nonneg_right (by linarith) (by positivity)

lemma M_lower : ∀ᶠ n : ℕ in atTop, 0.01 * √(n:ℝ) ≤
    ((squaresFrom n (2*n-n/100)).card : ℝ) * Real.log n := by
  filter_upwards [F_separation,log_small (r := 1/2) (ε := 0.005)
    (by norm_num) (by norm_num),eventually_ge_atTop 2] with n h hlog hn
  let y := 2*n-n/100
  have hn' : n ≤ y := by unfold y; omega
  have hy : y ≤ 2*n := Nat.sub_le _ _
  have h1 := h y (by unfold y; omega) hy
  have hl : (0:ℝ) ≤ Real.log n := Real.log_nonneg
    (by exact_mod_cast (show 1 ≤ n by omega))
  rw [← Real.sqrt_eq_rpow] at hlog
  have hh : (intervalCount y:ℝ) - intervalCount n ≤
      4 * √(n:ℝ) * ((squaresFrom n y).card + 1 : ℝ) := by
    apply (root_gap n y hy (by omega)).trans
    gcongr
    exact many_squares hn'
  have h2 := h1.trans (mul_le_mul_of_nonneg_right hh hl)
  have h3 := mul_le_mul_of_nonneg_left hlog (Real.sqrt_nonneg n)
  apply (mul_le_mul_iff_right₀ (by positivity : 0 < √(n:ℝ))).mp
  change _ ≤ _ * ((↑(squaresFrom n y).card : ℝ) * Real.log n)
  nlinarith [Real.sq_sqrt (show (0:ℝ) ≤ n by positivity)]


lemma rect_est {K M H N T L : ℝ}
    (hN : 0 < N) (hM : 0 < M) (hL : 0 < L)
    (hK : 0.002 * N ≤ K * L^2)
    (hm : 0.01 * √N ≤ M * L)
    (ht : 200000 * T * L^3 ≤ √N)
    (hp : K * M ≤ H * M + 2 * N * T) :
    0.001 * N ≤ H * L^2 := by
  have hq : 2000 * T * L^2 ≤ M := by
    apply (mul_le_mul_iff_left₀ hL).mp
    linarith
  apply (mul_le_mul_iff_left₀ hM).mp
  nlinarith only [mul_le_mul_of_nonneg_left hp (sq_nonneg L),
    mul_le_mul_of_nonneg_right hK hM.le,mul_le_mul_of_nonneg_left hq hN.le]

theorem dyadic_many : ∀ᶠ n : ℕ in atTop, ∀ T : ℕ,
    200000 * T * (Real.log n)^3 ≤ √(n:ℝ) →
    0.001 * n ≤ ((rich n (2*n) T).card : ℝ) * (Real.log n)^2 := by
  filter_upwards [K_lower,M_lower,eventually_ge_atTop 2] with n hk hm hn
  intro T ht
  let y := 2*n-n/100
  let z := n/100
  have h0 : 0 < (n:ℝ) := by positivity
  have hl : 0 < Real.log n := Real.log_pos (by exact_mod_cast hn)
  have hp : 0 < ((squaresFrom n y).card : ℝ) := by
    have hmp : 0 < ((squaresFrom n y).card : ℝ) * Real.log n :=
      lt_of_lt_of_le (by positivity) hm
    exact pos_of_mul_pos_left hmp hl.le
  refine rect_est h0 hp hl hk hm ht ?_
  have hh := partition_rect (N := n) (B := 2*n) (y := y) (z := z)
    (by unfold y z; omega) T
  exact_mod_cast hh


theorem dyadic_power : ∀ᶠ n : ℕ in atTop, ∀ T : ℕ,
    T^8 ≤ n → 0.001 * n ≤ ((rich n (2*n) T).card : ℝ) * (Real.log n)^2 := by
  filter_upwards [dyadic_many,log_small (r := 1/8) (ε := 0.01)
    (by norm_num) (by norm_num),eventually_ge_atTop 1] with n h hs hn
  intro T ht
  let r := (n:ℝ)^(1/8:ℝ)
  have hr : 0 ≤ r := by unfold r; positivity
  have ht' : (T:ℝ) ≤ r := by
    have ha : (T:ℝ)^8 ≤ n := by exact_mod_cast ht
    have hb : r^8 = (n:ℝ) := by
      unfold r
      rw [← Real.rpow_mul_natCast (by positivity)]
      norm_num
    exact le_of_pow_le_pow_left₀ (by decide : (8:ℕ) ≠ 0) hr (ha.trans hb.ge)
  have hr4 : r^4 = √(n:ℝ) := by
    unfold r
    rw [Real.sqrt_eq_rpow,← Real.rpow_mul_natCast (by positivity)]
    norm_num
  apply h T
  have hl : 0 ≤ Real.log n := Real.log_nonneg (by exact_mod_cast hn)
  calc
    _ ≤ 200000 * r * (0.01*r)^3 := by gcongr
    _ = 0.2 * r^4 := by ring
    _ ≤ _ := by rw [hr4]; nlinarith [Real.sqrt_nonneg n]

theorem dyadic_hit : ∀ᶠ n : ℕ in atTop, ∀ T : ℕ, T^8 ≤ n →
    ∃ s ∈ Ioc n (2*n), T ≤ a s := by
  filter_upwards [dyadic_power,eventually_ge_atTop 1] with n h hn
  intro T ht
  have hp := h T ht
  have hc : 0 < (rich n (2*n) T).card := by
    by_contra! h0
    rw [Nat.eq_zero_of_le_zero h0, Nat.cast_zero, zero_mul] at hp
    exact (by positivity : (0:ℝ) < 0.001 * n).not_ge hp
  obtain ⟨s,h1⟩ := card_pos.mp hc
  exact ⟨s,mem_filter.mp h1⟩



end
end A239430.Local
open OMA.S_oeis_a239430
namespace A239430
open Nat Finset

def P (k : ℕ) := if (intervalCount k).Prime then 1 else 0
def S (m : ℕ) := if 0 < m ∧ IsSquare (intervalCount m) then 1 else 0

def conv (f g : ℕ → ℕ) (n : ℕ) :=
  ∑ k ∈ range (n+1), f k * g (n-k)

lemma a_eq (n : ℕ) : a n = conv P S n := by
  have he : ((Ico 1 n).filter fun k =>
        (intervalCount k).Prime ∧ IsSquare (intervalCount (n-k))) =
      ((range (n+1)).filter fun k => (intervalCount k).Prime ∧
        (0 < n-k ∧ IsSquare (intervalCount (n-k)))) := by
    ext k
    simp only [mem_filter, mem_range, mem_Ico]
    by_cases h : k = 0
    · subst k
      simp [intervalCount,Nat.not_prime_zero]
    · grind
  rw [a, he, card_filter, conv]
  refine sum_congr rfl fun k _ => ?_
  unfold P S
  split_ifs <;> simp_all only [mul_one,mul_zero]
  tauto

def shift (f : ℕ → ℕ) (n : ℕ) := f (n+1)
def interiorAt (f : ℕ → ℕ) (n : ℕ) := min (f n) (f (n+1))
def leftAt (f : ℕ → ℕ) (n : ℕ) := f (n+1) - f n
def rightAt (f : ℕ → ℕ) (n : ℕ) := f n - f (n+1)

lemma conv_left {f : ℕ → ℕ} (hf : f 0 = 0) (g : ℕ → ℕ) (n : ℕ) :
    conv f g (n+1) = conv (shift f) g n := by
  simp only [conv, sum_range_succ' (n := n+1), hf, zero_mul, add_zero,
    Nat.add_sub_add_right, shift]

lemma conv_right {g : ℕ → ℕ} (hg : g 0 = 0) (f : ℕ → ℕ) (n : ℕ) :
    conv f g (n+1) = conv f (shift g) n := by
  rw [conv, sum_range_succ, Nat.sub_self, hg, mul_zero, add_zero, conv]
  apply sum_congr rfl
  intro k hk
  rw [mem_range] at hk
  rw [show n+1-k = n-k+1 by omega, shift]


lemma split_left (f g : ℕ → ℕ) (n : ℕ) :
    conv f g n = conv (interiorAt f) g n + conv (rightAt f) g n := by
  simp only [conv, ← sum_add_distrib, ← add_mul]
  apply sum_congr rfl
  intro i _
  congr 1
  unfold interiorAt rightAt
  omega

lemma split_right (f g : ℕ → ℕ) (n : ℕ) :
    conv f g n = conv f (interiorAt g) n + conv f (rightAt g) n := by
  simp only [conv, ← sum_add_distrib, ← mul_add]
  apply sum_congr rfl
  intro i _
  congr 1
  unfold interiorAt rightAt
  omega

lemma shift_left (f g : ℕ → ℕ) (n : ℕ) :
    conv (shift f) g n = conv (interiorAt f) g n + conv (leftAt f) g n := by
  simp only [conv, ← sum_add_distrib, ← add_mul]
  apply sum_congr rfl
  intro i _
  congr 1
  unfold shift interiorAt leftAt
  omega

lemma shift_right (f g : ℕ → ℕ) (n : ℕ) :
    conv f (shift g) n = conv f (interiorAt g) n + conv f (leftAt g) n := by
  simp only [conv, ← sum_add_distrib, ← mul_add]
  apply sum_congr rfl
  intro i _
  congr 1
  unfold shift interiorAt leftAt
  omega


/-- Number of runs along the diagonal of sum n+1. -/
def runs (n : ℕ) := conv (leftAt P) S n + conv (interiorAt P) (rightAt S) n
def joins := conv (interiorAt P) (interiorAt S)
def starts := conv (leftAt P) (leftAt S)
def ends (n : ℕ) := conv (rightAt P) (rightAt S) (n+1)

lemma runs_count (n : ℕ) : a (n+1) = runs n + joins n := by
  rw [a_eq, conv_left (show P 0 = 0 by decide), shift_left,
    split_right (interiorAt P) S, runs, joins]
  omega

lemma runs_step (n : ℕ) : runs (n+1) + ends n = runs n + starts n := by
  unfold runs ends starts
  rw [add_assoc, ← split_left P (rightAt S), conv_left (show P 0 = 0 by decide),
      conv_right (show S 0 = 0 by decide), shift_right, shift_left,
      split_right (leftAt P) S]
  omega

lemma runs_sum (n : ℕ) :
    runs n + ∑ i ∈ range n, ends i = ∑ i ∈ range n, starts i := by
  induction n with
  | zero => rw [sum_range_zero, sum_range_zero]; decide
  | succ n ih =>
    rw [sum_range_succ, sum_range_succ]
    have := runs_step n
    omega

theorem endpoint_criterion (n : ℕ) : 2 ≤ a (n+1) ↔
    2 + ∑ i ∈ range n, ends i ≤ joins n + ∑ i ∈ range n, starts i := by
  rw [runs_count, ← runs_sum]
  omega


def together (n : ℕ) := conv (rightAt P) (rightAt S) n
def mixed (n : ℕ) :=
  conv (leftAt P) (rightAt S) n + conv (rightAt P) (leftAt S) n

theorem curvature (n : ℕ) :
    a n + a (n+2) + mixed n = 2 * a (n+1) + together n + starts n := by
  have hp : P 0 = 0 := by decide
  have hs : S 0 = 0 := by decide
  have h0 := a_eq n
  rw [split_left,split_right,split_right (rightAt P)] at h0
  have h1 := a_eq (n+1)
  rw [conv_left hp, shift_left, split_right, split_right (leftAt P)] at h1
  have h1' := a_eq (n+1)
  rw [conv_right hs, split_left, shift_right, shift_right (rightAt P)] at h1'
  have h2 := a_eq (n+2)
  rw [conv_left hp, conv_right hs, shift_left, shift_right, shift_right (leftAt P)] at h2
  unfold together starts mixed
  omega

lemma continuations (n : ℕ) (h : 3 + together n + starts n ≤ a n + a (n+2)) :
    2 ≤ a (n+1) := by
  have hc := curvature n
  omega


lemma conv_pos_of {f g : ℕ → ℕ} {n k : ℕ} (hk : k ≤ n)
    (hf : 0 < f k) (hg : 0 < g (n-k)) : 0 < conv f g n := by
  exact (Nat.mul_pos hf hg).trans_le
    (single_le_sum (f := fun j => f j * g (n-j)) (fun _ _ => Nat.zero_le _)
      (mem_range.mpr (Nat.lt_succ_of_le hk)))

lemma runs_pos {n : ℕ} (ha : 0 < a (n+1)) : 0 < runs n := by
  rw [a_eq,conv_left (show P 0 = 0 by decide),conv] at ha
  have hex : ∃ k, k ≤ n ∧ 0 < P (k+1) ∧ 0 < S (n-k) := by
    by_contra! h
    have hz : ∑ k ∈ range (n+1), shift P k * S (n-k) = 0 := by
      apply sum_eq_zero
      intro k hk
      rw [mem_range] at hk
      by_cases hp : 0 < P (k+1)
      · rw [Nat.eq_zero_of_le_zero (h k (by omega) hp), mul_zero]
      · rw [shift, Nat.eq_zero_of_le_zero (not_lt.mp hp), zero_mul]
    omega
  let k := Nat.find hex
  obtain ⟨hk,hp,hs⟩ := Nat.find_spec hex
  change k ≤ n at hk
  change 0 < P (k+1) at hp
  change 0 < S (n-k) at hs
  unfold runs
  by_cases h0 : P k = 0
  · have : 0 < leftAt P k := by unfold leftAt; omega
    have := conv_pos_of hk this hs
    omega
  · have hk0 : k ≠ 0 := by intro h; rw [h] at h0; exact h0 (by decide)
    have hn : S (n-k+1) = 0 := by
      by_contra hc
      apply Nat.find_min hex (show k-1 < k by omega)
      rw [Nat.sub_add_cancel (by omega),show n-(k-1) = n-k+1 by omega]
      exact ⟨by omega,by omega,by omega⟩
    have h1 : 0 < interiorAt P k := by unfold interiorAt; omega
    have h2 : 0 < rightAt S (n-k) := by unfold rightAt; omega
    have := conv_pos_of hk h1 h2
    omega



lemma ends_le (n : ℕ) : ends n ≤ runs n := by
  have h := split_left P (rightAt S) (n+1)
  rw [conv_left (show P 0 = 0 by decide), shift_left] at h
  rw [ends,runs,split_right (leftAt P) S]
  omega

lemma starts_le (n : ℕ) : starts n ≤ runs (n+1) := by
  have := runs_step n
  have := ends_le n
  omega


/-- Starts of prime runs with at least two indices. -/
def firstLong (k : ℕ) := min (leftAt P (k-1)) (interiorAt P k)

/-- Runs at sum n+1 which start in their P-coordinate and reach sum n+2. -/
def persistent (n : ℕ) :=
  conv (leftAt P) (interiorAt S) n + conv firstLong (rightAt S) (n+1)

lemma overlap (n : ℕ) :
    runs n = ends n + conv (leftAt P) (interiorAt S) n +
      conv (interiorAt P) (rightAt S) (n+1) := by
  have h := split_left P (rightAt S) (n+1)
  rw [conv_left (show P 0 = 0 by decide), shift_left] at h
  rw [ends,runs,split_right (leftAt P) S]
  omega

lemma persistent_le (n : ℕ) : persistent n + ends n ≤ runs n := by
  have h : conv firstLong (rightAt S) (n+1) ≤
      conv (interiorAt P) (rightAt S) (n+1) :=
    sum_le_sum (fun k _ => Nat.mul_le_mul_right _ (min_le_right _ _))
  rw [persistent, overlap]
  omega

lemma transfer (n : ℕ) (h : 2 ≤ persistent n + starts n) : 2 ≤ a (n+2) := by
  have := persistent_le n
  have := runs_step n
  rw [runs_count (n+1)]
  omega


end A239430
