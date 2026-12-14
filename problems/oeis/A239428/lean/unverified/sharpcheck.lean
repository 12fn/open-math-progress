import Mathlib

/-!
# Prime counts in two summand intervals

Source: https://oeis.org/A239428 (Zhi-Wei Sun)
Credit: @pyaf
-/

namespace OMA.S_oeis_a239428

/-- Number of primes in the interval (k, 2k]. -/
def intervalCount (k : ℕ) : ℕ := Nat.primeCounting (2 * k) - Nat.primeCounting k

/-- A239428, indexed from 1. The smaller summand k determines its partner n-k. -/
def a (n : ℕ) : ℕ :=
  ((Finset.Icc 1 (n / 2)).filter fun k =>
    (intervalCount k).Prime ∧ (intervalCount (n - k)).Prime).card

end OMA.S_oeis_a239428
namespace A239428.Sharp
open OMA.S_oeis_a239428
open Nat hiding log
open Finset Filter Topology Chebyshev
open ArithmeticFunction (vonMangoldt vonMangoldt_nonneg vonMangoldt_sum)
open Real (log norm_of_nonneg le_norm_self)
noncomputable section

def L (x : ℕ) : ℝ := ∑ k ∈ range x, log (↑(k+1 : ℕ) : ℝ)
def A (x : ℕ) : ℝ := L x - L (x/2) - L (x/3) - L (x/5) + L (x/30)
def w (t : ℕ) : ℝ :=
  (t : ℝ) - ↑(t/2) - ↑(t/3) - ↑(t/5) + ↑(t/30)

theorem L_expand {n x : ℕ} (hx : x ≤ n) :
    L x = ∑ d ∈ Ioc 0 n, (↑(x/d) : ℝ) * vonMangoldt d := by
  have aux (k : ℕ) (hk : k ∈ range x) :
      (k+1).divisors = (Ioc 0 n).filter (fun d => d ∣ k+1) := by
    ext d
    have hk' := mem_range.mp hk
    rw [mem_filter, mem_Ioc]
    constructor
    · intro h
      exact ⟨⟨pos_of_mem_divisors h, (divisor_le h).trans (by omega)⟩, (mem_divisors.mp h).1⟩
    · intro h
      exact mem_divisors.mpr ⟨h.2, by omega⟩
  unfold L
  trans ∑ k ∈ range x, ∑ d ∈ Ioc 0 n, if d ∣ k+1 then vonMangoldt d else 0
  · apply sum_congr rfl
    intro k hk
    rw [← vonMangoldt_sum, aux k hk, sum_filter]
  · rw [sum_comm]
    apply sum_congr rfl
    intro d hd
    rw [← sum_filter, sum_const, card_multiples, nsmul_eq_mul]

theorem A_expand (n : ℕ) : A n = ∑ d ∈ Ioc 0 n, w (n/d) * vonMangoldt d := by
  unfold A
  rw [L_expand le_rfl, L_expand (Nat.div_le_self n 2), L_expand (Nat.div_le_self n 3),
    L_expand (Nat.div_le_self n 5), L_expand (Nat.div_le_self n 30),
    ← sum_sub_distrib, ← sum_sub_distrib, ← sum_sub_distrib, ← sum_add_distrib]
  apply sum_congr rfl
  intro d hd
  rw [Nat.div_right_comm n 2 d, Nat.div_right_comm n 3 d, Nat.div_right_comm n 5 d, Nat.div_right_comm n 30 d]
  unfold w
  ring

theorem w_period (t : ℕ) : w (t+30) = w t := by
  unfold w
  rw [show (t+30)/2 = t/2+15 by omega, show (t+30)/3 = t/3+10 by omega,
      show (t+30)/5 = t/5+6 by omega, show (t+30)/30 = t/30+1 by omega]
  push_cast
  ring

theorem w_cases (t : ℕ) : w t = 0 ∨ w t = 1 := by
  induction t using Nat.strong_induction_on with
  | h t ih =>
    by_cases ht : t < 30
    · interval_cases t <;> norm_num [w]
    · have := ih (t-30) (by omega)
      rwa [← Nat.sub_add_cancel (by omega : 30 ≤ t), w_period]

theorem weight_lower {t : ℕ} (ht : 0 < t) :
    1 ≤ w t + (if 6 ≤ t then (1 : ℝ) else 0) -
      (if 7 ≤ t then (1 : ℝ) else 0) + (if 10 ≤ t then (1 : ℝ) else 0) := by
  by_cases hh : t < 10
  · interval_cases t <;> norm_num [w]
  · have h6 : 6 ≤ t := by omega
    have h7 : 7 ≤ t := by omega
    rw [if_pos h6, if_pos h7, if_pos (by omega : 10 ≤ t)]
    rcases w_cases t with h | h <;> linarith

theorem psi_expand (n k : ℕ) (hk : k ≠ 0) :
    psi (↑(n/k) : ℝ) = ∑ d ∈ Ioc 0 n, (if k ≤ n/d then (1 : ℝ) else 0) * vonMangoldt d := by
  rw [psi, floor_natCast]
  have he : Ioc 0 (n/k) = (Ioc 0 n).filter fun d => k ≤ n/d := by
    ext d
    rw [mem_filter, mem_Ioc, mem_Ioc, Nat.le_div_iff_mul_le (by omega : 0 < k)]
    by_cases hd : 0 < d
    · rw [Nat.le_div_iff_mul_le hd, mul_comm k d]
      have := Nat.le_mul_of_pos_right d (show 0 < k by omega)
      omega
    · simp [hd]
  rw [he, sum_filter]
  apply sum_congr rfl
  intro d hd
  split <;> simp

theorem psi_sandwich (n : ℕ) :
    A n ≤ psi n ∧ psi n ≤ A n + psi (↑(n/6) : ℝ) - psi (↑(n/7) : ℝ) + psi (↑(n/10) : ℝ) := by
  rw [A_expand, psi_expand n 6 (by decide), psi_expand n 7 (by decide), psi_expand n 10 (by decide), psi, floor_natCast]
  constructor
  · apply sum_le_sum
    intro d hd
    rcases w_cases (n/d) with h | h <;> simp [h, vonMangoldt_nonneg]
  · rw [← sum_add_distrib, ← sum_sub_distrib, ← sum_add_distrib]
    apply sum_le_sum
    intro d hd
    obtain ⟨h1,h2⟩ := mem_Ioc.mp hd
    rw [← add_mul, ← sub_mul, ← add_mul]
    exact le_mul_of_one_le_left vonMangoldt_nonneg (weight_lower (Nat.div_pos h2 h1))


def diff (k n : ℕ) : ℝ := L (k*(n+1)) - L (k*n) - (k : ℝ)*log n

theorem diff_limit {k : ℕ} (hk : 0 < k) :
    Tendsto (diff k) atTop (𝓝 ((k : ℝ) * log k)) := by
  have hlim (i : ℕ) :
      Tendsto (fun n : ℕ => log (↑(k*n+i+1 : ℕ) : ℝ) - log n) atTop (𝓝 (log k)) := by
    have hd := (tendsto_const_nhds (x := (i : ℝ) + 1)).div_atTop
      (tendsto_natCast_atTop_atTop (R := ℝ))
    have ht := (tendsto_const_nhds (x := (k : ℝ))).add hd
    rw [add_zero] at ht
    refine (ht.log (by positivity)).congr' ?_
    filter_upwards [eventually_gt_atTop 0] with n hn
    rw [← Real.log_div (by positivity) (by positivity)]
    push_cast
    congr 1
    field_simp
    ring
  have ht := tendsto_finsetSum (range k) (fun i _ => hlim i)
  rw [sum_const, card_range, nsmul_eq_mul] at ht
  refine ht.congr fun n => ?_
  rw [diff, Nat.mul_succ, L, L, sum_range_add, sum_sub_distrib, sum_const, card_range,
    nsmul_eq_mul]
  ring

def C : ℝ := (30*log 30 - 15*log 15 - 10*log 10 - 6*log 6) / 30

theorem Cpos : 0 < C := by
  have h1 := Real.log_pos (by norm_num : (1:ℝ) < 30)
  have h2 := Real.log_le_log (by norm_num : (0:ℝ) < 15) (by norm_num : (15:ℝ) ≤ 30)
  have h3 := Real.log_le_log (by norm_num : (0:ℝ) < 10) (by norm_num : (10:ℝ) ≤ 30)
  have h6 := Real.log_le_log (by norm_num : (0:ℝ) < 6^3) (by norm_num : (6:ℝ)^3 ≤ 30^2)
  rw [Real.log_pow, Real.log_pow] at h6
  norm_num at h6
  unfold C
  linarith

theorem A_increment :
    Tendsto (fun n : ℕ => A (30*(n+1)) - A (30*n)) atTop (𝓝 (30*C)) := by
  have h := ((((diff_limit (k := 30) (by decide)).sub
    (diff_limit (k := 15) (by decide))).sub
    (diff_limit (k := 10) (by decide))).sub (diff_limit (k := 6) (by decide))).add
    (diff_limit (k := 1) (by decide))
  norm_num at h
  unfold C
  rw [mul_div_cancel₀ _ (by norm_num : (30:ℝ) ≠ 0)]
  refine h.congr fun n => ?_
  have hA (m : ℕ) : A (30*m) = L (30*m) - L (15*m) - L (10*m) - L (6*m) + L m := by
    unfold A
    rw [show 30*m/2 = 15*m by omega, show 30*m/3 = 10*m by omega,
      show 30*m/5 = 6*m by omega, show 30*m/30 = m by omega]
  simp only [hA, diff, one_mul]
  push_cast
  ring


theorem eventually_A_bounds {a b : ℝ} (ha : a < C) (hb : C < b) :
    ∃ K : ℝ, ∀ m : ℕ,
      a * (30*(m : ℝ)) - K ≤ A (30*m) ∧ A (30*m) ≤ b * (30*m) + K := by
  obtain ⟨M, hM⟩ := eventually_atTop.1
    ((A_increment.eventually (lt_mem_nhds (show 30*a < 30*C by linarith))).and
      (A_increment.eventually (gt_mem_nhds (show 30*C < 30*b by linarith))))
  let f (i : ℕ) := max (a * (30*i) - A (30*i)) (A (30*i) - b * (30*i))
  obtain ⟨k,hk,hmax⟩ := (Icc 0 M).exists_max_image f ⟨M, mem_Icc.mpr ⟨Nat.zero_le _, le_rfl⟩⟩
  refine ⟨f k, fun m => ?_⟩
  rcases le_total m M with h | h
  · obtain ⟨h1,h2⟩ := max_le_iff.mp (hmax m (mem_Icc.mpr ⟨Nat.zero_le m,h⟩))
    constructor <;> linarith
  · induction m, h using Nat.le_induction with
    | base =>
      obtain ⟨h1,h2⟩ := max_le_iff.mp (hmax M (mem_Icc.mpr ⟨Nat.zero_le M,le_rfl⟩))
      constructor <;> linarith
    | succ m hm ih =>
      obtain ⟨h1,h2⟩ := hM m hm
      push_cast
      constructor <;> linarith

theorem psi_lower_const {a : ℝ} (ha : a < C) (h0 : 0 ≤ a) :
    ∃ K : ℝ, ∀ n : ℕ, a*n - K ≤ psi n := by
  obtain ⟨K, hK⟩ := eventually_A_bounds ha (show C < C+1 by linarith)
  refine ⟨K + a*30, fun n => ?_⟩
  have h₁ := (hK (n/30)).1.trans (psi_sandwich _).1
  have h₂ := psi_mono (show (↑(30*(n/30)) : ℝ) ≤ n by
    exact_mod_cast (show 30*(n/30) ≤ n by omega))
  have h₃ : (n : ℝ) ≤ 30*↑(n/30) + 30 := by
    exact_mod_cast (show n ≤ 30*(n/30) + 30 by omega)
  linarith [mul_le_mul_of_nonneg_left h₃ h0]

def upperSet : Set ℝ := {u : ℝ | 0 ≤ u ∧ ∃ K : ℝ, ∀ n : ℕ, psi n ≤ u*n + K}

theorem upper_nonempty : upperSet.Nonempty := by
  refine ⟨log 4 + 4, by positivity, 0, fun n => ?_⟩
  rw [add_zero]
  exact psi_le_const_mul_self (by positivity)


theorem upper_step {u : ℝ} (hu : u ∈ upperSet) :
    1.001*C + u/6 - 0.999*C/7 + u/10 ∈ upperSet := by
  have hc := Cpos
  obtain ⟨hp, K, hK⟩ := hu
  obtain ⟨M, hM⟩ := eventually_A_bounds (show 0.999*C < C by linarith)
    (show C < 1.001*C by linarith)
  obtain ⟨P, hP⟩ := psi_lower_const (show 0.999*C < C by linarith) (by positivity)
  let v := 1.001*C + u/6 - 0.999*C/7 + u/10
  have hv : 0 ≤ v := by unfold v; linarith
  refine ⟨hv, M + 2*K + P + 0.999*C + 30*v, fun n => ?_⟩
  let m := n/30+1
  let t := 30*m
  have hnt : n ≤ t := by unfold t m; omega
  have htn : (t : ℝ) ≤ n + 30 := by
    exact_mod_cast (show t ≤ n + 30 by unfold t m; omega)
  have hh := (psi_mono (show (n : ℝ) ≤ t by exact_mod_cast hnt)).trans (psi_sandwich t).2
  have h₁ : A t ≤ 1.001*C*t + M := by
    simpa [t] using (hM m).2
  have h₆ : psi (↑(t/6) : ℝ) ≤ u*((t:ℝ)/6) + K :=
    (hK _).trans (add_le_add_left (mul_le_mul_of_nonneg_left
      (by exact_mod_cast (Nat.cast_div_le (m := t) (n := 6) (α := ℝ))) hp) _)
  have h₁₀ : psi (↑(t/10) : ℝ) ≤ u*((t:ℝ)/10) + K :=
    (hK _).trans (add_le_add_left (mul_le_mul_of_nonneg_left
      (by exact_mod_cast (Nat.cast_div_le (m := t) (n := 10) (α := ℝ))) hp) _)
  have h₇ : (t : ℝ) ≤ 7*↑(t/7) + 7 := by
    exact_mod_cast (show t ≤ 7*(t/7) + 7 by omega)
  have h₇' := mul_le_mul_of_nonneg_left h₇ hc.le
  have ht := mul_le_mul_of_nonneg_left htn hv
  unfold v at *
  linarith only [hh, h₁, h₆, h₁₀, h₇', ht, hP (t/7)]

theorem upper_bound : 1.172*C ∈ upperSet := by
  have hb : BddBelow upperSet := ⟨0, fun _ h => h.1⟩
  have hc := Cpos
  obtain ⟨u,hu,hs⟩ := exists_lt_of_csInf_lt upper_nonempty
    (show sInf upperSet < sInf upperSet + 0.001*C by linarith)
  have hstep := csInf_le hb (upper_step hu)
  have hul : u ≤ 1.172*C := by linarith
  obtain ⟨_,K,hK⟩ := hu
  exact ⟨by positivity, K, fun n => (hK n).trans (by gcongr)⟩


theorem pi_sandwich :
    ∀ᶠ n : ℕ in atTop, 0.998*C*n ≤ (primeCounting n : ℝ) * log n ∧
      (primeCounting n : ℝ) * log n ≤ 1.173*C*n := by
  have hc := Cpos
  obtain ⟨K,hK⟩ := psi_lower_const (show 0.999*C < C by linarith) (by positivity)
  obtain ⟨_,P,hP⟩ := upper_bound
  have hlarge := (tendsto_natCast_atTop_atTop (R := ℝ)).const_mul_atTop
    (by positivity : 0 < 0.0005*C)
  have hsmall := (tendsto_natCast_atTop_atTop (R := ℝ)).eventually
    (integral_theta_div_log_sq_isLittleO.bound (by positivity : 0 < 0.0005*C))
  filter_upwards [hlarge.eventually (eventually_ge_atTop K), hlarge.eventually
    (eventually_ge_atTop P), hsmall, eventually_ge_atTop 2] with n h₁ h₂ h₃ hn
  have hn' : 2 ≤ (n : ℝ) := by exact_mod_cast hn
  have hl : 0 < log n := Real.log_pos (by linarith)
  constructor
  · linarith [hK n, psi_le_primeCounting_mul_log n, (by positivity : 0 ≤ C*n)]
  · have he := primeCounting_eq_theta_div_log_add_integral hn'
    rw [floor_natCast] at he
    rw [norm_of_nonneg (by positivity : (0:ℝ) ≤ (n : ℝ)/log n), ← mul_div_assoc] at h₃
    have hi := (le_norm_self _).trans h₃
    have ht := (theta_le_psi n).trans (hP n)
    apply (le_div_iff₀ hl).mp
    rw [he]
    refine le_trans (add_le_add (div_le_div_of_nonneg_right ht hl.le) hi) ?_
    rw [← add_div]
    apply div_le_div_of_nonneg_right _ hl.le
    linarith

theorem pow_log_small (d : ℕ) {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, (log n)^d ≤ ε*n := by
  have ht := (tendsto_natCast_atTop_atTop (R := ℝ)).eventually
    ((Real.isLittleO_pow_log_id_atTop (n := d)).bound he)
  filter_upwards [ht] with n hn
  rw [id_eq, norm_of_nonneg (by positivity : (0:ℝ) ≤ n)] at hn
  exact (le_norm_self _).trans hn

theorem log_close :
    ∀ᶠ n : ℕ in atTop, ∀ k : ℕ, (n : ℝ) ≤ k * log n ^ 2 → k ≤ 4*n →
      0.999 * log n ≤ log k ∧ log k ≤ 1.001 * log n := by
  have ht := Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ))
  have hl := ht.eventually (Real.isLittleO_log_id_atTop.bound (by norm_num : (0:ℝ) < 0.0005))
  filter_upwards [ht.eventually (eventually_ge_atTop (1000 * log 4)),
    hl, eventually_gt_atTop 1] with n hn hln hn1
  change 1000 * log 4 ≤ log n at hn
  have hp : 0 < log n := Real.log_pos (by exact_mod_cast hn1)
  have hll : log (log n) ≤ 0.0005 * log n := by
    refine (le_norm_self _).trans ?_
    simpa only [id_eq, Function.comp_apply, norm_of_nonneg hp.le] using hln
  intro k hk hk'
  have hpn : 0 < (n:ℝ) := by positivity
  have hpk : 0 < (k:ℝ) := pos_of_mul_pos_left (hpn.trans_le hk) (by positivity)
  have h₁ := Real.log_le_log hpn hk
  have h₂ := Real.log_le_log hpk (show (k:ℝ) ≤ 4*n by exact_mod_cast hk')
  rw [Real.log_mul hpk.ne' (by positivity), Real.log_pow] at h₁
  rw [Real.log_mul (by norm_num) hpn.ne'] at h₂
  norm_num at h₁
  constructor <;> linarith


theorem uniform_pi :
    ∀ᶠ n : ℕ in atTop, ∀ k : ℕ, (n : ℝ) ≤ k * log n ^ 2 → k ≤ 4*n →
      0.997*C*k ≤ (primeCounting k : ℝ) * log n ∧
      (primeCounting k : ℝ) * log n ≤ 1.175*C*k := by
  obtain ⟨M,hM⟩ := eventually_atTop.mp pi_sandwich
  filter_upwards [pow_log_small 2 (show 0 < 1/((M:ℝ)+1) by positivity), log_close,
    eventually_gt_atTop 0] with n hsmall hclose hn
  intro k h hk
  have hm : M ≤ k := by
    have hh := h.trans (mul_le_mul_of_nonneg_left hsmall (Nat.cast_nonneg k))
    have he : (n : ℝ) ≤ k*n / (M+1 : ℝ) := by
      apply hh.trans_eq
      ring
    rw [le_div_iff₀ (by positivity)] at he
    have he' : (M:ℝ) ≤ k := by
      apply le_of_mul_le_mul_right _ (by positivity : (0:ℝ) < n)
      linarith [Nat.cast_nonneg (α := ℝ) n]
    exact_mod_cast he'
  obtain ⟨hlo,hhi⟩ := hM k hm
  obtain ⟨hl,hu⟩ := hclose k h hk
  have hc := Cpos
  have hp := Nat.cast_nonneg (α := ℝ) (primeCounting k)
  have hx : 0 ≤ C*k := by positivity
  constructor
  · linarith only [hx, hlo, mul_le_mul_of_nonneg_left hu hp]
  · linarith only [hx, hhi, mul_le_mul_of_nonneg_left hl hp]

theorem uniform_f :
    ∀ᶠ n : ℕ in atTop, ∀ t : ℕ, n ≤ t → t ≤ 2*n →
      0.819*C*t ≤ (intervalCount t : ℝ) * log n ∧
      (intervalCount t : ℝ) * log n ≤ 1.353*C*t ∧
      (n : ℝ) ≤ intervalCount t * log n ^ 2 := by
  have hc := Cpos
  have ht := Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ))
  filter_upwards [uniform_pi, ht.eventually (eventually_ge_atTop 1),
    ht.eventually (eventually_ge_atTop (1/(0.819*C)))] with n h hn hn'
  change 1 ≤ log n at hn
  change 1 / (0.819*C) ≤ log n at hn'
  have haux : ∀ k : ℕ, n ≤ k → (n : ℝ) ≤ k * log n ^ 2 := by
    intro k hk
    have hnk : (n : ℝ) ≤ k := by exact_mod_cast hk
    exact hnk.trans (le_mul_of_one_le_right (by positivity) (one_le_pow₀ hn))
  intro t hnt htn
  obtain ⟨l₁,u₁⟩ := h t (haux t hnt) (by omega)
  obtain ⟨l₂,u₂⟩ := h (2*t) (haux _ (by omega)) (by omega)
  push_cast at l₂ u₂
  have he : (intervalCount t : ℝ) = (primeCounting (2*t) : ℝ) - primeCounting t :=
    Nat.cast_sub (monotone_primeCounting (show t ≤ 2*t by omega))
  have hl : 0.819*C*t ≤ (intervalCount t : ℝ)*log n := by
    rw [he]
    linarith only [l₂, u₁]
  refine ⟨hl, by rw [he]; linarith only [l₁,u₂], ?_⟩
  rw [div_le_iff₀ (by positivity)] at hn'
  have hnt' : (n : ℝ) ≤ t := by exact_mod_cast hnt
  linarith only [hnt', mul_le_mul_of_nonneg_right hn' (Nat.cast_nonneg (α := ℝ) t),
    mul_le_mul_of_nonneg_right hl (show 0 ≤ log n by linarith)]

theorem uniform_levels :
    ∀ᶠ n : ℕ in atTop, 0.04*C^2*n + (primeCounting (intervalCount n) : ℝ) * log n ^ 2 ≤
      (primeCounting (intervalCount (2*n)) : ℝ) * log n ^ 2 := by
  filter_upwards [uniform_pi, uniform_f, eventually_gt_atTop 1] with n h hf hn
  have hu (t : ℕ) : intervalCount t ≤ 2*t := by
    have hπ : primeCounting (2*t) ≤ 2*t := by
      rw [← primesLE_card_eq_primeCounting]
      have hh : (2*t).primesLE ⊆ Icc 1 (2*t) := by
        intro p hp
        exact mem_Icc.mpr ⟨(mem_primesLE.mp hp).2.one_le, (mem_primesLE.mp hp).1⟩
      simpa using card_le_card hh
    unfold intervalCount
    omega
  obtain ⟨_, h₁, hb₁⟩ := hf n le_rfl (by omega)
  obtain ⟨h₂, _, hb₂⟩ := hf (2*n) (by omega) le_rfl
  have hsmall := (h _ hb₁ ((hu n).trans (by omega))).2
  have hlarge := (h _ hb₂ ((hu (2*n)).trans (by omega))).1
  have hl : 0 ≤ log n := (Real.log_pos (by exact_mod_cast hn)).le
  have hc := Cpos
  push_cast at h₂
  linarith only [mul_le_mul_of_nonneg_right hsmall hl, mul_le_mul_of_nonneg_right hlarge hl,
    mul_le_mul_of_nonneg_left h₁ hc.le, mul_le_mul_of_nonneg_left h₂ hc.le,
    (by positivity : 0 ≤ C^2*n)]

end
end A239428.Sharp
