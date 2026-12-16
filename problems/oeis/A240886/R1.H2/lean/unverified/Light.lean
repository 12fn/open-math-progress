import Theta
import Sieve
import Oct18end
import Count
import SeedCheck
import TestTable

namespace TernaryBound

lemma trinum_zero (k : ℕ) : trinum k 0 = 0 := by
  induction k with
  | zero => rfl
  | succ k ih => simp [trinum, ih]

lemma trinum_bound (k : ℕ) {i : ℕ} (hi : i ≤ 1800) :
    trinum k i ≤ 310000 * 3^k := by
  induction k generalizing i with
  | zero => simpa [trinum] using small_seed hi
  | succ k ih =>
    rw [trinum, pow_succ, ← mul_assoc]
    have h₁ := ih (i := i-1) (by omega)
    have h₂ := ih (i := i-2) (by omega)
    have h₃ := ih hi
    omega

set_option maxRecDepth 5000 in
lemma table_lane {k : ℕ} (hk : k ≤ 744) (i : ℕ) (hi : i ≤ 1800) :
    lane rad (table k) i = trinum k i := by
  have hr : 310000 < rad := by decide +kernel
  have hp : 0 < rad := by decide +kernel
  induction k generalizing i with
  | zero =>
    rw [table, pow_zero, mul_one, lane_pack hr (by decide) (by omega), zero_add, trinum]
  | succ k ih =>
    have hi' := ih (by omega)
    let z := table k
    have hz : lane rad z 0 = 0 := (hi' 0 (by decide)).trans (trinum_zero k)
    have hz' : lane rad (rad*z) 0 = 0 := (lane_mul hp hz 0).trans hz
    have hstep (j : ℕ) (hj : j ≤ 1800) :
        lane rad z j + lane rad (rad*z) j + lane rad (rad*(rad*z)) j < rad := by
      rw [lane_mul hp hz' j, lane_mul hp hz, lane_mul hp hz]
      change lane rad (table k) j + lane rad (table k) (j-1) +
        lane rad (table k) (j-1-1) < _
      rw [hi' j hj, hi' _ (by omega), hi' _ (by omega)]
      have s := trinum_bound (k+1) hj
      rw [trinum] at s
      exact s.trans_lt ((Nat.mul_le_mul_left 310000 (Nat.pow_le_pow_right (by decide) hk)).trans_lt
        (by decide +kernel : 310000*3^744 < rad))
    have h₁ (j : ℕ) (hj : j ≤ 1800) :
        lane rad (z+rad*z) j = lane rad z j + lane rad (rad*z) j := by
      apply lane_add
      intro u hu
      exact lt_of_le_of_lt (Nat.le_add_right _ _) (hstep u (hu.trans hj))
    have he : table (k+1) = z + rad*z + rad*(rad*z) := by
      unfold z table
      rw [pow_succ]
      ring
    rw [he, lane_add (by
      intro u hu
      rw [h₁ u (hu.trans hi)]
      exact hstep u (hu.trans hi)), h₁ i hi, lane_mul hp hz',
      lane_mul hp hz, lane_mul hp hz]
    unfold z
    rw [hi' _ hi, hi' _ (by omega), hi' _ (by omega)]
    rfl

end TernaryBound

namespace TernaryBound
open Finset

lemma record_ok {x : ℕ} (hx : x ≤ 1800) :
    100 * trinum 744 x * 8^1500 * 7^x ≤ 23 * 169^750 * 8^x := by
  have h := List.all_eq_true.mp valid_record x (List.mem_range.mpr (by omega))
  have he : record x = trinum 744 x := by
    rw [record, Nat.shiftRight_eq_div_pow, pow_mul, ← table_lane (by decide) x hx]
    rfl
  rw [check_record, decide_eq_true_eq, he] at h
  exact h

lemma as_rational {u x k : ℕ}
    (h : 100 * u * 8^(2*k) * 7^x ≤ 23 * 169^k * 8^x) :
    (u:ℚ) * (8/7 : ℚ)^(2*k) ≤ (23/100 : ℚ)*(169/49 : ℚ)^k * (8/7 : ℚ)^x := by
  have h' : (100:ℚ)*u*8^(2*k)*7^x ≤ 23*169^k*8^x := by exact_mod_cast h
  rw [div_pow, div_pow, div_pow, pow_mul 7 2 k, show (7:ℚ)^2 = 49 by norm_num]
  field_simp
  linarith only [h']

lemma trinum_rat {v c : ℕ} (hi : v+1500-c ≤ 1800) :
    (trinum 744 (v+1500-c) : ℚ) ≤
      23/100 * (169/49 : ℚ)^750 / (8/7 : ℚ)^c * (8/7 : ℚ)^v := by
  by_cases hc : v+1500 ≤ c
  · rw [Nat.sub_eq_zero_of_le hc, trinum_zero, Nat.cast_zero]
    positivity
  · have e := as_rational (k := 750) (record_ok hi)
    rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
    have h := mul_le_mul_of_nonneg_right e (by positivity : 0 ≤ (8/7:ℚ)^c)
    rw [mul_assoc _ ((8/7:ℚ)^(v+1500-c)), ← pow_add, Nat.sub_add_cancel (by omega),
        pow_add] at h
    change (trinum 744 (v+1500-c) : ℚ) * (8/7:ℚ)^1500 * (8/7:ℚ)^c ≤ _ at h
    apply le_of_mul_le_mul_right _ (by positivity : 0 < (8/7:ℚ)^1500)
    rw [mul_assoc, mul_comm ((8/7:ℚ)^c), ← mul_assoc, mul_assoc _ ((8/7:ℚ)^v)]
    exact h

end TernaryBound

namespace TernaryBound
open Finset OMA.S_oeis_a240886 OMA.R_oeis_a240886_R1

theorem base_le (a x : ℕ) : (∑ i ∈ range 729, baseTerm a x i) ≤ seed x := by
  have h := List.all_eq_true.mp smallRows (a%70) (List.mem_range.mpr (Nat.mod_lt _ (by decide)))
  rw [smallRow, Bool.and_eq_true, decide_eq_true_eq, ← List.sum_toFinset _ List.nodup_range,
      List.toFinset_range] at h
  have per (i : ℕ) : baseTerm a x i = baseTerm (a%70) x i := by
    have hp : (729*a+i)%210 = (729*(a%70)+i)%210 := by omega
    unfold baseTerm
    simp only [Nat.gcd_rec 210 (729*a+i), Nat.gcd_rec 210 (729*(a%70)+i), hp]
  simp_rw [per]
  have sm (u : ℕ) (hu : u ≤ 12) : (∑ i ∈ range 729, baseTerm (a%70) u i) ≤ seed u := by
    have s := of_decide_eq_true (List.all_eq_true.mp h.2 u (List.mem_range.mpr (by omega)))
    rwa [← List.sum_toFinset _ List.nodup_range, List.toFinset_range] at s
  by_cases small : x ≤ 12
  · exact sm _ small
  · have e (i : ℕ) : baseTerm (a%70) x i =
        baseTerm (a%70) 12 i + unitTerm (a%70) i * (x-12) := by
      unfold baseTerm unitTerm
      split <;> simp <;> omega
    simp_rw [e]
    rw [sum_add_distrib, ← sum_mul]
    have r := add_le_add (sm 12 le_rfl) (Nat.mul_le_mul_right (x-12) h.1)
    rw [show seed 12 = 1098 by rfl] at r
    rw [seed, if_pos (by omega : 12 ≤ x)]
    exact r

def extraDigit (c n : ℕ) := if Nat.gcd 210 n = 1 then (Nat.digits 3 n).sum - c else 0

def window (c b a : ℕ) := ∑ i ∈ range b, extraDigit c (b*a+i)

lemma window_base (c a : ℕ) : window c 729 a ≤ seed ((Nat.digits 3 a).sum + 12 - c) := by
  refine le_trans ?_ (base_le a _)
  unfold window
  apply sum_le_sum
  intro i hi
  have h := wt_block 6 a i (mem_range.mp hi)
  unfold wt at h
  rw [← pow_add] at h
  have dig : (Nat.digits 3 (729*a+i)).sum = (Nat.digits 3 a).sum + (Nat.digits 3 i).sum :=
    (pow_right_strictMono₀ (by norm_num : (1:ℚ)<8/7)).injective h
  unfold extraDigit baseTerm
  rw [dig]
  split <;> omega

lemma window_next (c b a : ℕ) :
    window c (b*3) a = window c b (3*a) + window c b (3*a+1) + window c b (3*a+2) := by
  unfold window
  rw [show b*3=b+b+b by omega, sum_range_add, sum_range_add, add_mul, add_mul]
  congr 1
  · congr 1
    · apply sum_congr rfl; intro i _; ring_nf
    · apply sum_congr rfl; intro i _; ring_nf
  · apply sum_congr rfl; intro i _; ring_nf

theorem window_le (j c a : ℕ) :
    window c (3^(6+j)) a ≤ trinum j ((Nat.digits 3 a).sum + 2*(6+j) - c) := by
  induction j generalizing a with
  | zero => exact window_base c a
  | succ j ih =>
    rw [← add_assoc, pow_succ, window_next, trinum]
    have h (d : ℕ) (hd : d < 3) := ih (3*a+d)
    have h₀ := h 0 (by decide)
    have h₁ := h 1 (by decide)
    have h₂ := h 2 (by decide)
    rw [Nat.add_comm (3*a), digit_append a 0 (by decide), zero_add, zero_add] at h₀
    rw [show (Nat.digits 3 (3*a+1)).sum = 1+(Nat.digits 3 a).sum by
        rw [add_comm, digit_append a 1 (by decide)]] at h₁
    rw [show (Nat.digits 3 (3*a+2)).sum = 2+(Nat.digits 3 a).sum by
        rw [add_comm, digit_append a 2 (by decide)]] at h₂
    let v := (Nat.digits 3 a).sum
    rw [show v + 2*(6+j+1) - c = 2+v+2*(6+j)-c by omega,
        show 2+v+2*(6+j)-c-1 = 1+v+2*(6+j)-c by omega,
        show 2+v+2*(6+j)-c-2 = v+2*(6+j)-c by omega]
    dsimp [v]
    omega

end TernaryBound

namespace TernaryBound
open Finset OMA.S_oeis_a240886 OMA.R_oeis_a240886_R1

lemma excess_sum {m w c : ℕ} (hw : w ≤ 1800) (hw' : 750 ≤ w)
    (hc : w ≤ c) (hm : m ≤ 3^(w-750)) :
    ((∑ i ∈ range (3^750*m), extraDigit c i : ℕ) : ℚ) ≤
      23/100 * (169/49 : ℚ)^750 / (8/7 : ℚ)^c * mass m := by
  induction m with
  | zero => simp [mass]
  | succ m ih =>
    rw [Nat.mul_succ, sum_range_add, Nat.cast_add, mass_step, mul_add]
    refine add_le_add (ih (by omega)) ?_
    have sm := s_le (show m < 3^(w-750) by omega)
    have bound : (Nat.digits 3 m).sum+1500-c ≤ 1800 := by omega
    refine le_trans ?_ (trinum_rat bound)
    exact Nat.cast_le.mpr (window_le 744 c m)

lemma rounded {b n t : ℕ} (hb : 0 < b) (hn : n ≤ b*t) :
    ∃ m, n ≤ b*m ∧ b*m ≤ n+b ∧ m ≤ t := by
  refine ⟨(n+b-1)/b, ?_, ?_, ?_⟩
  · have h := Nat.lt_mul_div_succ (n+b-1) hb
    rw [Nat.mul_succ] at h
    omega
  · exact (Nat.mul_div_le _ _).trans (by omega)
  · rw [Nat.div_le_iff_le_mul hb, mul_comm t b]
    omega

lemma recombine (w k m c : ℕ) (hk : k ≤ w) :
    23/100 * (169/49 : ℚ)^k / (8/7 : ℚ)^c * (m * (169/147 : ℚ)^(w-k)) =
    23/100 * (3^k*m : ℚ) * ((169/147 : ℚ)^w / (8/7 : ℚ)^c) := by
  rw [show (169/49 : ℚ) = 3*(169/147) by norm_num, mul_pow,
      show (169/147 : ℚ)^w = (169/147)^k * (169/147)^(w-k) by
        rw [← pow_add, Nat.add_sub_of_le hk]]
  ring

lemma smooth_prefix {w n c : ℕ} (hw : 750 ≤ w) (hu : w ≤ 1800)
    (hc : w ≤ c) (hn : n ≤ 3^w) :
    ((∑ i ∈ range n, extraDigit c i : ℕ) : ℚ) ≤
      23/100 * ((n:ℚ)+3^750) * ((169/147 : ℚ)^w / (8/7 : ℚ)^c) := by
  have h : n ≤ 3^750 * 3^(w-750) := by rw [← pow_add, Nat.add_sub_of_le hw]; exact hn
  obtain ⟨m,lo,hi,hm⟩ := rounded (by positivity) h
  have hi' : (3:ℚ)^750*m ≤ (n:ℚ)+3^750 := by exact_mod_cast hi
  calc
    _ ≤ ((∑ i ∈ range (3^750*m), extraDigit c i : ℕ) : ℚ) :=
      Nat.cast_le.mpr (sum_le_sum_of_subset (range_mono lo))
    _ ≤ _ := excess_sum hu hw hc hm
    _ ≤ 23/100 * (169/49 : ℚ)^750 / (8/7 : ℚ)^c * (m * (169/147 : ℚ)^(w-750)) :=
      mul_le_mul_of_nonneg_left (mass_prefix _ _ hm) (by positivity)
    _ = _ := recombine w 750 m c hw
    _ ≤ _ := by gcongr

theorem primes_excess (n c : ℕ) (hc : 10 ≤ c) :
    digitSumPrimesBelow n ≤ ((range n).filter Nat.Prime).card*c +
    ∑ i ∈ range n, extraDigit c i := by
  let ps := (range n).filter Nat.Prime
  calc
    _ ≤ ∑ i ∈ ps, (c + extraDigit c i) := by
      apply sum_le_sum
      intro i hi
      have hp := (mem_filter.mp hi).2
      by_cases h : i ∣ 210
      · have sm := Nat.le_of_dvd (by decide : 0 < 210) h
        have hs := (s_le (w := 5) (n := i) (by norm_num; omega)).trans hc
        omega
      · have e : Nat.gcd 210 i = 1 := (hp.coprime_iff_not_dvd.mpr h).symm
        rw [extraDigit, if_pos e]
        omega
    _ ≤ _ := by
      rw [sum_add_distrib, sum_const, smul_eq_mul]
      exact Nat.add_le_add_left (sum_le_sum_of_subset (filter_subset _ _)) _

end TernaryBound

namespace TernaryBound
open Real Chebyshev MeasureTheory Finset
lemma count_medium (ht : ThetaBound) {x w : ℝ} (hw : 819 ≤ w) (hu : w ≤ 1800)
    (hx : 10^18 ≤ x) (hlog : 1.0972*w ≤ log x) :
    (Nat.primeCounting ⌊x⌋₊ : ℝ) * w ≤ 0.918*x := by
  let b := x / 10^9
  have hx2 : 2 ≤ x := by linarith
  have hb : 450000000 ≤ b := by dsimp [b]; linarith
  have hb2 : 2 ≤ b := by linarith
  have hbx : b ≤ x := by dsimp [b]; linarith
  have hw0 : 0 < w := by linarith
  have hx0 : 0 < x := by linarith
  have hs : log (10:ℝ) ≤ 3 := by
    have hx' := log_le_log (by norm_num) (show (10:ℝ) ≤ 2^4 by norm_num)
    rw [log_pow] at hx'
    push_cast at hx'
    linarith [Real.log_two_lt_d9]
  have hlb : 1.06*w ≤ log b := by
    rw [show b = x / 10^9 from rfl, log_div (ne_of_gt hx0) (by norm_num), log_pow]
    push_cast
    linarith
  have piece₁ := integral_cap (a := 2) le_rfl hb2 (c := 4) (by
    intro t ht'
    have tt := ht'.1
    have lt := (Real.log_two_gt_d9.trans_le (log_le_log (by norm_num) tt))
    have lt2 : 0.4 ≤ log t ^ 2 := by nlinarith
    have l4 : log 4 ≤ 1.6 := by
      rw [show (4:ℝ) = 2^2 by norm_num, log_pow]
      push_cast
      linarith [Real.log_two_lt_d9]
    have tp : 0 < t := by linarith
    apply (div_le_iff₀ (by have : 0 < log t := (by linarith); positivity)).mpr
    exact (theta_le_log4_mul_x tp.le).trans (by nlinarith [mul_le_mul_of_nonneg_left lt2 tp.le]))
  have piece₂ := integral_cap hb2 hbx (c := 0.0012/w) (by
    intro t ht'
    have tlo := ht'.1
    have tp : 0 < t := by linarith
    have lt := hlb.trans (log_le_log (by linarith) tlo)
    have lt2 : 838*w ≤ log t ^ 2 := by
      nlinarith [sq_le_sq₀ (by positivity : 0 ≤ 1.06*w) (by linarith : 0 ≤ log t) |>.mpr lt]
    have hθ := (abs_le.mp (ht t (hb.trans tlo))).2
    apply (div_le_div_iff₀ (by have : 0 < log t := (by linarith); positivity) hw0).mpr
    nlinarith only [mul_pos tp hw0, mul_le_mul_of_nonneg_left lt2 tp.le,
      mul_le_mul_of_nonneg_right hθ hw0.le])
  have intg (a t : ℝ) (h₂ : 2 ≤ a) (ha : a ≤ t) :
      IntervalIntegrable (fun z => theta z / (z * log z ^ 2)) volume a t := by
    apply intervalIntegrable_iff.mpr
    rw [Set.uIoc_of_le ha, ← integrableOn_Icc_iff_integrableOn_Ioc]
    exact (integrableOn_theta_div_id_mul_log_sq t).mono_set (Set.Icc_subset_Icc h₂ le_rfl)
  rw [primeCounting_eq_theta_div_log_add_integral hx2,
    ← intervalIntegral.integral_add_adjacent_intervals (intg 2 b le_rfl hb2) (intg b x hb2 hbx)]
  have first : theta x / log x * w ≤ 0.91679*x := by
    rw [div_mul_eq_mul_div, div_le_iff₀ (by linarith : 0 < log x)]
    have hθ := (abs_le.mp (ht x (by linarith))).2
    nlinarith only [mul_le_mul_of_nonneg_left hlog hx0.le,
      mul_le_mul_of_nonneg_right hθ hw0.le, mul_pos hx0 hw0]
  have m₁ : (b-2)*4*w ≤ 0.00001*x := by
    dsimp [b]
    nlinarith [mul_le_mul_of_nonneg_left hu hx0.le]
  have m₂ : (x-b)*(0.0012/w)*w ≤ 0.0012*x := by
    rw [mul_assoc, div_mul_cancel₀ _ hw0.ne']
    linarith
  linarith only [first, (mul_le_mul_of_nonneg_right piece₁ hw0.le).trans m₁,
    (mul_le_mul_of_nonneg_right piece₂ hw0.le).trans m₂]

lemma card_medium (ht : ThetaBound) {w n : ℕ} (hw : 819 ≤ w) (hu : w ≤ 1800)
    (hn : 3^(w-1) ≤ n) :
    (((range n).filter Nat.Prime).card : ℚ) * w ≤ 918/1000*n := by
  have n₀ : 10^18 ≤ n := (show 10^18 ≤ 3^40 by decide).trans
    ((Nat.pow_le_pow_right (by decide) (show 40 ≤ w-1 by omega)).trans hn)
  have lo : (819 : ℝ) ≤ w := by exact_mod_cast hw
  have hi : (w : ℝ) ≤ 1800 := by exact_mod_cast hu
  have l := log_le_log (show (0:ℝ) < 3^(w-1) by positivity)
    (show (3:ℝ)^(w-1) ≤ n by exact_mod_cast hn)
  rw [log_pow, Nat.cast_sub (by omega : 1 ≤ w), Nat.cast_one] at l
  have hlog : 1.0972*(w:ℝ) ≤ log n := by
    nlinarith only [l, lo, mul_le_mul_of_nonneg_left Real.log_three_gt_d9.le
      (show 0 ≤ (w:ℝ)-1 by linarith)]
  have pc := count_medium ht lo hi (by exact_mod_cast n₀) hlog
  rw [Nat.floor_natCast] at pc
  have hcard : ((range n).filter Nat.Prime).card ≤ n.primeCounting := by
    change n.primesBelow.card ≤ _
    rw [Nat.primesBelow_card_eq_primeCounting']
    exact Nat.monotone_primeCounting' (Nat.le_succ _)
  have result : (((range n).filter Nat.Prime).card : ℝ) * w ≤ 918/1000*n :=
    (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hcard) (Nat.cast_nonneg w)).trans
      (by linarith only [pc])
  have nat : 1000 * (((range n).filter Nat.Prime).card * w) ≤ 918*n := by
    exact_mod_cast (show (1000:ℝ)*(((range n).filter Nat.Prime).card * (w:ℝ)) ≤ 918*n by linarith only [result])
  have rat : (1000:ℚ)*(((range n).filter Nat.Prime).card * (w:ℚ)) ≤ 918*n := by exact_mod_cast nat
  linarith only [rat]

end TernaryBound

namespace TernaryBound
open Finset OMA.S_oeis_a240886 OMA.R_oeis_a240886_R1

lemma medium_decay {w : ℕ} (hw : 819 ≤ w) :
    (169/168 : ℚ)^w / (8/7 : ℚ)^(w/13) ≤ 31/1000 := by
  have split : w = 13 * (w/13) + w%13 := by omega
  have small : (169/168 : ℚ)^13 / (8/7) ≤ 9452/10000 := by norm_num
  have rem : (169/168 : ℚ)^(w%13) ≤ 1074/1000 := by
    calc
      _ ≤ (169/168 : ℚ)^12 := pow_le_pow_right₀ (by norm_num) (by omega)
      _ ≤ _ := by norm_num
  calc
    _ = ((169/168 : ℚ)^13 / (8/7))^(w/13) * (169/168 : ℚ)^(w%13) := by
      nth_rw 1 [split]
      rw [pow_add, pow_mul, div_pow ((169/168 : ℚ)^13) _ (w/13)]
      ring
    _ ≤ (9452/10000 : ℚ)^63 * (1074/1000) := by
      apply mul_le_mul _ rem (by positivity) (by positivity)
      exact (pow_le_pow_left₀ (by norm_num) small _).trans
        (pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega))
    _ ≤ _ := by norm_num


theorem ratio_medium (ht : ThetaBound) {w n : ℕ} (hw : 819 ≤ w) (hu : w ≤ 1800)
    (low : 3^(w-1) ≤ n) (high : n ≤ 3^w) :
    257 * digitSumPrimesBelow n < 256 * n := by
  have hn : 1000 * 3^750 ≤ n :=
    (show 1000 * 3^750 ≤ 3^757 by decide +kernel).trans
    ((Nat.pow_le_pow_right (by decide) (show 757 ≤ w-1 by omega)).trans low)
  have h₀ : 0 < (n:ℚ) := Nat.cast_pos.mpr (lt_of_lt_of_le (by positivity) hn)
  have hn' : (1000:ℚ) * 3^750 ≤ n := by exact_mod_cast hn
  let c := w + w/13
  let k := ((range n).filter Nat.Prime).card
  have cut : (13:ℚ) * c ≤ 14 * (w:ℚ) := by
    exact_mod_cast (show 13*c ≤ 14*w by unfold c; omega)
  have bulk : (k:ℚ) * c ≤ 918/1000 * n * (14/13 : ℚ) := by
    have pc : (k:ℚ) * w ≤ 918/1000 * (n:ℚ) := card_medium ht hw hu low
    linarith only [pc, mul_le_mul_of_nonneg_left cut (Nat.cast_nonneg (α := ℚ) k)]
  have prim := (Nat.cast_le (α := ℚ)).mpr (primes_excess n c (by dsimp [c]; omega))
  rw [Nat.cast_add, Nat.cast_mul] at prim
  have moment := smooth_prefix (c := c) (by omega) hu (by dsimp [c]; omega) high
  have norm : (169/147 : ℚ)^w / (8/7 : ℚ)^c =
      (169/168 : ℚ)^w / (8/7 : ℚ)^(w/13) := by
    unfold c
    rw [pow_add, show (169/147 : ℚ) = 169/168 * (8/7) by norm_num, mul_pow]
    field_simp
  rw [norm] at moment
  have bound := prim.trans (add_le_add bulk
    (moment.trans (mul_le_mul_of_nonneg_left (medium_decay hw) (by positivity))))
  generalize (3:ℚ)^750 = t at hn' bound
  exact_mod_cast (show (257:ℚ) * digitSumPrimesBelow n < 256 * (n:ℚ) by
    linarith only [bound, hn', h₀])

set_option maxRecDepth 5000 in
theorem medium_blocks (ht : ThetaBound) {octave part : ℕ}
    (lo : 3^818 ≤ (257+part)*2^octave)
    (hi : (256+part)*2^octave < 3^1760) :
    digitSumPrimesBelow ((257+part)*2^octave) < (256+part)*2^octave := by
  let n := (257+part)*2^octave
  have he : n = (256+part)*2^octave + 2^octave := by unfold n; ring
  have pos : n ≠ 0 := by unfold n; positivity
  have hn : n < 3^1761 := by
    have hh : 2^octave ≤ (256+part)*2^octave := Nat.le_mul_of_pos_left _ (by omega)
    rw [show 1761 = 1760+1 by rfl, pow_succ]
    omega
  have wl : 818 ≤ Nat.log 3 n := (Nat.le_log_iff_pow_le (by decide) pos).mpr lo
  have wh : Nat.log 3 n < 1761 := (Nat.log_lt_iff_lt_pow (by decide) pos).mpr hn
  have ratio := ratio_medium ht (w := Nat.log 3 n + 1) (n := n) (by omega) (by omega)
    (by simpa using Nat.pow_log_le_self 3 pos) (Nat.lt_pow_succ_log_self (by decide) n).le
  have le : 256 * 2^octave ≤ (256+part)*2^octave :=
    Nat.mul_le_mul_right _ (by omega)
  change digitSumPrimesBelow n < _
  omega

end TernaryBound

namespace TernaryBound
open OMA.S_oeis_a240886 OMA.R_oeis_a240886_R1

theorem low_octaves (o p : ℕ) (lo : 16 ≤ o) (hi : o ≤ 18) (hp : p < 256) :
    digitSumPrimesBelow ((257+p)*2^o) < (256+p)*2^o := by
  interval_cases o
  · exact octave16 p hp
  · exact octave17 p hp
  · exact octave18 p hp

theorem high_octaves (o p : ℕ) (lo : 3^818 ≤ (257+p)*2^o)
    (hi : (256+p)*2^o < 3^1760) :
    digitSumPrimesBelow ((257+p)*2^o) < (256+p)*2^o :=
  medium_blocks A165660Compact.theta_large lo hi

def Middle : Prop :=
  ∀ o p : ℕ, 19 ≤ o → o ≤ 1288 → p < 256 →
    (o = 1288 → p ≤ 104) →
    digitSumPrimesBelow ((257+p)*2^o) < (256+p)*2^o

theorem close (mid : Middle) : H2 := by
  intro o p ho hp hi
  by_cases low : o ≤ 18
  · exact low_octaves o p ho low hp
  by_cases high : 3^818 ≤ (257+p)*2^o
  · exact high_octaves o p high hi
  have upper : o ≤ 1288 := by
    by_contra! huge
    exact high ((show 3^818 ≤ 257 * 2^1289 by decide +kernel).trans
      (Nat.mul_le_mul (Nat.le_add_right _ _) (Nat.pow_le_pow_right (by decide) huge)))
  apply mid o p (by omega) upper hp
  intro eq
  subst o
  by_contra! h
  exact high ((show 3^818 ≤ 362 * 2^1288 by decide +kernel).trans
    (Nat.mul_le_mul_right _ (by omega)))

end TernaryBound

namespace TernaryBound
open Finset Real HilbertDB.BrunTitchmarsh

def pcAP (r q N : ℕ) := ((range N).filter (fun j => (r+q*j).Prime)).card

theorem pcAP_bound (r q N z : ℕ) (hq : 1 ≤ q) (hz : 2 ≤ z) :
    (pcAP r q N : ℝ) ≤ z + (N:ℝ) / ((Nat.totient q:ℝ) / q * log z) + (z:ℝ)^2 := by
  let big := (range N).filter (fun j => (r+q*j).Prime ∧ z ≤ r+q*j)
  have sub : (range N).filter (fun j => (r+q*j).Prime) ⊆ range z ∪ big := by
    intro j hj
    obtain ⟨hj,hp⟩ := mem_filter.mp hj
    by_cases h : j < z
    · exact mem_union_left _ (mem_range.mpr h)
    · exact mem_union_right _ (mem_filter.mpr ⟨hj,hp,by nlinarith⟩)
  have ub : pcAP r q N ≤ z+big.card := by
    simpa [pcAP] using (card_le_card sub).trans (card_union_le _ _)
  have ub' : (pcAP r q N:ℝ) ≤ z+(big.card:ℝ) := by exact_mod_cast ub
  have qpos : q ≠ 0 := by omega
  have t := Nat.totient_pos.mpr (show 0 < q by omega)
  have hp : 0 < log z := log_pos (by exact_mod_cast (by omega : 1 < z))
  have G := totient_mul_log_le_selbergG z q (by omega) qpos
  have hi := (BTSharp.sifted_count_sharp r q N z hq hz).trans (add_le_add
    (div_le_div_of_nonneg_left (Nat.cast_nonneg _) (by positivity) G) le_rfl)
  rw [add_assoc]
  exact ub'.trans (add_le_add le_rfl hi)

lemma sieve_level {m N : ℕ} (lo : 150 ≤ m) (hi : m ≤ 500) (n : 3^(m-1) ≤ N) :
    ∃ z : ℕ, 2 ≤ z ∧ (m:ℝ) / 2 ≤ log z ∧
      ((z:ℝ) + (z:ℝ)^2)*m ≤ (N:ℝ)/100 := by
  let d := m/2-6
  have dh : 1 ≤ d := by dsimp [d]; omega
  refine ⟨3^d, (by exact Nat.one_lt_pow (by omega) (by decide)), ?_, ?_⟩
  · rw [Nat.cast_pow, Nat.cast_ofNat, log_pow]
    have h : (m:ℝ) ≤ 2*d+13 := by
      exact_mod_cast (show m ≤ 2*d+13 by dsimp [d]; omega)
    have h' : (150:ℝ) ≤ m := by exact_mod_cast lo
    linarith only [h,h', mul_le_mul_of_nonneg_left Real.log_three_gt_d9.le (Nat.cast_nonneg (α := ℝ) d)]
  · have h : (3^d + (3^d)^2) * m * 100 ≤ N := by
      have hs : 3^d ≤ (3^d)^2 := Nat.le_self_pow (by decide) _
      calc
        _ ≤ (2 * (3^d)^2) * 500 * 100 := by gcongr; omega
        _ ≤ (3^d)^2 * 3^11 := by omega
        _ = 3^(d*2+11) := by rw [pow_add, pow_mul]
        _ ≤ 3^(m-1) := Nat.pow_le_pow_right (by decide) (by dsimp [d]; omega)
        _ ≤ N := n
    rw [le_div_iff₀ (by norm_num : (0:ℝ)<100)]
    exact_mod_cast h

lemma progression_estimate {m N q : ℕ} {D : ℝ} (r : ℕ) (hq : 1 ≤ q)
    (hd : D * ((q.totient:ℝ)/q) = 2) (lo : 150 ≤ m) (hi : m ≤ 500)
    (n : 3^(m-1) ≤ N) : (pcAP r q N : ℝ) * m ≤ (D+0.01)*N := by
  obtain ⟨z,hz,hl,he⟩ := sieve_level lo hi n
  have ht := Nat.totient_pos.mpr (show 0 < q by omega)
  have hp : 0 < log z := log_pos (by exact_mod_cast (by omega : 1 < z))
  have cost : (N:ℝ) / ((q.totient:ℝ)/q * log z) * m ≤ D*N := by
    rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
    rw [show D*N*((q.totient:ℝ)/q * log z) = D*((q.totient:ℝ)/q)*N*log z by ring,hd]
    linarith only [mul_le_mul_of_nonneg_left hl (Nat.cast_nonneg (α := ℝ) N)]
  linarith only [he,cost,mul_le_mul_of_nonneg_right (pcAP_bound r q N z hq hz)
    (Nat.cast_nonneg (α := ℝ) m)]

end TernaryBound

namespace TernaryBound
open Finset OMA.S_oeis_a240886 OMA.R_oeis_a240886_R1

def digitExtra (u i : ℕ) := (Nat.digits 3 i).sum - u

theorem sum_rect {R : Type*} [AddCommMonoid R] (b M : ℕ) (f : ℕ → R) :
    ∑ i ∈ range (b*M), f i = ∑ a ∈ range M, ∑ j ∈ range b, f (b*a+j) := by
  induction M with
  | zero => simp
  | succ M ih => rw [Nat.mul_succ, sum_range_add, ih, sum_range_succ]

theorem digit_sep (k a j : ℕ) (hj : j < 3^k) :
    (Nat.digits 3 (3^k*a+j)).sum = (Nat.digits 3 a).sum + (Nat.digits 3 j).sum := by
  have h := wt_block k a j hj
  unfold wt at h
  rw [← pow_add] at h
  exact (pow_right_strictMono₀ (by norm_num : (1:ℚ)<8/7)).injective h

theorem sep_core {n k M : ℕ} (hn : n ≤ 3^k*M) (u v : ℕ) :
    digitSumPrimesBelow n ≤ ((range n).filter Nat.Prime).card * (u+v)
      + (∑ a ∈ range M, pcAP (3^k*a) 1 (3^k) * digitExtra u a)
      + (∑ j ∈ range (3^k), pcAP j (3^k) M * digitExtra v j) := by
  let e (i : ℕ) := (Nat.digits 3 i).sum - (u+v)
  let ps (m : ℕ) := (range m).filter Nat.Prime
  have h₁ : digitSumPrimesBelow n ≤ (ps n).card * (u+v) + ∑ i ∈ ps (3^k*M), e i := by
    calc
      _ ≤ ∑ i ∈ ps n, (u+v + e i) := sum_le_sum fun i _ => by dsimp [e]; omega
      _ ≤ _ := by
        rw [sum_add_distrib, sum_const, smul_eq_mul]
        exact Nat.add_le_add_left (sum_le_sum_of_subset (filter_subset_filter _ (range_mono hn))) _
  rw [add_assoc]
  refine h₁.trans (Nat.add_le_add_left ?_ _)
  have row (a : ℕ) : pcAP (3^k*a) 1 (3^k) * digitExtra u a =
      ∑ j ∈ range (3^k), if (3^k*a+j).Prime then digitExtra u a else 0 := by
    rw [← sum_filter, sum_const, smul_eq_mul]
    simp [pcAP]
  have col (j : ℕ) : pcAP j (3^k) M * digitExtra v j =
      ∑ a ∈ range M, if (3^k*a+j).Prime then digitExtra v j else 0 := by
    rw [← sum_filter, sum_const, smul_eq_mul]
    simp [pcAP, add_comm j]
  unfold ps
  rw [sum_filter, sum_rect]
  simp_rw [row, col]
  rw [sum_comm (s := range (3^k)) (t := range M), ← sum_add_distrib]
  refine sum_le_sum ?_
  intro a _
  rw [← sum_add_distrib]
  refine sum_le_sum ?_
  intro j hj
  unfold e digitExtra
  rw [digit_sep k a j (mem_range.mp hj)]
  split <;> omega

theorem row_bound {k : ℕ} (hk : 150 ≤ k) (hk' : k ≤ 500) (a : ℕ) :
    (pcAP (3^k*a) 1 (3^k):ℝ)*k ≤ 2.01*(3:ℝ)^k := by
  have h := progression_estimate (D := 2) (3^k*a) (q := 1) le_rfl (by norm_num)
    hk hk' (N := 3^k) (Nat.pow_le_pow_right (by decide) (by omega))
  push_cast at h
  linarith only [h]

theorem col_bound {h M k : ℕ} (hk : 0 < k) (hh : 150 ≤ h) (hh' : h ≤ 500)
    (hm : 3^(h-1) ≤ M) (j : ℕ) :
    (pcAP j (3^k) M:ℝ)*h ≤ 3.01*(M:ℝ) := by
  have e : (3:ℝ) * ((Nat.totient (3^k):ℝ)/(3^k:ℕ)) = 2 := by
    obtain ⟨t,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk.ne'
    rw [Nat.totient_prime_pow_succ (by decide : Nat.Prime 3)]
    norm_num [pow_succ]
    field_simp
    <;> ring
  have H := progression_estimate (D := 3) j (q := 3^k) (show 0 < 3^k by positivity) e hh hh' hm
  linarith only [H]

end TernaryBound

namespace TernaryBound
open Finset OMA.R_oeis_a240886_R1

def total (g : ℕ → ℕ) (n : ℕ) := ∑ i ∈ range n, g (Nat.digits 3 i).sum
def group3 (g : ℕ → ℕ) (s : ℕ) := g s + g (1+s) + g (2+s)
lemma total_step (g : ℕ → ℕ) (n : ℕ) :
    total g (n+1) = total g n + g (Nat.digits 3 n).sum := sum_range_succ _ _

lemma total_three (g : ℕ → ℕ) (q : ℕ) : total g (3*q) = total (group3 g) q := by
  induction q with
  | zero => simp [total]
  | succ q ih =>
    rw [Nat.mul_succ,total_step,total_step,total_step,ih,total_step]
    have h (d : ℕ) (hd : d < 3) : (Nat.digits 3 (3*q+d)).sum = d+(Nat.digits 3 q).sum :=
      by rw [add_comm,digit_append q d hd]
    have e := h 0 (by decide)
    simp only [add_zero,zero_add] at e
    rw [h 1 (by decide),h 2 (by decide),e,group3]
    omega

lemma mean_prefix (w n : ℕ) (g : ℕ → ℕ) (hg : Monotone g) (hn : n ≤ 3^w) :
    total g n * 3^w ≤ n * total g (3^w) := by
  induction w generalizing n g with
  | zero =>
    rw [pow_zero] at hn ⊢
    interval_cases n <;> simp [total]
  | succ w ih =>
    rw [pow_succ'] at hn ⊢
    rw [total_three]
    have hm : Monotone (group3 g) := by
      intro i j hij
      unfold group3
      gcongr <;> apply hg <;> omega
    obtain ⟨q,r,h,rfl⟩ : ∃ q r, r < 3 ∧ n = 3*q+r :=
      ⟨n/3,n%3,Nat.mod_lt _ (by decide),(Nat.div_add_mod _ _).symm⟩
    have hq := ih q _ hm (by omega)
    by_cases hr : r = 0
    · subst r
      rw [add_zero,total_three]
      linarith only [hq]
    have hq' := ih (q+1) _ hm (by omega)
    rw [total_step,group3] at hq'
    let s := (Nat.digits 3 q).sum
    have h₁ := Nat.mul_le_mul_right (3^w) (hg (by omega : s ≤ 1+s))
    have h₂ := Nat.mul_le_mul_right (3^w) (hg (by omega : 1+s ≤ 2+s))
    dsimp [s] at h₁ h₂
    have eq : (Nat.digits 3 (3*q)).sum = (Nat.digits 3 q).sum := by
      simpa using digit_append q 0 (by decide)
    rcases (show r=1 ∨ r=2 by omega) with rfl|rfl
    · rw [total_step, total_three, eq]
      linarith only [hq,hq',h₁,h₂]
    · rw [total_step, total_step, total_three, eq,Nat.add_comm (3*q) 1,digit_append q 1 (by decide)]
      linarith only [hq,hq',h₁,h₂]

end TernaryBound

namespace TernaryBound.Short
open Finset
def seed (x : ℕ) := x

def trinum : ℕ → ℕ → ℕ
  | 0, x => seed x
  | j+1, x => trinum j x + trinum j (x-1) + trinum j (x-2)

def pack (b : ℕ) : ℕ → ℕ → ℕ
  | 0, _ => 0
  | n+1, i => seed i + b*pack b n (i+1)

lemma small_seed {i : ℕ} (hi : i ≤ 410) : seed i ≤ 310000 := by unfold seed; omega

lemma lane_pack {b n i j : ℕ} (hb : 310000 < b) (h : i+n ≤ 411)
    (hj : j < n) : lane b (pack b n i) j = seed (i+j) := by
  induction n generalizing i j with
  | zero => omega
  | succ n ih =>
    have hs := lt_of_le_of_lt (small_seed (i := i) (by omega)) hb
    rw [pack]
    cases j with
    | zero => rw [lane_zero, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hs, add_zero]
    | succ j =>
      rw [lane_succ, Nat.add_mul_div_left _ _ (by omega), Nat.div_eq_of_lt hs, zero_add,
        ih (by omega) (by omega), show i+1+j=i+(j+1) by omega]

def rad : ℕ := 2^700
def table (k : ℕ) := pack rad 411 0 * (1+rad+rad^2)^k
lemma trinum_zero (k : ℕ) : trinum k 0 = 0 := by
  induction k with
  | zero => rfl
  | succ k ih => simp [trinum, ih]

lemma trinum_bound (k : ℕ) {i : ℕ} (hi : i ≤ 410) :
    trinum k i ≤ 310000 * 3^k := by
  induction k generalizing i with
  | zero => simpa [trinum] using small_seed hi
  | succ k ih =>
    rw [trinum, pow_succ, ← mul_assoc]
    have h₁ := ih (i := i-1) (by omega)
    have h₂ := ih (i := i-2) (by omega)
    have h₃ := ih hi
    omega

set_option maxRecDepth 5000 in
lemma table_lane {k : ℕ} (hk : k ≤ 410) (i : ℕ) (hi : i ≤ 410) :
    lane rad (table k) i = trinum k i := by
  have hr : 310000 < rad := by decide +kernel
  have hp : 0 < rad := by decide +kernel
  induction k generalizing i with
  | zero =>
    rw [table, pow_zero, mul_one, lane_pack hr (by decide) (by omega), zero_add, trinum]
  | succ k ih =>
    have hi' := ih (by omega)
    let z := table k
    have hz : lane rad z 0 = 0 := (hi' 0 (by decide)).trans (trinum_zero k)
    have hz' : lane rad (rad*z) 0 = 0 := (lane_mul hp hz 0).trans hz
    have hstep (j : ℕ) (hj : j ≤ 410) :
        lane rad z j + lane rad (rad*z) j + lane rad (rad*(rad*z)) j < rad := by
      rw [lane_mul hp hz' j, lane_mul hp hz, lane_mul hp hz]
      change lane rad (table k) j + lane rad (table k) (j-1) +
        lane rad (table k) (j-1-1) < _
      rw [hi' j hj, hi' _ (by omega), hi' _ (by omega)]
      have s := trinum_bound (k+1) hj
      rw [trinum] at s
      exact s.trans_lt ((Nat.mul_le_mul_left 310000 (Nat.pow_le_pow_right (by decide) hk)).trans_lt
        (by decide +kernel : 310000*3^410 < rad))
    have h₁ (j : ℕ) (hj : j ≤ 410) :
        lane rad (z+rad*z) j = lane rad z j + lane rad (rad*z) j := by
      apply lane_add
      intro u hu
      exact lt_of_le_of_lt (Nat.le_add_right _ _) (hstep u (hu.trans hj))
    have he : table (k+1) = z + rad*z + rad*(rad*z) := by
      unfold z table
      rw [pow_succ]
      ring
    rw [he, lane_add (by
      intro u hu
      rw [h₁ u (hu.trans hi)]
      exact hstep u (hu.trans hi)), h₁ i hi, lane_mul hp hz',
      lane_mul hp hz, lane_mul hp hz]
    unfold z
    rw [hi' _ hi, hi' _ (by omega), hi' _ (by omega)]
    rfl


def value (d x : ℕ) := (table d >>> (700*x)) % rad
def test (d : ℕ) : Bool :=
  decide (10000 * value d (d-10) ≤ 68 * d * 3^d ∧
          1000 * value d (d-13) ≤ 5 * d * 3^d)

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 8000 in
lemma tested : (List.range 176).all (fun i => test (i+235)) = true := by decide +kernel

theorem computed {d : ℕ} (lo : 235 ≤ d) (hi : d ≤ 410) :
    10000 * trinum d (d-10) ≤ 68*d*3^d ∧ 1000 * trinum d (d-13) ≤ 5*d*3^d := by
  have h := List.all_eq_true.mp tested (d-235) (List.mem_range.mpr (by omega))
  have e (x : ℕ) (hx : x ≤ 410) : value d x = trinum d x := by
    rw [value, Nat.shiftRight_eq_div_pow, pow_mul, ← table_lane hi x hx]
    rfl
  simp only [Nat.sub_add_cancel lo, test, decide_eq_true_eq, e (d-10) (by omega),
    e (d-13) (by omega)] at h
  exact h

end TernaryBound.Short

namespace TernaryBound
open Finset

theorem extra_exact (w x : ℕ) :
    (∑ i ∈ range (3^w), ((Nat.digits 3 i).sum+x-2*w)) = Short.trinum w x := by
  induction w generalizing x with
  | zero => simp [Short.trinum, Short.seed]
  | succ w ih =>
    rw [pow_succ, sum_rect, sum_range_succ, sum_range_succ, sum_range_succ, sum_range_zero,
      zero_add, Short.trinum]
    have blk (d : ℕ) (hd : d < 3) :
        (∑ i ∈ range (3^w), ((Nat.digits 3 (3^w*d+i)).sum+x-2*(w+1))) =
        Short.trinum w (x-(2-d)) := by
      have dd : (Nat.digits 3 d).sum = d := by interval_cases d <;> decide
      rw [← ih]
      apply sum_congr rfl
      intro i hi
      rw [digit_sep _ _ _ (mem_range.mp hi),dd]
      have := s_le (mem_range.mp hi)
      omega
    rw [blk 0 (by decide),blk 1 (by decide),blk 2 (by decide)]
    simp only [Nat.sub_zero, Nat.reduceSub]
    omega

lemma digit_mean {w n t C D : ℕ} (hn : n ≤ 3^w) (ht : t ≤ w)
    (h : D * Short.trinum w (w-t) ≤ C*w*3^w) :
    D * (∑ i ∈ range n, digitExtra (w+t) i) ≤ C*w*n := by
  let g := fun x : ℕ => x-(w+t)
  have mp := mean_prefix w n g (by intro x y h; dsimp [g]; omega) hn
  have he : total g (3^w) = Short.trinum w (w-t) := by
    rw [← extra_exact]
    apply sum_congr rfl
    intro i _
    dsimp [g]
    omega
  rw [he] at mp
  change D * total g n ≤ _
  apply le_of_mul_le_mul_right _ (show 0 < 3^w by positivity)
  linarith only [Nat.mul_le_mul_left D mp, Nat.mul_le_mul_left n h]

lemma mean_high {w n : ℕ} (lo : 235 ≤ w) (hi : w ≤ 410) (hn : n ≤ 3^w) :
    (∑ i ∈ range n, (digitExtra (w+10) i:ℝ)) ≤ 0.0068*w*n := by
  have h := digit_mean (t := 10) hn (by omega) (Short.computed lo hi).1
  have hr : (10000:ℝ)*(∑ i ∈ range n, (digitExtra (w+10) i:ℝ)) ≤ 68*w*n := by exact_mod_cast h
  linarith only [hr]

lemma mean_low {w : ℕ} (lo : 235 ≤ w) (hi : w ≤ 410) :
    (∑ i ∈ range (3^w), (digitExtra (w+13) i:ℝ)) ≤ 0.005*w*(3:ℝ)^w := by
  have h := digit_mean (t := 13) (n := 3^w) le_rfl (by omega) (Short.computed lo hi).2
  have hr : (1000:ℝ)*(∑ i ∈ range (3^w), (digitExtra (w+13) i:ℝ)) ≤ 5*w*(3:ℝ)^w := by
    exact_mod_cast h
  linarith only [hr]

end TernaryBound

namespace TernaryBound
open Real Chebyshev MeasureTheory Finset
lemma count_short (ht : ThetaBound) {x w : ℝ} (hw : 470 ≤ w) (hu : w ≤ 1800)
    (hx : 10^18 ≤ x) (hlog : 1.0962*w ≤ log x) :
    (Nat.primeCounting ⌊x⌋₊ : ℝ) * w ≤ 0.920*x := by
  let b := x / 10^9
  have hx2 : 2 ≤ x := by linarith
  have hb : 450000000 ≤ b := by dsimp [b]; linarith
  have hb2 : 2 ≤ b := by linarith
  have hbx : b ≤ x := by dsimp [b]; linarith
  have hw0 : 0 < w := by linarith
  have hx0 : 0 < x := by linarith
  have hs : log (10:ℝ) ≤ 3 := by
    have hx' := log_le_log (by norm_num) (show (10:ℝ) ≤ 2^4 by norm_num)
    rw [log_pow] at hx'
    push_cast at hx'
    linarith [Real.log_two_lt_d9]
  have hlb : 1.03*w ≤ log b := by
    rw [show b = x / 10^9 from rfl, log_div (ne_of_gt hx0) (by norm_num), log_pow]
    push_cast
    linarith
  have piece₁ := integral_cap (a := 2) le_rfl hb2 (c := 4) (by
    intro t ht'
    have tt := ht'.1
    have lt := (Real.log_two_gt_d9.trans_le (log_le_log (by norm_num) tt))
    have lt2 : 0.4 ≤ log t ^ 2 := by nlinarith
    have l4 : log 4 ≤ 1.6 := by
      rw [show (4:ℝ) = 2^2 by norm_num, log_pow]
      push_cast
      linarith [Real.log_two_lt_d9]
    have tp : 0 < t := by linarith
    apply (div_le_iff₀ (by have : 0 < log t := (by linarith); positivity)).mpr
    exact (theta_le_log4_mul_x tp.le).trans (by nlinarith [mul_le_mul_of_nonneg_left lt2 tp.le]))
  have piece₂ := integral_cap hb2 hbx (c := 0.0022/w) (by
    intro t ht'
    have tlo := ht'.1
    have tp : 0 < t := by linarith
    have lt := hlb.trans (log_le_log (by linarith) tlo)
    have lt2 : 457*w ≤ log t ^ 2 := by
      nlinarith [sq_le_sq₀ (by positivity : 0 ≤ 1.03*w) (by linarith : 0 ≤ log t) |>.mpr lt]
    have hθ := (abs_le.mp (ht t (hb.trans tlo))).2
    apply (div_le_div_iff₀ (by have : 0 < log t := (by linarith); positivity) hw0).mpr
    nlinarith only [mul_pos tp hw0, mul_le_mul_of_nonneg_left lt2 tp.le,
      mul_le_mul_of_nonneg_right hθ hw0.le])
  have intg (a t : ℝ) (h₂ : 2 ≤ a) (ha : a ≤ t) :
      IntervalIntegrable (fun z => theta z / (z * log z ^ 2)) volume a t := by
    apply intervalIntegrable_iff.mpr
    rw [Set.uIoc_of_le ha, ← integrableOn_Icc_iff_integrableOn_Ioc]
    exact (integrableOn_theta_div_id_mul_log_sq t).mono_set (Set.Icc_subset_Icc h₂ le_rfl)
  rw [primeCounting_eq_theta_div_log_add_integral hx2,
    ← intervalIntegral.integral_add_adjacent_intervals (intg 2 b le_rfl hb2) (intg b x hb2 hbx)]
  have first : theta x / log x * w ≤ 0.91779*x := by
    rw [div_mul_eq_mul_div, div_le_iff₀ (by linarith : 0 < log x)]
    have hθ := (abs_le.mp (ht x (by linarith))).2
    nlinarith only [mul_le_mul_of_nonneg_left hlog hx0.le,
      mul_le_mul_of_nonneg_right hθ hw0.le, mul_pos hx0 hw0]
  have m₁ : (b-2)*4*w ≤ 0.00001*x := by
    dsimp [b]
    nlinarith [mul_le_mul_of_nonneg_left hu hx0.le]
  have m₂ : (x-b)*(0.0022/w)*w ≤ 0.0022*x := by
    rw [mul_assoc, div_mul_cancel₀ _ hw0.ne']
    linarith
  linarith only [first, (mul_le_mul_of_nonneg_right piece₁ hw0.le).trans m₁,
    (mul_le_mul_of_nonneg_right piece₂ hw0.le).trans m₂]

lemma card_short (ht : ThetaBound) {w n : ℕ} (hw : 470 ≤ w) (hu : w ≤ 1800)
    (hn : 3^(w-1) ≤ n) :
    (((range n).filter Nat.Prime).card : ℚ) * w ≤ 920/1000*n := by
  have n₀ : 10^18 ≤ n := (show 10^18 ≤ 3^40 by decide).trans
    ((Nat.pow_le_pow_right (by decide) (show 40 ≤ w-1 by omega)).trans hn)
  have lo : (470 : ℝ) ≤ w := by exact_mod_cast hw
  have hi : (w : ℝ) ≤ 1800 := by exact_mod_cast hu
  have l := log_le_log (show (0:ℝ) < 3^(w-1) by positivity)
    (show (3:ℝ)^(w-1) ≤ n by exact_mod_cast hn)
  rw [log_pow, Nat.cast_sub (by omega : 1 ≤ w), Nat.cast_one] at l
  have hlog : 1.0962*(w:ℝ) ≤ log n := by
    nlinarith only [l, lo, mul_le_mul_of_nonneg_left Real.log_three_gt_d9.le
      (show 0 ≤ (w:ℝ)-1 by linarith)]
  have pc := count_short ht lo hi (by exact_mod_cast n₀) hlog
  rw [Nat.floor_natCast] at pc
  have hcard : ((range n).filter Nat.Prime).card ≤ n.primeCounting := by
    change n.primesBelow.card ≤ _
    rw [Nat.primesBelow_card_eq_primeCounting']
    exact Nat.monotone_primeCounting' (Nat.le_succ _)
  have result : (((range n).filter Nat.Prime).card : ℝ) * w ≤ 920/1000*n :=
    (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hcard) (Nat.cast_nonneg w)).trans
      (by linarith only [pc])
  have nat : 1000 * (((range n).filter Nat.Prime).card * w) ≤ 920*n := by
    exact_mod_cast (show (1000:ℝ)*(((range n).filter Nat.Prime).card * (w:ℝ)) ≤ 920*n by linarith only [result])
  have rat : (1000:ℚ)*(((range n).filter Nat.Prime).card * (w:ℚ)) ≤ 920*n := by exact_mod_cast nat
  linarith only [rat]

end TernaryBound

namespace TernaryBound
open Finset OMA.S_oeis_a240886

lemma rows {k h M : ℕ} (hk : 235 ≤ k) (kh : k ≤ h) (hk' : h ≤ k+1)
    (hh : h ≤ 410) (hm : M ≤ 3^h) :
    ((∑ a ∈ range M, pcAP (3^k*a) 1 (3^k) * digitExtra (h+10) a : ℕ):ℝ)
      ≤ 0.0138*(3:ℝ)^k*M := by
  have ko : (0:ℝ) < k := by exact_mod_cast (show 0 < k by omega)
  have ratio : (1000:ℝ)*h ≤ 1005*k := by
    exact_mod_cast (show 1000*h ≤ 1005*k by omega)
  have e := mean_high (w := h) (by omega) hh hm
  have es : (∑ i ∈ range M, (digitExtra (h+10) i:ℝ)) ≤ 0.00684*k*M := by
    linarith only [e,mul_le_mul_of_nonneg_right ratio (Nat.cast_nonneg (α := ℝ) M),
      mul_nonneg ko.le (Nat.cast_nonneg (α := ℝ) M)]
  push_cast
  apply le_of_mul_le_mul_right _ ko
  rw [sum_mul]
  calc
    _ ≤ ∑ a ∈ range M, 2.01*(3:ℝ)^k*digitExtra (h+10) a := by
      refine sum_le_sum fun a _ => ?_
      rw [mul_right_comm]
      exact mul_le_mul_of_nonneg_right (row_bound (by omega) (by omega) a) (Nat.cast_nonneg _)
    _ ≤ _ := by
      rw [← mul_sum]
      linarith only [mul_le_mul_of_nonneg_left es (by positivity : 0 ≤ (3:ℝ)^k),
        show 0 ≤ (3:ℝ)^k*k*M by positivity]

lemma cols {k h M : ℕ} (hk : 235 ≤ k) (kh : k ≤ h)
    (hh : h ≤ 410) (hm : 3^(h-1) ≤ M) :
    ((∑ j ∈ range (3^k), pcAP j (3^k) M * digitExtra (k+13) j : ℕ):ℝ)
      ≤ 0.0151*(3:ℝ)^k*M := by
  have ho : (0:ℝ) < h := by exact_mod_cast (show 0 < h by omega)
  have e := mean_low hk (by omega : k ≤ 410)
  have es : (∑ i ∈ range (3^k), (digitExtra (k+13) i:ℝ)) ≤ 0.005*h*(3:ℝ)^k :=
    e.trans (by gcongr)
  push_cast
  apply le_of_mul_le_mul_right _ ho
  rw [sum_mul]
  calc
    _ ≤ ∑ j ∈ range (3^k), 3.01*(M:ℝ)*digitExtra (k+13) j := by
      refine sum_le_sum fun j _ => ?_
      rw [mul_right_comm]
      exact mul_le_mul_of_nonneg_right (col_bound (by omega) (by omega) (by omega) hm j)
        (Nat.cast_nonneg _)
    _ ≤ _ := by
      rw [← mul_sum]
      linarith only [mul_le_mul_of_nonneg_left es (Nat.cast_nonneg (α := ℝ) M),
        show 0 ≤ (3:ℝ)^k*h*M by positivity]

lemma bulk_short (ht : ThetaBound) {n w : ℕ} (hw : 470 ≤ w) (hu : w ≤ 818)
    (hn : 3^(w-1) ≤ n) :
    ((((range n).filter Nat.Prime).card * (w+23) : ℕ) : ℝ) ≤ 0.966 * n := by
  let p := ((range n).filter Nat.Prime).card
  have e : (p:ℚ)*w ≤ 920/1000*n := card_short ht hw (by omega) hn
  have c : 1000*(p*w) ≤ 920*n := by
    exact_mod_cast (show (1000:ℚ)*(p*w) ≤ 920*n by linarith only [e])
  have d : 1000*(p*(w+23)) ≤ 966*n := by
    have := Nat.mul_le_mul_left p hw
    linarith
  have r : (1000:ℝ)*(p*((w:ℝ)+23)) ≤ 966*n := by exact_mod_cast d
  change ((p*(w+23):ℕ):ℝ) ≤ _
  push_cast
  linarith only [r]

end TernaryBound

namespace TernaryBound
open Finset OMA.S_oeis_a240886 OMA.R_oeis_a240886_R1

theorem ratio_short {n w : ℕ} (hw : 470 ≤ w) (hu : w ≤ 818)
    (hn : 3^(w-1) ≤ n) (hi : n ≤ 3^w) :
    257 * digitSumPrimesBelow n < 256 * n := by
  let k := w/2
  let h := w-k
  have hk : 235 ≤ k := by dsimp [k]; omega
  have kh : k ≤ h := by dsimp [h,k]; omega
  have hh : h ≤ 410 := by dsimp [h,k]; omega
  have h' : h ≤ k+1 := by dsimp [h,k]; omega
  have ew : w = k+h := by dsimp [h,k]; omega
  obtain ⟨M,hM,hN,hm⟩ := rounded (b := 3^k) (t := 3^h) (n := n)
    (by positivity) (by rw [← pow_add, ← ew]; exact hi)
  have hL : 3^(h-1) ≤ M := by
    apply le_of_mul_le_mul_left _ (show 0 < 3^k by positivity)
    rw [← pow_add, show k+(h-1)=w-1 by omega]
    exact hn.trans hM
  have z : 1000 * 3^k ≤ n := by
    have small : 1000 ≤ 3^(h-1) :=
      (show 1000 ≤ 3^7 by decide).trans (Nat.pow_le_pow_right (by decide) (by omega))
    apply le_trans (Nat.mul_le_mul_right _ small)
    rw [← pow_add, show h-1+k = w-1 by omega]
    exact hn
  have rect : (1000:ℝ)*(3^k*M) ≤ 1001*n :=
    by exact_mod_cast (show 1000*(3^k*M) ≤ 1001*n by omega)
  have p : (0:ℝ) < n := Nat.cast_pos.mpr (lt_of_lt_of_le (by positivity) hn)
  have b := bulk_short A165660Compact.theta_large hw hu hn
  have s := sep_core hM (h+10) (k+13)
  rw [show h+10+(k+13)=w+23 by omega] at s
  have sr := (Nat.cast_le (α := ℝ)).mpr s
  rw [Nat.cast_add, Nat.cast_add _ (∑ a ∈ range M, pcAP (3^k*a) 1 (3^k) * digitExtra (h+10) a)] at sr
  exact_mod_cast (show (257:ℝ) * digitSumPrimesBelow n < 256 * (n:ℝ) by
    linarith only [p,rect,b,sr,rows hk kh h' hh hm,cols hk kh hh hL])

theorem large_ratio {w n : ℕ} (hw : 470 ≤ w) (hu : w ≤ 1800)
    (low : 3^(w-1) ≤ n) (high : n ≤ 3^w) :
    257 * digitSumPrimesBelow n < 256 * n := by
  by_cases h : 819 ≤ w
  · exact ratio_medium A165660Compact.theta_large h hu low high
  · exact ratio_short hw (by omega) low high

set_option maxRecDepth 5000 in
theorem upper_blocks {octave part : ℕ}
    (lo : 3^469 ≤ (257+part)*2^octave)
    (hi : (256+part)*2^octave < 3^1760) :
    digitSumPrimesBelow ((257+part)*2^octave) < (256+part)*2^octave := by
  let n := (257+part)*2^octave
  have he : n = (256+part)*2^octave + 2^octave := by unfold n; ring
  have pos : n ≠ 0 := by unfold n; positivity
  have hn : n < 3^1761 := by
    have hh : 2^octave ≤ (256+part)*2^octave := Nat.le_mul_of_pos_left _ (by omega)
    rw [show 1761 = 1760+1 by rfl, pow_succ]
    omega
  have wl : 469 ≤ Nat.log 3 n := (Nat.le_log_iff_pow_le (by decide) pos).mpr lo
  have wh : Nat.log 3 n < 1761 := (Nat.log_lt_iff_lt_pow (by decide) pos).mpr hn
  have ratio := large_ratio (w := Nat.log 3 n + 1) (n := n) (by omega) (by omega)
    (by simpa using Nat.pow_log_le_self 3 pos) (Nat.lt_pow_succ_log_self (by decide) n).le
  have le : 256 * 2^octave ≤ (256+part)*2^octave :=
    Nat.mul_le_mul_right _ (by omega)
  change digitSumPrimesBelow n < _
  omega

def Remaining : Prop :=
  ∀ o p : ℕ, 19 ≤ o → o ≤ 735 → p < 256 →
    (o = 735 → p ≤ 68) →
    digitSumPrimesBelow ((257+p)*2^o) < (256+p)*2^o

theorem close_remaining (mid : Remaining) : H2 := by
  intro o p ho hp hi
  by_cases low : o ≤ 18
  · exact low_octaves o p ho low hp
  by_cases high : 3^469 ≤ (257+p)*2^o
  · exact upper_blocks high hi
  have upper : o ≤ 735 := by
    by_contra! huge
    exact high ((show 3^469 ≤ 257 * 2^736 by decide +kernel).trans
      (Nat.mul_le_mul (Nat.le_add_right _ _) (Nat.pow_le_pow_right (by decide) huge)))
  apply mid o p (by omega) upper hp
  intro eq
  subst o
  by_contra! h
  exact high ((show 3^469 ≤ 326 * 2^735 by decide +kernel).trans
    (Nat.mul_le_mul_right _ (by omega)))

end TernaryBound

#print axioms TernaryBound.close_remaining
