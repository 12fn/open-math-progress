import Mathlib

/-!
# A prime count and a square count in two summand intervals

Source: https://oeis.org/A239430 (Zhi-Wei Sun)
Credit: @pyaf
-/

namespace OMA.S_oeis_a239430

/-- Number of primes in the interval (k, 2k]. -/
def intervalCount (k : ℕ) : ℕ := Nat.primeCounting (2 * k) - Nat.primeCounting k

/-- A239430, indexed from 1. The two summands have distinct roles. -/
def a (n : ℕ) : ℕ :=
  ((Finset.Ico 1 n).filter fun k =>
    (intervalCount k).Prime ∧ IsSquare (intervalCount (n - k))).card

end OMA.S_oeis_a239430
open OMA.S_oeis_a239430
namespace A239430
open Nat Finset

def inc (u : ℕ) := if u.Prime then 1 else 0

lemma pi_step (n : ℕ) : primeCounting (n+1) = primeCounting n + inc (n+1) :=
  count_succ Nat.Prime (n+1)

lemma step (n : ℕ) :
    intervalCount (n+1) + inc (n+1) =
      intervalCount n + inc (2*n+1) + (if n = 0 then 1 else 0) := by
  by_cases hn : n = 0
  · subst n
    decide
  have h : inc (2*n+1+1) = 0 := by
    rw [show 2*n+1+1 = 2*(n+1) by omega, inc,
      if_neg (Nat.not_prime_mul (by decide) (by omega))]
  have hl := monotone_primeCounting (show n ≤ 2*n by omega)
  have hu := monotone_primeCounting (show n+1 ≤ 2*n+1+1 by omega)
  unfold intervalCount
  rw [show 2*(n+1) = 2*n+1+1 by omega, pi_step (2*n+1), pi_step (2*n),
      pi_step n, h, if_neg hn]
  rw [pi_step (2*n+1), pi_step (2*n), pi_step n, h] at hu
  omega



lemma step_bounds (n : ℕ) :
    intervalCount (n+1) ≤ intervalCount n + 1 ∧
    intervalCount n ≤ intervalCount (n+1) + 1 := by
  by_cases hn : n = 0
  · subst n; decide
  have h := step n
  rw [if_neg hn] at h
  unfold inc at h
  split_ifs at h <;> omega

lemma lipschitz {x y : ℕ} (h : x ≤ y) :
    intervalCount y + x ≤ intervalCount x + y ∧
    intervalCount x + x ≤ intervalCount y + y := by
  induction y, h using Nat.le_induction with
  | base => omega
  | succ y _ ih =>
    have := step_bounds y
    omega

lemma level {l r v : ℕ} (hlr : l ≤ r) (lo : intervalCount l < v) (hi : v ≤ intervalCount r) :
    ∃ t ∈ Ioc l r, intervalCount t = v := by
  induction r, hlr using Nat.le_induction with
  | base => omega
  | succ r _ ih =>
    by_cases hv : v ≤ intervalCount r
    · obtain ⟨t,ht,he⟩ := ih hv
      exact ⟨t,mem_Ioc.mpr ⟨(mem_Ioc.mp ht).1, (mem_Ioc.mp ht).2.trans r.le_succ⟩,he⟩
    · have := step_bounds r
      exact ⟨r+1,mem_Ioc.mpr ⟨by omega,le_rfl⟩,by omega⟩


lemma pi_bound {x s : ℕ} (hs : 0 < s) (hx : x ≤ 2^s) :
    x ≤ s * (primeCounting x + 2) := by
  by_cases hz : x = 0
  · omega
  have hl : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have h1 : Real.log (x : ℝ) ≤ s * Real.log 2 := by
    rw [← Real.log_pow]
    exact Real.log_le_log (by positivity) (by exact_mod_cast hx)
  have h2 : Real.log ((x : ℝ)+1) ≤ (s+1 : ℕ) * Real.log 2 := by
    rw [← Real.log_pow]
    apply Real.log_le_log (by positivity)
    exact_mod_cast (show x+1 ≤ 2^(s+1) by rw [pow_succ]; omega)
  have h3 := (Chebyshev.psi_ge x).trans (Chebyshev.psi_le_primeCounting_mul_log x)
  have h4 := mul_le_mul_of_nonneg_left h1 (Nat.cast_nonneg (primeCounting x))
  have h5 : (1:ℝ) ≤ s := by exact_mod_cast hs
  push_cast at h2
  apply Nat.cast_le (α := ℝ) |>.mp
  apply (mul_le_mul_iff_left₀ hl).mp
  push_cast
  nlinarith [mul_le_mul_of_nonneg_right h5 hl.le]

lemma pi_small (x : ℕ) : primeCounting x ≤ x := by
  rw [← primesLE_card_eq_primeCounting]
  have h : primesLE x ⊆ Ioc 0 x :=
    fun _ hp => mem_Ioc.mpr ⟨(prime_of_mem_primesLE hp).pos, le_of_mem_primesLE hp⟩
  simpa using card_le_card h


lemma pi_strip {t x : ℕ} (hx : 2^t ≤ x) :
    t * (primeCounting x - primeCounting (2^t)) ≤ 2*x := by
  let D := primesLE x \ primesLE (2^t)
  have hcard : D.card = primeCounting x - primeCounting (2^t) := by
    rw [card_sdiff_of_subset (primesLE_mono hx),
      primesLE_card_eq_primeCounting, primesLE_card_eq_primeCounting]
  apply (Nat.pow_le_pow_iff_right (show 1 < 2 by decide)).mp
  rw [← hcard, pow_mul, pow_mul, ← prod_const]
  calc
    _ ≤ ∏ p ∈ D, p := by
      apply prod_le_prod'
      intro p hp
      obtain ⟨hm,hn⟩ := mem_sdiff.mp hp
      by_contra! h
      exact hn (mem_primesLE.mpr ⟨h.le,prime_of_mem_primesLE hm⟩)
    _ ≤ ∏ p ∈ primesLE x, p := by
      apply prod_le_prod_of_subset_of_one_le' sdiff_subset
      exact fun p hp _ => (prime_of_mem_primesLE hp).one_le
    _ ≤ _ := primorial_le_four_pow x

lemma pi_four_pow (t : ℕ) : t * primeCounting (4^t) ≤ 3 * 4^t := by
  have h := pi_strip (t := t) (x := 4^t) (by gcongr; decide)
  have hh := Nat.mul_le_mul (@Nat.lt_two_pow_self t).le (pi_small (2^t))
  rw [← mul_pow] at hh
  rw [Nat.mul_sub] at h
  norm_num at hh
  omega

lemma count_four_pow (t : ℕ) : t * intervalCount (4^t) ≤ 2 * 4^t := by
  have he : 2^(2*t) = 4^t := by rw [pow_mul]; rfl
  have h := pi_strip (t := 2*t) (x := 2*4^t) (by rw [he]; omega)
  rw [he, mul_assoc] at h
  unfold intervalCount
  omega


lemma pi_iterate {N t b : ℕ} (j : ℕ)
    (h : ∀ y, N ≤ y → y < 2^j * N → t * intervalCount y ≤ b) :
    t * primeCounting (2^j * N) ≤ t * primeCounting N + j * b := by
  induction j with
  | zero => simp
  | succ j ih =>
    by_cases hn : N = 0
    · simp [hn]
    have hl : N ≤ 2^j * N := Nat.le_mul_of_pos_left _ (by positivity)
    have hu : 2^j * N < 2^(j+1) * N := by rw [_root_.pow_succ', mul_assoc]; omega
    have hs := h _ hl hu
    have hi := ih (fun y hy hz => h y hy (hz.trans hu))
    unfold intervalCount at hs
    rw [Nat.mul_sub] at hs
    rw [_root_.pow_succ', mul_assoc, Nat.succ_mul j b]
    omega

theorem large_level {t : ℕ} (ht : 32 ≤ t) :
    ∃ y, 4^t ≤ y ∧ y < 256 * 4^t ∧ 8 * 4^t ≤ t * intervalCount y := by
  by_contra! hf
  have h := pi_iterate (N := 4^t) (t := t) (b := 8 * 4^t) 8
    (fun y hy hz => (hf y hy hz).le)
  have hp := pi_four_pow t
  have he : 256 * 4^t = 2^(2*t+8) := by
    rw [pow_add, pow_mul, mul_comm]; rfl
  have hq := pi_bound (by omega : 0 < 2*t+8) he.le
  have hl : t ≤ 4^t := le_trans (@Nat.lt_two_pow_self t).le (by gcongr; decide)
  have hu := Nat.mul_le_mul_right (primeCounting (256 * 4^t)+2) (show 2*t+8 ≤ 3*t by omega)
  rw [mul_assoc, Nat.mul_add t] at hu
  norm_num at h
  omega



lemma all_levels (v : ℕ) : ∃ k, intervalCount k = v := by
  by_cases hv : v = 0
  · exact ⟨0, by subst v; decide⟩
  let t := v+32
  obtain ⟨y,_,_,hy⟩ := large_level (t := t) (by unfold t; omega)
  have ht := @Nat.lt_two_pow_self t
  have hh := Nat.mul_le_mul ht.le ht.le
  rw [← mul_pow] at hh
  norm_num at hh
  have hv' : v ≤ intervalCount y := by
    by_contra! hc
    have hlt := Nat.mul_le_mul_left t (show intervalCount y ≤ t by unfold t; omega)
    omega
  obtain ⟨k,_,he⟩ := level (Nat.zero_le y) (by simp [intervalCount]; omega : intervalCount 0 < v) hv'
  exact ⟨k,he⟩


lemma factorial_gap {r d : ℕ} (hl : 2 ≤ d) (hu : d ≤ r) :
    ¬ (r.factorial * r.factorial + d).Prime ∧
    ¬ IsSquare (r.factorial * r.factorial + d) := by
  have hf := Nat.self_le_factorial r
  constructor
  · have hd := Nat.dvd_factorial (show 0 < d by omega) hu
    exact Nat.not_prime_of_dvd_of_lt (dvd_add (dvd_mul_of_dvd_left hd _) dvd_rfl)
      hl (by nlinarith)
  · rintro ⟨u,he⟩
    rcases le_or_gt u r.factorial with h|h
    · have := Nat.mul_le_mul h h
      omega
    · have := Nat.mul_le_mul (Nat.succ_le_of_lt h) (Nat.succ_le_of_lt h)
      nlinarith

theorem no_short_partners (L : ℕ) :
    ∃ n, L < n ∧ ∀ j ≤ L,
      ¬ (intervalCount (n-j)).Prime ∧ ¬ IsSquare (intervalCount (n-j)) := by
  let r := 2*L+2
  obtain ⟨n,hn⟩ := all_levels (r.factorial * r.factorial + L + 2)
  have h0 := (lipschitz (Nat.zero_le n)).1
  have hz : intervalCount 0 = 0 := by decide
  refine ⟨n, by omega, ?_⟩
  intro j hj
  obtain ⟨hl,hu⟩ := lipschitz (Nat.sub_le n j)
  let d := intervalCount (n-j) - r.factorial * r.factorial
  have hd : intervalCount (n-j) = r.factorial * r.factorial + d := by unfold d; omega
  rw [hd]
  apply factorial_gap (by unfold d; omega)
  change d ≤ 2*L+2
  unfold d
  omega


theorem long_blocks (L : ℕ) :
    ∃ b, L < b ∧ ∀ n ∈ Icc b (b+L), ∀ k m : ℕ,
      k + m = n → (intervalCount k).Prime → IsSquare (intervalCount m) → L < k ∧ L < m := by
  obtain ⟨x,hx,h⟩ := no_short_partners (2*L)
  refine ⟨x-L,by omega,?_⟩
  intro n hn k m hsum hp hs
  rw [mem_Icc] at hn
  constructor
  · by_contra! hk
    have := (h (x-m) (by omega)).2
    rw [show x-(x-m) = m by omega] at this
    contradiction
  · by_contra! hm
    have := (h (x-k) (by omega)).1
    rw [show x-(x-k) = k by omega] at this
    contradiction

def primesTo (y : ℕ) := (Ioc 0 y).filter fun k => (intervalCount k).Prime
def squaresFrom (N y : ℕ) := (Ioc N y).filter fun m => IsSquare (intervalCount m)


namespace Approximation

def quiet (u : ℕ) := 12*(u/12)+6

lemma quiet_dist (u : ℕ) : quiet u ≤ u + 6 ∧ u ≤ quiet u + 6 := by
  unfold quiet
  omega

lemma quiet_spec (u : ℕ) : ¬(quiet u).Prime ∧ ¬IsSquare (quiet u) := by
  unfold quiet
  constructor
  · exact Nat.not_prime_of_dvd_of_lt (show 2 ∣ 12*(u/12)+6 by omega) le_rfl (by omega)
  · rintro ⟨v,hv⟩
    have h : (v*v)%4 = 2 := by omega
    rw [Nat.mul_mod] at h
    have h' : v%4 = 0 ∨ v%4 = 1 ∨ v%4 = 2 ∨ v%4 = 3 := by omega
    rcases h' with h'|h'|h'|h' <;> rw [h'] at h <;> contradiction

lemma interval_bound {x : ℕ} (h : 1680 ≤ x) :
    intervalCount (x+1680) ≤ intervalCount x + 816 ∧
    intervalCount x ≤ intervalCount (x+1680) + 816 := by
  have hphi : Nat.totient 210 = 48 := by decide +kernel
  have h1 := Nat.primeCounting_add_le (by decide : 210 ≠ 0) (show 210 ≤ 2*x by omega) 3360
  have h2 := Nat.primeCounting_add_le (by decide : 210 ≠ 0) (show 210 ≤ x by omega) 1680
  rw [hphi] at h1 h2
  have h3 := monotone_primeCounting (show 2*x ≤ 2*x+3360 by omega)
  have h4 := monotone_primeCounting (show x ≤ x+1680 by omega)
  unfold intervalCount
  rw [show 2*(x+1680) = 2*x+3360 by omega]
  omega


def ramp (u v j : ℕ) := min (u+j) (max (u-j) v)
def base (x : ℕ) := 1680*(x/1680)
def start (b x : ℕ) :=
  if x = 1680*(b+1) then intervalCount x else quiet (intervalCount x)
def target (x : ℕ) := quiet (intervalCount (x+1680))

def model (b x : ℕ) :=
  if x < 1680*(b+1) then intervalCount x
  else ramp (start b (base x)) (target (base x)) (x%1680)

lemma start_dist (b x : ℕ) :
    start b x ≤ intervalCount x + 6 ∧ intervalCount x ≤ start b x + 6 := by
  unfold start
  split
  · omega
  · exact quiet_dist _

lemma ramp_late (b : ℕ) {x : ℕ} (hx : 1680 ≤ x) {j : ℕ} (hj : 840 ≤ j) :
    ramp (start b x) (target x) j = target x := by
  have h1 := start_dist b x
  have h2 := interval_bound hx
  have h3 := quiet_dist (intervalCount (x+1680))
  unfold ramp target
  omega

lemma late {b x : ℕ} (hx : 1680*(b+1) ≤ x) (hj : 840 ≤ x % 1680) :
    model b x = target (base x) := by
  rw [model,if_neg (by omega)]
  exact ramp_late b (by unfold base; omega) hj

lemma boundary (b x : ℕ) (hx : 1680*(b+1) ≤ x) (hd : x%1680 = 0) :
    model b x = start b x := by
  rw [model,if_neg (by omega),hd,show base x = x by unfold base; omega]
  unfold ramp
  omega

lemma agrees {b x : ℕ} (hx : x ≤ 1680*(b+1)) : model b x = intervalCount x := by
  rcases hx.eq_or_lt with h|h
  · rw [boundary b x h.ge (by omega),start,if_pos h]
  · rw [model,if_pos h]


theorem model_step (b x : ℕ) :
    model b (x+1) ≤ model b x + 1 ∧ model b x ≤ model b (x+1) + 1 := by
  rcases lt_or_ge x (1680*(b+1)) with h|h
  · rw [agrees (by omega : x+1 ≤ 1680*(b+1)), agrees h.le]
    exact step_bounds x
  by_cases hd : (x+1)%1680 = 0
  · have he : x+1 = base x + 1680 := by unfold base; omega
    rw [late h (by omega),boundary b (x+1) (by omega) hd, start, if_neg (by omega),
        target, ← he]
    omega
  · have he : base (x+1) = base x := by unfold base; omega
    rw [model,model,if_neg (by omega),if_neg (by omega),he]
    unfold ramp
    omega

theorem model_close (b x : ℕ) :
    model b x ≤ intervalCount x + 1686 ∧ intervalCount x ≤ model b x + 1686 := by
  by_cases h : x < 1680*(b+1)
  · rw [agrees h.le]; omega
  have h1 := lipschitz (show base x ≤ x by unfold base; omega)
  have h2 := lipschitz (show x ≤ base x + 1680 by unfold base; omega)
  have h3 := start_dist b (base x)
  have h4 := quiet_dist (intervalCount (base x+1680))
  have h5 : base x ≤ x ∧ x ≤ base x+1680 := by unfold base; omega
  rw [model,if_neg h]
  unfold ramp target
  omega


theorem protected_window (L : ℕ) : ∃ x, L < x ∧ ∀ i, i ≤ x → x ≤ i+L →
    ∀ v, v ≤ intervalCount i + 1686 → intervalCount i ≤ v + 1686 →
      ¬ v.Prime ∧ ¬ IsSquare v := by
  let r := 2*L+3374
  obtain ⟨x,hx⟩ := all_levels (r.factorial * r.factorial + L + 1688)
  have h0 := (lipschitz (Nat.zero_le x)).1
  have hz : intervalCount 0 = 0 := by decide
  refine ⟨x,by omega,?_⟩
  intro i hix hxi v hv hi
  have h := lipschitz hix
  let d := v - r.factorial * r.factorial
  have hd : v = r.factorial * r.factorial + d := by unfold d; omega
  rw [hd]
  apply factorial_gap (by unfold d; omega)
  change d ≤ 2*L+3374
  unfold d
  omega

theorem model_misses (b B : ℕ) :
    ∃ n, B < n ∧ ∀ k m, k+m=n → ¬ ((model b k).Prime ∧ IsSquare (model b m)) := by
  obtain ⟨x,hx,h⟩ := protected_window (1680*(b+1) + B + 1680)
  let n := base x - 1
  have hn : B < n ∧ n ≤ x ∧ x ≤ n+1680 ∧ n%1680 = 1679 := by
    unfold n base
    omega
  have hbad : ∀ i ≤ n, n ≤ i+1680*(b+1) →
      ¬(model b i).Prime ∧ ¬IsSquare (model b i) := by
    intro i hi hn'
    exact h i (by omega) (by omega) _ (model_close b i).1 (model_close b i).2
  refine ⟨n,hn.1,?_⟩
  rintro k m he ⟨hp,hs⟩
  by_cases hk : k ≤ 1680*(b+1)
  · exact (hbad m (by omega) (by omega)).2 hs
  by_cases hm : m ≤ 1680*(b+1)
  · exact (hbad k (by omega) (by omega)).1 hp
  rcases (show 840 ≤ k%1680 ∨ 840 ≤ m%1680 by omega) with h1|h2
  · rw [late (by omega : 1680*(b+1) ≤ k) h1] at hp
    exact (quiet_spec _).1 hp
  · rw [late (by omega : 1680*(b+1) ≤ m) h2] at hs
    exact (quiet_spec _).2 hs

end Approximation

