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

lemma many_primes (y : ℕ) :
    primeCounting (intervalCount y) ≤ (primesTo y).card := by
  rw [← primesLE_card_eq_primeCounting]
  apply Finset.card_le_card_of_surjOn intervalCount
  intro v hv
  obtain ⟨hvy,hp⟩ := mem_primesLE.mp hv
  have hz : intervalCount 0 = 0 := by decide
  obtain ⟨t,ht,he⟩ := level (Nat.zero_le y) (by rw [hz]; exact hp.pos : intervalCount 0 < v) hvy
  exact ⟨t, mem_filter.mpr ⟨ht,he.symm ▸ hp⟩, he⟩

lemma many_squares {N y : ℕ} (h : N ≤ y) :
    (intervalCount y).sqrt - (intervalCount N).sqrt ≤ (squaresFrom N y).card := by
  rw [← Nat.card_Ioc]
  apply Finset.card_le_card_of_surjOn (fun m => (intervalCount m).sqrt)
  intro u hu
  obtain ⟨hl,hh⟩ := mem_Ioc.mp hu
  obtain ⟨t,ht,he⟩ := level h (Nat.sqrt_lt.mp hl) (Nat.le_sqrt.mp hh)
  refine ⟨t, mem_filter.mpr ⟨ht, ⟨u,he⟩⟩, ?_⟩
  simp only [he, Nat.sqrt_eq]


theorem sum_lower {N y B : ℕ} (h : N ≤ y) (hb : 2*y ≤ B) :
    primeCounting (intervalCount y) *
     ((intervalCount y).sqrt - (intervalCount N).sqrt) ≤ ∑ n ∈ Ioc N B, a n := by
  let W (n : ℕ) := (Ico 1 n).filter fun k =>
    (intervalCount k).Prime ∧ IsSquare (intervalCount (n-k))
  apply (Nat.mul_le_mul (many_primes y) (many_squares h)).trans
  change (primesTo y).card * (squaresFrom N y).card ≤ ∑ n ∈ Ioc N B, (W n).card
  rw [← card_product, ← card_sigma]
  apply card_le_card_of_injOn (fun p : ℕ × ℕ => (⟨p.1+p.2,p.1⟩ : Σ _ : ℕ, ℕ))
  · rintro ⟨k,m⟩ hp
    obtain ⟨hk,hm⟩ := mem_product.mp hp
    obtain ⟨hk,hpk⟩ := mem_filter.mp hk
    obtain ⟨hm,hsm⟩ := mem_filter.mp hm
    rw [mem_Ioc] at hk hm
    apply mem_sigma.mpr
    refine ⟨mem_Ioc.mpr ⟨by dsimp; omega, by dsimp; omega⟩,
      mem_filter.mpr ⟨mem_Ico.mpr ⟨by dsimp; omega, by dsimp; omega⟩,hpk,?_⟩⟩
    simpa using hsm
  · rintro ⟨k,m⟩ _ ⟨l,j⟩ _ he
    have hsum := congrArg Sigma.fst he
    have hk := congrArg (fun p : Σ _ : ℕ, ℕ => p.2) he
    simp only at hsum hk
    exact Prod.ext hk (by dsimp; omega)


lemma prime_quantity {t y : ℕ} (ht : 32 ≤ t) (hy : y < 256 * 4^t)
    (h : 8 * 4^t ≤ t * intervalCount y) :
    2 * 4^t ≤ 3 * t^2 * primeCounting (intervalCount y) := by
  have hu : intervalCount y ≤ 2^(2*t+9) := by
    rw [pow_add, pow_mul, show (2:ℕ)^2=4 by decide, show (2:ℕ)^9=512 by decide]
    unfold intervalCount
    have := pi_small (2*y)
    omega
  have hlo := pi_bound (by omega : 0 < 2*t+9) hu
  have hb := Nat.mul_le_mul_right (primeCounting (intervalCount y)+2)
    (show 2*t+9 ≤ 3*t by omega)
  have hh := Nat.mul_le_mul_left t (hlo.trans hb)
  have ht2 := Nat.mul_le_mul (@Nat.lt_two_pow_self t).le (@Nat.lt_two_pow_self t).le
  rw [← mul_pow] at ht2
  norm_num at ht2
  nlinarith

lemma square_quantity {t y : ℕ} (ht : 32 ≤ t) (h : 8 * 4^t ≤ t * intervalCount y) :
    2^t ≤ t * ((intervalCount y).sqrt - (intervalCount (4^t)).sqrt) := by
  have hp : 0 < 4^t := by positivity
  have h0 : 0 < intervalCount y := by
    by_contra! ho
    rw [show intervalCount y = 0 by omega, mul_zero] at h
    omega
  have hs : 1 ≤ (intervalCount y).sqrt := Nat.le_sqrt.mpr h0
  have h1 := Nat.lt_succ_sqrt (intervalCount y)
  let r := (intervalCount y).sqrt
  have he : intervalCount y ≤ 4*(r*r) := by unfold r; nlinarith
  have hr : 2 * 4^t ≤ t*(r*r) := by nlinarith [Nat.mul_le_mul_left t he]
  have hr' : 2 * 2^t ≤ t * r := by
    rw [← Nat.sqrt_eq (t * r), Nat.le_sqrt]
    have h2 := Nat.mul_le_mul (show 2 ≤ t by omega) hr
    have ee : 2^t * 2^t = 4^t := by rw [← mul_pow]; rfl
    nlinarith
  have hd : 2 * (intervalCount (4^t)).sqrt ≤ r := by
    apply Nat.le_sqrt.mpr
    have h2 := count_four_pow t
    have h3 : 4 * intervalCount (4^t) ≤ intervalCount y := by
      apply Nat.le_of_mul_le_mul_left _ (by omega : 0 < t)
      nlinarith
    nlinarith [Nat.sqrt_le (intervalCount (4^t))]
  rw [Nat.mul_sub]
  change 2^t ≤ t*r - _
  have hh := Nat.mul_le_mul_left t hd
  rw [mul_left_comm t] at hh
  omega



theorem average_lower {t : ℕ} (ht : 32 ≤ t) :
    2 * 4^t * 2^t ≤ 3*t^3 * ∑ n ∈ Ioc (4^t) (512*4^t), a n := by
  obtain ⟨y,hl,hu,h⟩ := large_level ht
  have hs := sum_lower (B := 512*4^t) hl (by omega)
  apply (Nat.mul_le_mul (prime_quantity ht hu h) (square_quantity ht h)).trans
  apply le_trans _ (Nat.mul_le_mul_left _ hs)
  exact le_of_eq (by ring)

theorem large_count {t : ℕ} (ht : 32 ≤ t) :
    ∃ n ∈ Ioc (4^t) (512*4^t), 2^t ≤ 768*t^3 * a n := by
  have hp : 0 < 4^t := by positivity
  have hne : (Ioc (4^t) (512*4^t)).Nonempty :=
    ⟨4^t+1, mem_Ioc.mpr ⟨by omega,by omega⟩⟩
  apply Finset.exists_le_of_sum_le (f := fun _ => 2^t) (g := fun n => 768*t^3*a n) hne
  rw [sum_const, smul_eq_mul, Nat.card_Ioc, ← Finset.mul_sum]
  calc
    _ ≤ 512 * 4^t * 2^t := Nat.mul_le_mul_right _ (Nat.sub_le _ _)
    _ = 256 * (2 * 4^t * 2^t) := by ring
    _ ≤ _ := (Nat.mul_le_mul_left 256 (average_lower ht)).trans (le_of_eq (by ring))


lemma poly_le_exp {t : ℕ} (ht : 16 ≤ t) : t^4 ≤ 2^t := by
  induction t, ht using Nat.le_induction with
  | base => decide
  | succ t ht ih =>
    have hb := Nat.pow_le_pow_left (show 16*(t+1) ≤ 17*t by omega) 4
    rw [mul_pow, mul_pow (17:ℕ)] at hb
    rw [_root_.pow_succ 2 t]
    norm_num at hb
    omega

theorem arbitrarily_large (M : ℕ) : ∃ n, M < n ∧ M < a n := by
  let t := 768*(M+1)
  have ht : 32 ≤ t := by unfold t; omega
  obtain ⟨n,hn,ha⟩ := large_count ht
  have hmt : M < t := by unfold t; omega
  have ht4 : 2^t ≤ 4^t := by gcongr; decide
  refine ⟨n, hmt.trans ((Nat.lt_two_pow_self.trans_le ht4).trans (mem_Ioc.mp hn).1),?_⟩
  have hh := (poly_le_exp (by omega : 16 ≤ t)).trans ha
  rw [show t^4 = (768*t^3)*(M+1) by
    rw [_root_.pow_succ t 3, mul_assoc 768, mul_left_comm 768]
    ] at hh
  have ht0 : 0 < t := by omega
  exact Nat.le_of_mul_le_mul_left hh (Nat.mul_pos (by decide : 0 < 768) (pow_pos ht0 3))




lemma rise {n : ℕ} (hn : 0 < n) (h : intervalCount n < intervalCount (n+1)) :
    (2*n+1).Prime := by
  have he := step n
  rw [if_neg hn.ne'] at he
  by_contra hp
  rw [show inc (2*n+1) = 0 from if_neg hp] at he
  omega

lemma reaches (v : ℕ) : ∃ t, v+1 ≤ intervalCount t := by
  obtain ⟨t,h⟩ := all_levels (v+1)
  exact ⟨t,h.ge⟩

def exitAt (v : ℕ) := Nat.find (reaches v) - 1

theorem exitAt_spec (v : ℕ) (hv : 2 ≤ v) :
    2 ≤ exitAt v ∧ intervalCount (exitAt v) = v ∧
    (intervalCount (exitAt v - 1) = v ∨
       ((2 * exitAt v - 1).Prime ∧ (2 * exitAt v + 1).Prime)) := by
  let q := Nat.find (reaches v)
  have hq : v+1 ≤ intervalCount q := Nat.find_spec (reaches v)
  have hz : intervalCount 0 = 0 := by decide
  have hh := (lipschitz (Nat.zero_le q)).1
  let k := exitAt v
  have hdef : k = q-1 := rfl
  have hk : 2 ≤ k := by omega
  have hb : ¬v+1 ≤ intervalCount k := Nat.find_min (reaches v) (show k < q by omega)
  have hc : ¬v+1 ≤ intervalCount (k-1) :=
    Nat.find_min (reaches v) (show k-1 < q by omega)
  rw [show q = k+1 by omega] at hq
  have he : intervalCount k = v := by have := step_bounds k; omega
  refine ⟨hk,he,?_⟩
  change intervalCount (k-1) = v ∨ ((2*k-1).Prime ∧ (2*k+1).Prime)
  by_cases hvk : intervalCount (k-1) = v
  · exact Or.inl hvk
  right
  rw [show 2*k-1 = 2*(k-1)+1 by omega]
  refine ⟨rise (by omega) ?_, rise (by omega) (by omega)⟩
  rw [Nat.sub_add_cancel (by omega)]
  omega


theorem exit_pair {u v : ℕ} (hu : u.Prime) (hv : 2 ≤ v) (hs : IsSquare v)
    (pu : ¬ ((2 * exitAt u - 1).Prime ∧ (2 * exitAt u + 1).Prime))
    (pv : ¬ ((2 * exitAt v - 1).Prime ∧ (2 * exitAt v + 1).Prime)) :
    2 ≤ a (exitAt u + exitAt v - 1) := by
  obtain ⟨hu2,hu0,hu1⟩ := exitAt_spec u hu.two_le
  obtain ⟨hv2,hv0,hv1⟩ := exitAt_spec v hv
  replace hu1 := hu1.resolve_right pu
  replace hv1 := hv1.resolve_right pv
  apply Finset.one_lt_card.mpr
  refine ⟨exitAt u, mem_filter.mpr ⟨mem_Ico.mpr ⟨by omega,by omega⟩,?_,?_⟩,
      exitAt u-1, mem_filter.mpr ⟨mem_Ico.mpr ⟨by omega, by omega⟩,?_,?_⟩, by omega⟩
  · rwa [hu0]
  · rwa [show exitAt u + exitAt v - 1 - exitAt u = exitAt v - 1 by omega, hv1]
  · rwa [hu1]
  · rwa [show exitAt u + exitAt v - 1 - (exitAt u - 1) = exitAt v by omega, hv0]


def rich (N B T : ℕ) := (Ioc N B).filter fun n => T ≤ a n

lemma partition_bound {N B y : ℕ} (hb : 2*y ≤ B) (T : ℕ) :
    (primesTo y).card * (squaresFrom N y).card ≤
      (rich N B T).card * (squaresFrom N y).card + B * T := by
  let pairs := primesTo y ×ˢ squaresFrom N y
  let fiber := fun n => pairs.filter fun p => p.1+p.2 = n
  have total : ∑ n ∈ Ioc N B, (fiber n).card = pairs.card := by
    unfold fiber
    rw [sum_card_fiberwise_eq_card_filter pairs _ (fun p => p.1 + p.2)]
    congr 1
    apply filter_true_of_mem
    intro p hp
    obtain ⟨hk, hm⟩ := mem_product.mp hp
    obtain ⟨_,h1⟩ := mem_Ioc.mp (mem_filter.mp hk).1
    obtain ⟨h2,h3⟩ := mem_Ioc.mp (mem_filter.mp hm).1
    exact mem_Ioc.mpr ⟨by omega,by omega⟩
  have bound (n : ℕ) : (fiber n).card ≤
      (if T ≤ a n then (squaresFrom N y).card else 0) + T := by
    split
    · apply Nat.le_add_right_of_le
      apply card_le_card_of_injOn Prod.snd
      · exact fun p hp => (mem_product.mp (mem_filter.mp hp).1).2
      · intro p hp q hq he
        have h1 := (mem_filter.mp hp).2
        have h2 := (mem_filter.mp hq).2
        exact Prod.ext (by omega) he
    · rename_i h
      apply le_trans _ (show a n ≤ 0 + T by omega)
      apply card_le_card_of_injOn Prod.fst
      · intro p hp
        obtain ⟨hh,hs⟩ := mem_filter.mp hp
        obtain ⟨h1,h2⟩ := mem_product.mp hh
        obtain ⟨hk,hp'⟩ := mem_filter.mp h1
        obtain ⟨hm,hs'⟩ := mem_filter.mp h2
        rw [mem_Ioc] at hk hm
        refine mem_filter.mpr ⟨mem_Ico.mpr ⟨hk.1,by omega⟩,hp',?_⟩
        rwa [show n-p.1 = p.2 by omega]
      · intro p hp q hq he
        have h1 := (mem_filter.mp hp).2
        have h2 := (mem_filter.mp hq).2
        exact Prod.ext he (by omega)
  rw [← card_product, ← total]
  apply (sum_le_sum (fun n _ => bound n)).trans
  rw [sum_add_distrib, ← sum_filter, sum_const, sum_const, Nat.card_Ioc, smul_eq_mul, smul_eq_mul]
  exact Nat.add_le_add_left (Nat.mul_le_mul_right T (Nat.sub_le _ _)) _


lemma counts_to_rich {N t K M H T : ℕ} (ht : 0 < t) (hm : 0 < M)
    (h₁ : 2*N ≤ 3*t^2*K) (h₂ : 1536*t^3*T ≤ t*M)
    (h₃ : K*M ≤ H*M + 512*N*T) : N ≤ 3*t^2*H := by
  have h : 1536*t^2*T ≤ M := by
    apply Nat.le_of_mul_le_mul_left _ ht
    exact (le_of_eq (by ring : t * (1536*t^2*T) = 1536*t^3*T)).trans h₂
  apply Nat.le_of_mul_le_mul_right _ hm
  nlinarith only [Nat.mul_le_mul_right M h₁, Nat.mul_le_mul_left N h,
                  Nat.mul_le_mul_left (3*t^2) h₃]

theorem many_large_counts {t T : ℕ} (ht : 32 ≤ t) (hT : 1536*t^3*T ≤ 2^t) :
    4^t ≤ 3*t^2 * (rich (4^t) (512*4^t) T).card := by
  obtain ⟨y,hl,hu,h⟩ := large_level ht
  have h1 := (prime_quantity ht hu h).trans (Nat.mul_le_mul_left _ (many_primes y))
  have h2 := (square_quantity ht h).trans (Nat.mul_le_mul_left _ (many_squares hl))
  have h3 := partition_bound (N := 4^t) (B := 512*4^t) (y := y) (by omega) T
  have hm : 0 < (squaresFrom (4^t) y).card := by
    have := lt_of_lt_of_le (by positivity : 0 < 2^t) h2
    exact Nat.pos_of_mul_pos_left this
  exact counts_to_rich (by omega) hm h1 (hT.trans h2) h3


lemma far_level (B : ℕ) : ∃ k m, B < k ∧ B < m ∧
    (intervalCount k).Prime ∧ IsSquare (intervalCount m) := by
  obtain ⟨p,hp,hpp⟩ := Nat.exists_infinite_primes (B+1)
  obtain ⟨k,hk⟩ := all_levels p
  obtain ⟨m,hm⟩ := all_levels ((B+1)*(B+1))
  have h1 := (lipschitz (Nat.zero_le k)).1
  have h2 := (lipschitz (Nat.zero_le m)).1
  have hz : intervalCount 0 = 0 := by decide
  have h3 : B+1 ≤ (B+1)*(B+1) := Nat.le_mul_of_pos_left _ (by omega)
  exact ⟨k,m,by omega,by omega,hk.symm ▸ hpp,B+1,hm⟩

lemma last_gap {X : ℕ → Prop} {x s L : ℕ}
    (hs : X s) (hle : s ≤ x) (h : ∀ j ≤ L, ¬ X (x-j)) :
    ∃ k, s ≤ k ∧ X k ∧ ∀ i, k < i → i ≤ k+L+1 → ¬ X i := by
  classical
  let V := (Icc s x).filter X
  have hne : V.Nonempty := ⟨s,mem_filter.mpr ⟨mem_Icc.mpr ⟨le_rfl,hle⟩,hs⟩⟩
  let k := V.max' hne
  have hk : k ∈ V := max'_mem _ _
  obtain ⟨hh,hx⟩ := mem_filter.mp hk
  rw [mem_Icc] at hh
  have hgap : L < x-k := by
    by_contra! hc
    have hn := h _ hc
    rw [show x-(x-k)=k by omega] at hn
    contradiction
  refine ⟨k,hh.1,hx,?_⟩
  intro i hi hi' hc
  have hm : i ∈ V := mem_filter.mpr ⟨mem_Icc.mpr ⟨by omega,by omega⟩,hc⟩
  exact hi.not_ge (le_max' V i hm)

theorem simultaneous_gaps (B L : ℕ) :
    ∃ k m, B < k ∧ B < m ∧ (intervalCount k).Prime ∧ IsSquare (intervalCount m) ∧
      (∀ i, k < i → i ≤ k+L+1 → ¬ (intervalCount i).Prime) ∧
      (∀ j, m < j → j ≤ m+L+1 → ¬ IsSquare (intervalCount j)) := by
  obtain ⟨s,t,hs,ht,hp,hq⟩ := far_level B
  obtain ⟨x,hx,h⟩ := no_short_partners (s+t+L)
  obtain ⟨k,hk,h₁,h₂⟩ := last_gap (X := fun i => (intervalCount i).Prime)
    (L := L) hp (show s ≤ x by omega) (fun i hi => (h i (by omega)).1)
  obtain ⟨m,hm,h₃,h₄⟩ := last_gap (X := fun i => IsSquare (intervalCount i))
    (L := L) hq (show t ≤ x by omega) (fun i hi => (h i (by omega)).2)
  exact ⟨k,m,by omega,by omega,h₁,h₃,h₂,h₄⟩

def edgePrime (k : ℕ) : Prop :=
  ((k+1).Prime ∧ ¬ (2*k+1).Prime) ∨ (¬ (k+1).Prime ∧ (2*k+1).Prime)

lemma changes {k : ℕ} (hk : 0 < k) (h : intervalCount k ≠ intervalCount (k+1)) :
    edgePrime k := by
  have he := step k
  rw [if_neg hk.ne'] at he
  unfold edgePrime
  unfold inc at he
  split_ifs at he <;> first | omega | tauto

def edgePair (k m : ℕ) : Prop :=
  0 < k ∧ 0 < m ∧ edgePrime k ∧ edgePrime m ∧
  (intervalCount k).Prime ∧ ¬ (intervalCount (k+1)).Prime ∧
  IsSquare (intervalCount m) ∧ ¬ IsSquare (intervalCount (m+1))


theorem no_bounded_adjustment (B L : ℕ) :
    ∃ k m, B < k ∧ B < m ∧ edgePair k m ∧
      ∀ x y : ℕ, k+m ≤ x+y → x+y ≤ k+m+1 →
        (intervalCount x).Prime → IsSquare (intervalCount y) →
        (x = k ∧ y = m) ∨ (k+L < x ∧ y+L < m) ∨ (x+L < k ∧ m+L < y) := by
  obtain ⟨k,m,hk,hm,hp,hs,hk',hm'⟩ := simultaneous_gaps B L
  have hnp := hk' (k+1) (by omega) (by omega)
  have hns := hm' (m+1) (by omega) (by omega)
  have hk0 : 0 < k := by omega
  have hm0 : 0 < m := by omega
  refine ⟨k,m,hk,hm,⟨hk0,hm0,changes hk0 (fun h => hnp (h ▸ hp)),
      changes hm0 (fun h => hns (h ▸ hs)),hp,hnp,hs,hns⟩,?_⟩
  intro x y hlo hhi hx hy
  have hx' : x ≤ k ∨ k+L+1 < x := by
    by_contra! h
    exact hk' x h.1 h.2 hx
  have hy' : y ≤ m ∨ m+L+1 < y := by
    by_contra! h
    exact hm' y h.1 h.2 hy
  omega

