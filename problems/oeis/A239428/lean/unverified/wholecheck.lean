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

-- Problem: A239428: Number of ordered ways to write n = k + m with 0 < k <= m such that pi(2*k) - pi(k) and pi(2*m) - pi(m) are both prime, where pi(x
-- Upstream: formal-conjectures statements/oeis-a239428.lean:0 (declaration OMA.S_oeis_a239428.main)

-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.

open OMA.S_oeis_a239428
namespace A239428

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
theorem initial :
    ∀ i : Fin 53, (9 < i.val → 0 < a i.val) ∧
      (a i.val = 1 ↔ i.val ∈ ([8, 10, 11, 26, 33, 50, 52] : List ℕ)) := by
  decide +kernel

theorem reduction :
    ((∀ n : ℕ, 9 < n → 0 < a n) ∧
     (∀ n : ℕ, 1 ≤ n → (a n = 1 ↔ n ∈ ([8, 10, 11, 26, 33, 50, 52] : List ℕ)))) ↔
      ∀ n : ℕ, 53 ≤ n → 1 < a n := by
  constructor
  · rintro ⟨h, h'⟩ n hn
    have hp := h n (by omega)
    have hne : a n ≠ 1 := by
      rw [Ne, h' n (by omega)]
      simp
      omega
    omega
  · intro h
    constructor
    · intro n hn
      by_cases hl : n < 53
      · exact (initial ⟨n, hl⟩).1 hn
      · exact lt_trans Nat.zero_lt_one (h n (by omega))
    · intro n _
      by_cases hl : n < 53
      · exact (initial ⟨n, hl⟩).2
      · have := h n (by omega)
        simp
        omega

open Nat Finset

theorem step (k : ℕ) : intervalCount (k+1) ≤ intervalCount k + 1 := by
  rcases k with _ | k
  · decide
  have he : ¬ Nat.Prime (2 * (k+1) + 1 + 1) := by
    rw [show 2 * (k+1) + 1 + 1 = 2 * (k+2) by omega]
    exact not_prime_mul (by decide) (by omega)
  have hu : primeCounting (2 * (k+1+1)) ≤ primeCounting (2 * (k+1)) + 1 := by
    rw [show 2 * (k+1+1) = 2 * (k+1) + 1 + 1 by omega]
    unfold primeCounting primeCounting'
    rw [count_succ, if_neg he, count_succ Nat.Prime (2 * (k+1) + 1)]
    split <;> omega
  have hl := monotone_primeCounting (show k+1 ≤ k+1+1 by omega)
  unfold intervalCount
  omega

theorem cross {b t p : ℕ} (hbt : b ≤ t) (hb : intervalCount b < p)
    (ht : p ≤ intervalCount t) : ∃ k ∈ Ioc b t, intervalCount k = p := by
  induction t, hbt using Nat.le_induction with
  | base => omega
  | succ i hi ih =>
    by_cases h : p ≤ intervalCount i
    · obtain ⟨k, hk, he⟩ := ih h
      exact ⟨k, Ioc_subset_Ioc_right (Nat.le_succ i) hk, he⟩
    · exact ⟨i+1, mem_Ioc.mpr ⟨hi.trans_lt (lt_succ_self i), le_rfl⟩, by
        have := step i
        omega⟩

def good (b t : ℕ) : Finset ℕ :=
  (Ioc b t).filter fun k => (intervalCount k).Prime

theorem levels {b t u : ℕ} (hbt : b ≤ t) (htu : t ≤ u) :
    primeCounting (intervalCount t) ≤ primeCounting (intervalCount b) + (good b u).card := by
  rw [← primesLE_card_eq_primeCounting, ← primesLE_card_eq_primeCounting]
  refine le_trans (card_le_card (t := (intervalCount b).primesLE ∪
    (good b u).image intervalCount) ?_) ((card_union_le ..).trans (Nat.add_le_add_left
      card_image_le _))
  intro p hp
  obtain ⟨ht, hpr⟩ := mem_primesLE.mp hp
  apply mem_union.mpr
  rcases le_or_gt p (intervalCount b) with h | h
  · exact Or.inl (mem_primesLE.mpr ⟨h, hpr⟩)
  obtain ⟨k, hk, he⟩ := cross hbt h ht
  exact Or.inr (mem_image.mpr ⟨k, mem_filter.mpr
    ⟨Ioc_subset_Ioc_right htu hk, he.symm ▸ hpr⟩, he⟩)

/-- Chebyshev's lower bound with a uniform denominator up to 2^m. -/
theorem pi_lower {x m : ℕ} (hx : x ≤ 2^m) :
    x ≤ m * primeCounting x + m + 1 := by
  by_cases h : 1 < x
  · have hp : 1 < (x : ℝ) := by exact_mod_cast h
    have ht := (div_le_iff₀ (Real.log_pos hp)).mp (Chebyshev.pi_ge x)
    have h1 : Real.log x ≤ m * Real.log 2 := by
      rw [← Real.log_pow]
      exact Real.log_le_log (by positivity) (by exact_mod_cast hx)
    have h2 : Real.log ((x : ℝ) + 1) ≤ (m + 1 : ℝ) * Real.log 2 := by
      rw [← Nat.cast_add_one m, ← Real.log_pow]
      apply Real.log_le_log (by positivity)
      exact_mod_cast (show x + 1 ≤ 2 ^ (m+1) by rw [pow_succ]; omega)
    have h3 := mul_le_mul_of_nonneg_left h1 (Nat.cast_nonneg (α := ℝ) (primeCounting x))
    have : (x : ℝ) ≤ (m : ℝ) * primeCounting x + m + 1 := by
      apply le_of_mul_le_mul_right _ (Real.log_pos (by norm_num : (1 : ℝ) < 2))
      linarith
    exact_mod_cast this
  · omega

/-- Splitting the primorial at 2^j gives a uniform upper bound for π. -/
theorem pi_upper (x j : ℕ) :
    (2*j) * primeCounting x ≤ (2*j) * 2^j + 4*x := by
  let big := x.primesLE.filter fun p => 2^j < p
  have hs : primeCounting x ≤ 2^j + big.card := by
    rw [← primesLE_card_eq_primeCounting]
    have he : (Icc 1 (2^j)).card = 2^j := by simp
    refine le_trans (card_le_card (t := Icc 1 (2^j) ∪ big) ?_)
      ((card_union_le ..).trans (by rw [he]))
    intro p hp
    apply mem_union.mpr
    rcases le_or_gt p (2^j) with h | h
    · exact Or.inl (mem_Icc.mpr ⟨(mem_primesLE.mp hp).2.one_le, h⟩)
    · exact Or.inr (mem_filter.mpr ⟨hp, h⟩)
  have hb : 2^(j * big.card) ≤ 2^(2*x) := calc
    _ = ∏ _ ∈ big, 2^j := by rw [prod_const, pow_mul]
    _ ≤ ∏ p ∈ big, p := prod_le_prod' fun p hp => (mem_filter.mp hp).2.le
    _ ≤ ∏ p ∈ x.primesLE, p :=
      prod_le_prod_of_subset_of_one_le' (filter_subset _ _) fun p hp _ =>
        (mem_primesLE.mp hp).2.one_le
    _ ≤ 4^x := primorial_le_four_pow x
    _ = _ := by rw [pow_mul]; norm_num
  have he : j * big.card ≤ 2*x := (pow_le_pow_iff_right₀ (by decide : 1 < (2 : ℕ))).mp hb
  nlinarith [Nat.mul_le_mul_left (2*j) hs]

theorem dyadic_step (x : ℕ) :
    primeCounting (2*x) = primeCounting x + intervalCount x := by
  unfold intervalCount
  exact (Nat.add_sub_of_le (monotone_primeCounting (show x ≤ 2*x by omega))).symm

theorem four_steps (x : ℕ) : ∃ t ∈ Icc x (8*x),
    primeCounting (16*x) ≤ primeCounting x + 4 * intervalCount t := by
  have h0 := dyadic_step x
  have h1 := dyadic_step (2*x)
  have h2 := dyadic_step (4*x)
  have h3 := dyadic_step (8*x)
  by_contra! hf
  have ha := hf x (mem_Icc.mpr ⟨le_rfl, by omega⟩)
  have hb := hf (2*x) (mem_Icc.mpr ⟨by omega, by omega⟩)
  have hc := hf (4*x) (mem_Icc.mpr ⟨by omega, by omega⟩)
  have hd := hf (8*x) (mem_Icc.mpr ⟨by omega, le_rfl⟩)
  rw [show 2*(2*x) = 4*x by ring] at h1
  rw [show 2*(4*x) = 8*x by ring] at h2
  rw [show 2*(8*x) = 16*x by ring] at h3
  omega

theorem error_small {j : ℕ} (hj : 16 ≤ j) :
    32 * (2*j)^2 ≤ 2^j := by
  induction j, hj using Nat.le_induction with
  | base => decide
  | succ j hj ih =>
    rw [pow_succ 2 j]
    nlinarith

theorem error_bound {m T : ℕ} (hm : 32 ≤ m) (hT : 32 * m^2 ≤ T) :
    (4*m^2 + 17*m) * T + 4*m^2 + 5*m + 1 ≤ 8*m^2*T := by
  have h₁ : 17*m ≤ m^2 := by nlinarith
  have h₂ : 4*m^2 + 5*m + 1 ≤ T := by nlinarith
  nlinarith [Nat.mul_le_mul_right T h₁, Nat.mul_le_mul_right T
    (show 1 ≤ m^2 by nlinarith)]

theorem dyadic_mass {j b : ℕ} (hj : 16 ≤ j) (hb : 512*b = 2^(2*j)) :
    512*b ≤ 16 * (2*j)^2 * (good b (256*b)).card := by
  let m := 2*j
  let T := 2^j
  have hm : 32 ≤ m := by unfold m; omega
  have hT : 32 * m^2 ≤ T := error_small hj
  have hT' : T*T = 512*b := by
    rw [hb, two_mul, pow_add]
  have hpos : 0 < b := by
    have : 0 < 512*b := hb.symm ▸ pow_pos (by decide : 0 < (2 : ℕ)) (2*j)
    omega
  obtain ⟨t, ht, hd⟩ := four_steps (32*b)
  rw [show 16*(32*b) = 512*b by ring] at hd
  obtain ⟨hlt, hut⟩ := mem_Icc.mp ht
  have hlev := levels (show b ≤ t by omega) (show t ≤ 256*b by omega)
  have htN : intervalCount t ≤ 2^m := by
    rw [← hb]
    have hc : primeCounting (2*t) ≤ 2*t + 1 := count_le Nat.Prime
    have hp : 1 ≤ primeCounting t := le_trans (by decide : 1 ≤ primeCounting 2)
      (monotone_primeCounting (by omega))
    unfold intervalCount
    omega
  have hlow : 512*b ≤ m * primeCounting (512*b) + m + 1 := pi_lower hb.le
  have hti : intervalCount t ≤ m * primeCounting (intervalCount t) + m + 1 :=
    pi_lower htN
  have hu : m * primeCounting (32*b) ≤ m*T + 4*(32*b) := pi_upper _ j
  have hu' : m * primeCounting (2*b) ≤ m*T + 4*(2*b) := pi_upper _ j
  have hv : m * primeCounting (intervalCount b) ≤ m*T + 4*primeCounting (2*b) :=
    (pi_upper _ j).trans (by unfold intervalCount m T; omega)
  have herr := error_bound hm hT
  change 512*b ≤ 16 * m^2 * (good b (256*b)).card
  linarith only [hlow, hu, hu', herr, hT', Nat.mul_le_mul_right T hT,
    Nat.mul_le_mul_left m hd, Nat.mul_le_mul_left m hti, Nat.mul_le_mul_left m hv,
    Nat.mul_le_mul_left (m^2) hlev]

def reps (n : ℕ) := (Icc 1 (n/2)).filter fun k =>
  (intervalCount k).Prime ∧ (intervalCount (n-k)).Prime

theorem mem_reps_of_sum {b u n x y : ℕ} (hx : x ∈ good b u) (hy : y ∈ good b u)
    (hn : x+y = n) (hxy : x ≤ y) : x ∈ reps n := by
  obtain ⟨hx', hpx⟩ := mem_filter.mp hx
  have hb := (mem_Ioc.mp hx').1
  apply mem_filter.mpr
  refine ⟨mem_Icc.mpr ⟨by omega, by omega⟩, hpx, ?_⟩
  rw [show n-x = y by omega]
  exact (mem_filter.mp hy).2

theorem fiber_le (b u n : ℕ) :
    (((good b u) ×ˢ (good b u)).filter fun z => z.1 + z.2 = n).card ≤ 2 * a n := by
  let left := fun k : ℕ => (k,n-k)
  let right := fun k : ℕ => (n-k,k)
  have h : 2 * a n = (reps n).card + (reps n).card := two_mul _
  rw [h]
  refine le_trans (card_le_card (t := (reps n).image left ∪ (reps n).image right) ?_)
    ((card_union_le ..).trans (Nat.add_le_add card_image_le card_image_le))
  rintro ⟨x,y⟩ hxy
  obtain ⟨hg, hn⟩ := mem_filter.mp hxy
  obtain ⟨hx, hy⟩ := mem_product.mp hg
  change x + y = n at hn
  apply mem_union.mpr
  rcases le_total x y with h | h
  · exact Or.inl (mem_image.mpr ⟨x, mem_reps_of_sum hx hy hn h,
      by simp [left, show n-x = y by omega]⟩)
  · exact Or.inr (mem_image.mpr ⟨y, mem_reps_of_sum hy hx (by omega) h,
      by simp [right, show n-y = x by omega]⟩)

theorem sum_lower (b u : ℕ) :
    (good b u).card ^ 2 ≤ ∑ n ∈ Ioc (2*b) (2*u), 2 * a n := by
  have h : Set.MapsTo (fun z : ℕ × ℕ => z.1 + z.2) ↑(good b u ×ˢ good b u)
      ↑(Ioc (2*b) (2*u)) := by
    rintro ⟨x, y⟩ hxy
    obtain ⟨hx, hy⟩ := mem_product.mp hxy
    have hx' := mem_Ioc.mp (mem_filter.mp hx).1
    have hy' := mem_Ioc.mp (mem_filter.mp hy).1
    exact mem_Ioc.mpr ⟨by dsimp; omega, by dsimp; omega⟩
  rw [sq, ← card_product, card_eq_sum_card_fiberwise h]
  exact sum_le_sum fun n _ => fiber_le b u n

def pairs (b u n : ℕ) :=
  ((good b u) ×ˢ (good b u)).filter fun z => z.1 + z.2 = n

theorem fiber_size (b u n : ℕ) : (pairs b u n).card ≤ (good b u).card := by
  apply card_le_card_of_injOn Prod.fst
  · intro z hz
    exact (mem_product.mp (mem_filter.mp hz).1).1
  · rintro ⟨x, y⟩ h ⟨x', y'⟩ h' he
    have h₁ : x+y=n := (mem_filter.mp h).2
    have h₂ : x'+y'=n := (mem_filter.mp h').2
    change x=x' at he
    exact Prod.ext he (show y=y' by omega)

theorem many_sums {b u C : ℕ} (hc : 0 < C) (hu : 0 < u)
    (hs : 2*u ≤ C * (good b u).card) :
    2*u ≤ 2*C * ((Ioc (2*b) (2*u)).filter fun n => 2*u ≤ 4*C^2*a n).card := by
  let s := (good b u).card
  let I := Ioc (2*b) (2*u)
  let P := fun n => 2*u ≤ 4*C^2*a n
  have h : Set.MapsTo (fun z : ℕ × ℕ => z.1 + z.2) ↑(good b u ×ˢ good b u) ↑I := by
    rintro ⟨x, y⟩ hxy
    obtain ⟨hx, hy⟩ := mem_product.mp hxy
    have hx' := mem_Ioc.mp (mem_filter.mp hx).1
    have hy' := mem_Ioc.mp (mem_filter.mp hy).1
    exact mem_Ioc.mpr ⟨by dsimp; omega, by dsimp; omega⟩
  have hsum : s^2 = ∑ n ∈ I, (pairs b u n).card := by
    unfold s
    rw [sq, ← card_product, card_eq_sum_card_fiberwise h]
    rfl
  have htot : 2*C^2 * s^2 ≤ (I.filter P).card * (2*C^2*s) + (2*u)^2 := calc
    _ = ∑ n ∈ I, 2*C^2 * (pairs b u n).card := by rw [hsum, mul_sum]
    _ ≤ ∑ n ∈ I, ((if P n then 2*C^2*s else 0) + 2*u) := by
      apply sum_le_sum
      intro n _
      split
      · exact le_add_right (Nat.mul_le_mul_left _ (fiber_size b u n))
      · have hf : (pairs b u n).card ≤ 2*a n := fiber_le b u n
        rename_i hn
        unfold P at hn
        linarith [Nat.mul_le_mul_left (2*C^2) hf]
    _ ≤ _ := by
      rw [sum_add_distrib, ← sum_filter, sum_const, sum_const, smul_eq_mul, smul_eq_mul]
      apply Nat.add_le_add_left
      rw [sq]
      exact Nat.mul_le_mul_right _ (show I.card ≤ 2*u by simp [I])
  have hsq := Nat.pow_le_pow_left hs 2
  change (2*u)^2 ≤ (C*s)^2 at hsq
  have hpos : 0 < C^2*s := by
    change 2*u ≤ C*s at hs
    have : 0 < s := Nat.pos_of_mul_pos_left (lt_of_lt_of_le (by omega) hs)
    positivity
  have hcard : s ≤ 2*(I.filter P).card := by
    apply Nat.le_of_mul_le_mul_left _ hpos
    linarith only [hsq, htot]
  exact hs.trans ((Nat.mul_le_mul_left C hcard).trans_eq (by rw [← mul_assoc, mul_comm C 2]))

theorem dyadic_many {j : ℕ} (hj : 16 ≤ j) :
    2^(2*j) ≤ 32*(2*j)^2 * ((Ioc (2^(2*j-8)) (2^(2*j))).filter
      fun n => 2^(2*j) ≤ 1024*(2*j)^4*a n).card := by
  let b := 2^(2*j-9)
  have hb : 512*b = 2^(2*j) := by
    change 2^9 * 2^(2*j-9) = (2 : ℕ)^(2*j)
    rw [← pow_add, show 9 + (2*j-9) = 2*j by omega]
  have hh : 2*b = 2^(2*j-8) := by
    unfold b
    rw [← pow_succ', show (2*j-9).succ = 2*j-8 by omega]
  have hm := dyadic_mass hj hb
  have hu : 2*(256*b) = 512*b := by ring
  rw [← hu] at hm
  have h := many_sums (by positivity) (by unfold b; positivity) hm
  rw [hu, hb, hh, show 2*(16*(2*j)^2) = 32*(2*j)^2 by ring,
    show 4*(16*(2*j)^2)^2 = 1024*(2*j)^4 by ring] at h
  exact h

theorem exp_growth {j : ℕ} (hj : 17 ≤ j) :
    32 * (2*j)^2 * (j-15) ≤ 2^j := by
  induction j, hj using Nat.le_induction with
  | base => decide
  | succ j hj ih =>
    rw [pow_succ 2 j]
    have ht : 2*(j+1-15) ≤ 3*(j-15) := by omega
    have hsq : 3*(2*(j+1))^2 ≤ 4*(2*j)^2 := by nlinarith
    linarith only [ih, Nat.mul_le_mul_left ((2*(j+1))^2) ht,
      Nat.mul_le_mul_right (j-15) hsq]

theorem frequent_large {j : ℕ} (hj : 17 ≤ j) :
    2^(2*j) ≤ 32*(2*j)^2 * ((Ioc (2^(2*j-8)) (2^(2*j))).filter
      fun n => (j-15)^2 ≤ a n).card := by
  refine (dyadic_many (show 16 ≤ j by omega)).trans (Nat.mul_le_mul_left _ (card_le_card ?_))
  intro n hn
  obtain ⟨hl, ha⟩ := mem_filter.mp hn
  apply mem_filter.mpr
  refine ⟨hl, Nat.le_of_mul_le_mul_left (c := 1024*(2*j)^4) ?_ (by positivity)⟩
  refine le_trans ?_ ha
  have h := Nat.pow_le_pow_left (exp_growth hj) 2
  rw [← pow_mul, mul_comm j 2] at h
  exact le_trans (by ring_nf; exact le_rfl) h

theorem unbounded (B M : ℕ) : ∃ n : ℕ, B < n ∧ M < a n := by
  let j := B + M + 17
  have hj : 17 ≤ j := by unfold j; omega
  have hh := frequent_large hj
  have hp := lt_of_lt_of_le (by positivity) hh
  obtain ⟨n, hn⟩ := card_pos.mp (Nat.pos_of_mul_pos_left hp)
  obtain ⟨hi, ha⟩ := mem_filter.mp hn
  have hn' := (mem_Ioc.mp hi).1
  have hb : B ≤ 2*j-8 := by unfold j; omega
  have hm : M < j-15 := by unfold j; omega
  exact ⟨n, lt_trans (lt_of_le_of_lt hb Nat.lt_two_pow_self) hn', by nlinarith⟩

def ordered (n : ℕ) := (range n).filter fun k =>
  (intervalCount k).Prime ∧ (intervalCount (n-k)).Prime

theorem pos_of_good {k : ℕ} (hk : (intervalCount k).Prime) : 0 < k := by
  by_contra! h
  rw [show k = 0 by omega] at hk
  exact (by decide : ¬ (intervalCount 0).Prime) hk

theorem mem_ordered {n k : ℕ} : k ∈ ordered n ↔
    (intervalCount k).Prime ∧ (intervalCount (n-k)).Prime := by
  simp only [ordered, mem_filter, mem_range]
  exact ⟨And.right, fun h => ⟨by have := pos_of_good h.2; omega, h⟩⟩

theorem swap {n k : ℕ} (hk : k ∈ ordered n) : n-k ∈ ordered n := by
  obtain ⟨h, h'⟩ := mem_ordered.mp hk
  have := pos_of_good h'
  rw [mem_ordered, show n-(n-k) = k by omega]
  exact ⟨h', h⟩

theorem small_mem {n k : ℕ} (hk : k ∈ ordered n) : min k (n-k) ∈ reps n := by
  obtain ⟨h, h'⟩ := mem_ordered.mp hk
  have hk₁ := pos_of_good h
  have hk₂ := pos_of_good h'
  apply mem_filter.mpr
  refine ⟨mem_Icc.mpr ⟨by omega, by omega⟩, ?_⟩
  rcases le_total k (n-k) with hl | hl
  · rw [min_eq_left hl]
    exact ⟨h, h'⟩
  · rw [min_eq_right hl, show n-(n-k) = k by omega]
    exact ⟨h', h⟩

theorem collapse {n x z : ℕ} (ha : a n ≤ 1) (hx : x ∈ ordered n)
    (hz : z ∈ ordered n) : x = z ∨ x+z = n := by
  have h : (reps n).card ≤ 1 := ha
  have he := card_le_one.mp h _ (small_mem hx) _ (small_mem hz)
  have := pos_of_good (mem_ordered.mp hx).2
  have := pos_of_good (mem_ordered.mp hz).2
  omega

theorem ordered_small {n : ℕ} (ha : a n ≤ 1) : (ordered n).card ≤ 2 := by
  rcases (ordered n).eq_empty_or_nonempty with h | ⟨x, hx⟩
  · simp [h]
  refine (card_le_card (t := {x,n-x}) ?_).trans card_le_two
  intro z hz
  simp only [mem_insert, mem_singleton]
  have := collapse ha hx hz
  omega

theorem ordered_large {n : ℕ} (ha : 1 < a n) : 2 < (ordered n).card := by
  have h : 1 < (reps n).card := ha
  obtain ⟨x, hx, z, hz, hne⟩ := one_lt_card.mp h
  obtain ⟨hx', hp⟩ := mem_filter.mp hx
  obtain ⟨hz', hq⟩ := mem_filter.mp hz
  have hxl := (mem_Icc.mp hx').2
  have hzl := (mem_Icc.mp hz').2
  have h₁ := mem_ordered.mpr hp
  have h₂ := mem_ordered.mpr hq
  have h₃ : n - min x z ∈ ordered n := by
    rcases le_total x z with ht | ht
    · rw [min_eq_left ht]
      exact swap h₁
    · rw [min_eq_right ht]
      exact swap h₂
  have hs : ({x,z,n-min x z} : Finset ℕ) ⊆ ordered n := by simp [Finset.insert_subset_iff, h₁,h₂,h₃]
  have hc : ({x,z,n-min x z} : Finset ℕ).card = 3 := by
    simp [hne, show x ≠ n-min x z by omega, show z ≠ n-min x z by omega]
  exact lt_of_lt_of_le (by omega) (card_le_card hs)

def lost (n : ℕ) := ordered n \ ordered (n+1)
def gained (n : ℕ) := ordered (n+1) \ ordered n

theorem balance (n : ℕ) :
    (ordered (n+1)).card + (lost n).card = (ordered n).card + (gained n).card := by
  have h := card_sdiff_add_card_inter (ordered n) (ordered (n+1))
  have h' := card_sdiff_add_card_inter (ordered (n+1)) (ordered n)
  rw [inter_comm] at h'
  unfold lost gained
  omega

theorem last_bad {k : ℕ} (ha : a k ≤ 1) :
    ∃ n ≥ k, a n ≤ 1 ∧ 1 < a (n+1) ∧ (lost n).card < (gained n).card ∧
      (lost n).card ≤ 2 ∧ ∀ x ∈ lost n, ∀ z ∈ lost n, x ≠ z → x+z = n := by
  obtain ⟨u, hu, hau⟩ := unbounded k 1
  have h : ∃ n ≥ k, a n ≤ 1 ∧ 1 < a (n+1) := by
    by_contra! h
    have h' : ∀ m, k ≤ m → a m ≤ 1 := by
      intro m hm
      induction m, hm using Nat.le_induction with
      | base => exact ha
      | succ m hm ih => exact h m hm ih
    exact hau.not_ge (h' u (by omega))
  obtain ⟨n, hn, h₁, h₂⟩ := h
  have hs := ordered_small h₁
  have hl := ordered_large h₂
  have hb := balance n
  refine ⟨n, hn, h₁, h₂, by omega, (card_le_card sdiff_subset).trans hs, ?_⟩
  intro x hx z hz he
  exact (collapse h₁ (mem_sdiff.mp hx).1 (mem_sdiff.mp hz).1).resolve_left he

theorem of_boundary (h : ∀ n ≥ 53, (lost n).card < (gained n).card →
    ∃ x ∈ lost n, ∃ z ∈ lost n, x ≠ z ∧ x+z ≠ n) :
    (∀ n : ℕ, 9 < n → 0 < a n) ∧
     (∀ n : ℕ, 1 ≤ n → (a n = 1 ↔ n ∈ ([8, 10, 11, 26, 33, 50, 52] : List ℕ))) := by
  apply reduction.mpr
  intro k hk
  by_contra! ha
  obtain ⟨n, hn, _, _, hg, _, hc⟩ := last_bad ha
  obtain ⟨x, hx, z, hz, he, hne⟩ := h n (hk.trans hn) hg
  exact hne (hc x hx z hz he)

theorem mem_lost {n x : ℕ} : x ∈ lost n ↔
    x < n ∧ (intervalCount x).Prime ∧ (intervalCount (n-x)).Prime ∧
    ¬ (intervalCount (n-x+1)).Prime := by
  rw [lost, mem_sdiff, mem_ordered, mem_ordered]
  by_cases h : x < n
  · rw [show n+1-x = n-x+1 by omega]
    tauto
  · rw [show n-x = 0 by omega]
    simp [h, show ¬ (intervalCount 0).Prime by decide]

theorem mem_gained {n x : ℕ} : x ∈ gained n ↔
    x < n ∧ (intervalCount x).Prime ∧ ¬ (intervalCount (n-x)).Prime ∧
    (intervalCount (n-x+1)).Prime := by
  rw [gained, mem_sdiff, mem_ordered, mem_ordered]
  by_cases h : x < n
  · rw [show n+1-x = n-x+1 by omega]
    tauto
  · have hf : ¬ (intervalCount (n+1-x)).Prime := by
      rcases (show n+1-x = 0 ∨ n+1-x = 1 by omega) with h' | h' <;> rw [h'] <;> decide
    simp [h, hf]

theorem step_eq (y : ℕ) (hy : 0 < y) :
    intervalCount (y+1) + (if (y+1).Prime then 1 else 0) =
      intervalCount y + (if (2*y+1).Prime then 1 else 0) := by
  have he : ¬ Nat.Prime (2*y+1+1) := by
    rw [show 2*y+1+1 = 2*(y+1) by omega]
    exact not_prime_mul (by decide) (by omega)
  have h₁ := monotone_primeCounting (show y ≤ 2*y by omega)
  have h₂ := monotone_primeCounting (show y+1 ≤ 2*(y+1) by omega)
  have hu : primeCounting (2*(y+1)) = primeCounting (2*y) +
      (if (2*y+1).Prime then 1 else 0) := by
    rw [show 2*(y+1) = 2*y+1+1 by omega]
    unfold primeCounting primeCounting'
    rw [count_succ, if_neg he, add_zero, count_succ Nat.Prime (2*y+1)]
  have hl : primeCounting (y+1) = primeCounting y +
      (if (y+1).Prime then 1 else 0) := count_succ Nat.Prime _
  unfold intervalCount
  omega

theorem boundary_primes {n x : ℕ} (hx : x ∈ lost n ∪ gained n) :
    x < n ∧ (intervalCount x).Prime ∧
    ((n-x+1).Prime ↔ ¬ (2*(n-x)+1).Prime) ∧ (n-x)%6 ≠ 1 := by
  rw [mem_union, mem_lost, mem_gained] at hx
  have hl : x < n := by tauto
  have hh := step_eq (n-x) (by omega)
  have hne : intervalCount (n-x) ≠ intervalCount (n-x+1) := by
    intro he
    rw [he] at hx
    tauto
  have hp : (n-x+1).Prime ↔ ¬ (2*(n-x)+1).Prime := by
    split_ifs at hh <;> first | omega | tauto
  refine ⟨hl, by tauto, hp, ?_⟩
  intro h
  have ht : n-x ≠ 1 := by
    intro he
    rw [he] at hx
    have h1 : ¬ (intervalCount 1).Prime := by decide
    have h2 : ¬ (intervalCount (1+1)).Prime := by decide
    tauto
  have ha : ¬ Nat.Prime (n-x+1) := by
    rw [show n-x+1 = 2*(3*((n-x)/6)+1) by omega]
    exact not_prime_mul (by decide) (by omega)
  have hb : ¬ Nat.Prime (2*(n-x)+1) := by
    rw [show 2*(n-x)+1 = 3*(4*((n-x)/6)+1) by omega]
    exact not_prime_mul (by decide) (by omega)
  exact ha (hp.mpr hb)

theorem interval_unbounded (p : ℕ) : ∃ t, p ≤ intervalCount t := by
  by_contra! h
  have hπ (m : ℕ) : primeCounting (2^m) ≤ m*p := by
    induction m with
    | zero => simp
    | succ i ih =>
      rw [pow_succ', dyadic_step, add_mul, one_mul]
      exact Nat.add_le_add ih (h _).le
  let j := p+16
  have hj : 16 ≤ j := by unfold j; omega
  have he := error_small hj
  have he' : p+1 ≤ 2^j := by
    have := Nat.lt_two_pow_self (n := j)
    unfold j at *
    omega
  have hl : 2^(2*j) ≤ (2*j) * primeCounting (2^(2*j)) + 2*j + 1 :=
    pi_lower le_rfl
  have hu := hπ (2*j)
  rw [two_mul j, pow_add] at hl hu
  have hm : 2*j+1 < 32*(2*j)^2 := by nlinarith
  nlinarith only [hl, hm, Nat.mul_le_mul_left (2*j) hu,
    Nat.mul_le_mul he he', Nat.zero_le ((2*j)^2*p)]

theorem interval_le_add (i k : ℕ) :
    intervalCount (i+k) ≤ intervalCount i + k := by
  induction k with
  | zero => simp
  | succ k ih => exact (step (i+k)).trans (Nat.add_le_add_right ih 1)

theorem first_hit (p : ℕ) : ∃ t ≥ p, intervalCount t = p ∧
    ∀ i < t, intervalCount i < p := by
  have h := interval_unbounded p
  let t := Nat.find h
  have ht : p ≤ intervalCount t := Nat.find_spec h
  have hlo : ∀ i < t, intervalCount i < p := fun i hi => lt_of_not_ge (Nat.find_min h hi)
  have ht' := interval_le_add 0 t
  rw [zero_add, show intervalCount 0 = 0 by decide, zero_add] at ht'
  refine ⟨t, by omega, ?_, hlo⟩
  rcases Nat.eq_zero_or_pos t with he | he
  · omega
  have h' := hlo (t-1) (by omega)
  have h'' := step (t-1)
  rw [Nat.sub_add_cancel he] at h''
  omega

theorem long_gaps (K : ℕ) : ∃ t > K, ∀ i ≤ K, ¬ (intervalCount (t-i)).Prime := by
  let F := (K+2).factorial
  have hf : 0 < F := factorial_pos _
  obtain ⟨t, ht, he, hl⟩ := first_hit (F+K+2)
  refine ⟨t, by omega, ?_⟩
  intro i hi
  have hlo := interval_le_add (t-i) i
  rw [Nat.sub_add_cancel (show i ≤ t by omega)] at hlo
  have hup : intervalCount (t-i) ≤ F+K+2 := by
    rcases Nat.eq_zero_or_pos i with h | h
    · simp [h, he]
    · exact (hl (t-i) (by omega)).le
  let d := intervalCount (t-i) - F
  have hd : 2 ≤ d := by unfold d; omega
  have hd' : d ≤ K+2 := by unfold d; omega
  have he' : intervalCount (t-i) = F + d := by unfold d; omega
  rw [he']
  exact not_prime_of_dvd_of_lt (dvd_add (dvd_factorial (by omega) hd') (dvd_refl d))
    hd (by omega)
def multiples (d L : ℕ) : ℕ → ℕ
  | 0 => 1
  | e+1 =>
    let v := multiples d L e
    let offset := d * 2^e
    if offset < L then v ||| (v <<< offset) else v

theorem multiples_spec {d L i : ℕ} (hi : i < L) (e : ℕ) :
    (multiples d L e).testBit i = true ↔ ∃ q < 2^e, d*q = i := by
  induction e generalizing i with
  | zero =>
    rw [multiples, show (1 : ℕ) = 2^0 by rfl, testBit_two_pow]
    simp
  | succ e ih =>
    have hs : (multiples d L (e+1)).testBit i = true ↔
        (multiples d L e).testBit i = true ∨
        (d*2^e ≤ i ∧ (multiples d L e).testBit (i-d*2^e) = true) := by
      rw [multiples]
      split
      · simp only [testBit_or, testBit_shiftLeft, Bool.or_eq_true, Bool.and_eq_true,
          decide_eq_true_eq, ge_iff_le]
      · simp [show ¬ d*2^e ≤ i by omega]
    rw [hs, ih hi, ih (by omega), pow_succ 2 e]
    constructor
    · rintro (⟨q,hq,he⟩ | ⟨hle,q,hq,he⟩)
      · exact ⟨q, by omega, he⟩
      · exact ⟨2^e+q, by omega, by rw [mul_add]; omega⟩
    · rintro ⟨q,hq,rfl⟩
      rcases lt_or_ge q (2^e) with h | h
      · exact Or.inl ⟨q,h,rfl⟩
      · exact Or.inr ⟨Nat.mul_le_mul_left d h, q-2^e, by omega, Nat.mul_sub ..⟩

def composites (L e : ℕ) : ℕ → ℕ
  | 0 => 3
  | r+1 => composites L e r ||| (multiples (r+2) L e <<< (2*(r+2)))

def sieve (L e r : ℕ) := (2^L - 1) ^^^ (composites L e r &&& (2^L-1))

theorem composites_spec {i L e : ℕ} (hi : i < L) (he : L ≤ 2^e) (r : ℕ) :
    (composites L e r).testBit i = true ↔
      i < 2 ∨ ∃ d, 2 ≤ d ∧ d ≤ r+1 ∧ ∃ q, 2 ≤ q ∧ i = d*q := by
  induction r with
  | zero =>
    rw [composites, show (3 : ℕ) = 2^2-1 by rfl, testBit_two_pow_sub_one]
    simp
    omega
  | succ r ih =>
    rw [composites, testBit_or, Bool.or_eq_true, ih, testBit_shiftLeft, Bool.and_eq_true,
      decide_eq_true_eq, multiples_spec (by omega)]
    constructor
    · rintro ((h | ⟨d,hd,hr,hq⟩) | ⟨hb,q,_,hq⟩)
      · exact Or.inl h
      · exact Or.inr ⟨d, hd, by omega, hq⟩
      · exact Or.inr ⟨r+2, by omega, by omega, q+2, by omega,
          by rw [mul_add, mul_comm _ 2]; omega⟩
    · rintro (h | ⟨d,hd,hr,q,hq,rfl⟩)
      · exact Or.inl (Or.inl h)
      rcases lt_or_eq_of_le hr with h | h
      · exact Or.inl (Or.inr ⟨d, hd, by omega, q, hq, rfl⟩)
      · subst d
        have hle := Nat.le_mul_of_pos_left q (show 0 < r+1+1 by omega)
        right
        refine ⟨by rw [mul_comm 2]; exact Nat.mul_le_mul_left _ hq, q-2, by omega, ?_⟩
        rw [Nat.mul_sub, mul_comm _ 2]

theorem sieve_spec {i L e r : ℕ} (hi : i < L) (he : L ≤ 2^e)
    (hr : L ≤ (r+2)^2) : (sieve L e r).testBit i = true ↔ i.Prime := by
  have h : (composites L e r).testBit i = true ↔ ¬ i.Prime := by
    rw [composites_spec hi he]
    constructor
    · rintro (hl | ⟨d,hd,_,q,hq,rfl⟩)
      · exact fun h => hl.not_ge h.two_le
      · exact not_prime_mul (by omega) (by omega)
    · intro hp
      by_cases h : i < 2
      · exact Or.inl h
      have hs := minFac_sq_le_self (by omega) hp
      have ht : i.minFac ≤ r+1 := by nlinarith
      have hd := (minFac_prime (show i ≠ 1 by omega)).two_le
      have hq := minFac_le_div (show 0 < i by omega) hp
      exact Or.inr ⟨i.minFac, hd, ht, i/i.minFac, hd.trans hq,
        (Nat.mul_div_cancel' (minFac_dvd i)).symm⟩
  rw [sieve, testBit_xor, testBit_and, testBit_two_pow_sub_one, decide_eq_true hi]
  cases hb : (composites L e r).testBit i <;> simp [hb] at h ⊢ <;> tauto

def scan (p : ℕ) : ℕ → ℕ → ℕ → ℕ → ℕ
  | 0, _, _, s => s
  | j+1, i, c, s =>
    let v := c + (p.testBit (2*i+1)).toNat - (p.testBit (i+1)).toNat
    scan p j (i+1) v (s ||| ((p.testBit v).toNat <<< (i+1)))

def row (s k : ℕ) := if s.testBit k then (s >>> k) <<< (2*k) else 0

def combine (s : ℕ) : ℕ → ℕ × ℕ
  | 0 => (0,0)
  | k+1 =>
    let t := combine s k
    let r := row s (k+1)
    (t.1 ||| r, t.2 ||| (t.1 &&& r))

def SoundMask (s : ℕ) := ∀ k, s.testBit k = true → (intervalCount k).Prime

theorem scan_sound {p L : ℕ} (hp : ∀ k < L, p.testBit k = true ↔ k.Prime)
    {j i s : ℕ} (hi : 1 ≤ i) (hb : 2*(i+j) < L) (hs : SoundMask s) :
    SoundMask (scan p j i (intervalCount i) s) := by
  induction j generalizing i s with
  | zero => exact hs
  | succ j ih =>
    have he := step_eq i hi
    have h₁ := hp (2*i+1) (by omega)
    have h₂ := hp (i+1) (by omega)
    have hv : intervalCount i + (p.testBit (2*i+1)).toNat -
        (p.testBit (i+1)).toNat = intervalCount (i+1) := by
      simp only [← h₁, ← h₂] at he
      cases ha : p.testBit (2*i+1) <;> cases hc : p.testBit (i+1) <;>
        simp [ha,hc] at he ⊢ <;> omega
    rw [scan, hv]
    apply ih (by omega) (by omega)
    intro k hk
    rw [testBit_or, Bool.or_eq_true] at hk
    rcases hk with h | h
    · exact hs k h
    rw [testBit_shiftLeft, Bool.and_eq_true, decide_eq_true_eq] at h
    have ht := interval_le_add 0 (i+1)
    rw [zero_add, show intervalCount 0 = 0 by decide, zero_add] at ht
    cases he' : p.testBit (intervalCount (i+1)) with
    | false => simp [he'] at h
    | true =>
      have hx := (hp (intervalCount (i+1)) (by omega)).mp he'
      rw [he', Bool.toNat_true, show (1 : ℕ) = 2^0 by rfl, testBit_two_pow,
        decide_eq_true_eq] at h
      rwa [show k = i+1 by omega]

theorem row_sound {s : ℕ} (hs : SoundMask s) {n k : ℕ}
    (h : (row s k).testBit n = true) : k ∈ reps n := by
  unfold row at h
  split at h
  · rename_i hk
    rw [testBit_shiftLeft, Bool.and_eq_true, decide_eq_true_eq, testBit_shiftRight] at h
    have h₁ := hs k hk
    have h₂ := hs _ h.2
    have := pos_of_good h₁
    rw [show k + (n - 2*k) = n-k by omega] at h₂
    exact mem_filter.mpr ⟨mem_Icc.mpr ⟨by omega, by omega⟩, h₁, h₂⟩
  · simp at h

theorem combine_sound {s : ℕ} (hs : SoundMask s) (n B : ℕ) :
    ((combine s B).1.testBit n = true → ∃ k ≤ B, k ∈ reps n) ∧
    ((combine s B).2.testBit n = true → 1 < a n) := by
  induction B with
  | zero => simp [combine]
  | succ b ih =>
    rw [combine]
    simp only [testBit_or, testBit_and, Bool.or_eq_true, Bool.and_eq_true]
    constructor
    · rintro (h | h)
      · obtain ⟨k,hk,hr⟩ := ih.1 h
        exact ⟨k, by omega, hr⟩
      · exact ⟨b+1, le_rfl, row_sound hs h⟩
    · rintro (h | ⟨h,h'⟩)
      · exact ih.2 h
      obtain ⟨k,hk,hr⟩ := ih.1 h
      exact one_lt_card.mpr ⟨k,hr,b+1,row_sound hs h',by omega⟩

def covered (N L e r B : ℕ) : ℕ :=
  ((combine (scan (sieve L e r) N 1 1 0) B).2 >>> 53) &&& (2^(N-52)-1)

theorem covered_sound {N L e r B : ℕ} (hL : 2*(1+N) < L) (he : L ≤ 2^e)
    (hr : L ≤ (r+2)^2) (hc : covered N L e r B = 2^(N-52)-1)
    {n : ℕ} (h : 53 ≤ n) (hn : n ≤ N) : 1 < a n := by
  have hs := scan_sound (fun i hi => sieve_spec (i := i) hi he hr) (by decide : 1 ≤ 1)
    hL (show SoundMask 0 by intro i hi; simp at hi)
  rw [show intervalCount 1 = 1 by decide] at hs
  apply (combine_sound hs n B).2
  have hb := congrArg (fun x : ℕ => x.testBit (n-53)) hc
  simp only [covered, testBit_and, testBit_shiftRight, testBit_two_pow_sub_one,
    decide_eq_true (show n-53 < N-52 by omega), Bool.and_true, show 53+(n-53) = n by omega] at hb
  exact hb

def scanC (p : ℕ) : ℕ → ℕ → ℕ → ℕ
  | 0, _, c => c
  | j+1, i, c =>
    let v := c + (p.testBit (2*i+1)).toNat - (p.testBit (i+1)).toNat
    scanC p j (i+1) v

theorem scanC_correct {p L : ℕ} (hp : ∀ k < L, p.testBit k = true ↔ k.Prime)
    {j i : ℕ} (hi : 1 ≤ i) (hb : 2*(i+j) < L) :
    scanC p j i (intervalCount i) = intervalCount (i+j) := by
  induction j generalizing i with
  | zero => rfl
  | succ j ih =>
    have he := step_eq i hi
    have h₁ := hp (2*i+1) (by omega)
    have h₂ := hp (i+1) (by omega)
    have hv : intervalCount i + (p.testBit (2*i+1)).toNat -
        (p.testBit (i+1)).toNat = intervalCount (i+1) := by
      simp only [← h₁, ← h₂] at he
      cases ha : p.testBit (2*i+1) <;> cases hc : p.testBit (i+1) <;>
        simp [ha,hc] at he ⊢ <;> omega
    rw [scanC, hv, ih (by omega) (by omega), show i+1+j = i+(j+1) by omega]

theorem certify_mask {s B : ℕ} (hs : SoundMask s)
    (hc : ((combine s B).2 >>> 53) &&& (2^99948-1) = 2^99948-1)
    {n : ℕ} (hl : 53 ≤ n) (hu : n ≤ 100000) : 1 < a n := by
  apply (combine_sound hs n B).2
  have hb := congrArg (fun x : ℕ => x.testBit (n-53)) hc
  simp only [testBit_and, testBit_shiftRight, testBit_two_pow_sub_one,
    decide_eq_true (show n-53 < 99948 by omega), Bool.and_true, show 53+(n-53) = n by omega] at hb
  exact hb

set_option maxRecDepth 160000 in
set_option maxHeartbeats 5000000 in
theorem midpoint : intervalCount 50001 = 4459 := by
  have hp : ∀ i < 100003, (sieve 100003 17 316).testBit i = true ↔ i.Prime :=
    fun _ hi => sieve_spec hi (by decide) (by decide)
  have hh := scanC_correct (j := 50000) hp (by decide : 1 ≤ 1) (by decide)
  rw [show intervalCount 1 = 1 by decide, show 1+50000 = 50001 by decide] at hh
  exact hh.symm.trans (by decide +kernel)

def fullMask : ℕ :=
  let p := sieve 200003 18 446
  scan p 50000 1 1 0 ||| scan p 50000 50001 4459 0

theorem fullMask_sound : SoundMask fullMask := by
  have hp : ∀ i < 200003, (sieve 200003 18 446).testBit i = true ↔ i.Prime :=
    fun _ hi => sieve_spec hi (by decide) (by decide)
  have h0 : SoundMask 0 := by intro i hi; simp at hi
  have ha := scan_sound (j := 50000) hp (by decide : 1 ≤ 1) (by decide) h0
  have hb := scan_sound (j := 50000) hp (by decide : 1 ≤ 50001) (by decide) h0
  rw [show intervalCount 1 = 1 by decide] at ha
  rw [midpoint] at hb
  intro k hk
  unfold fullMask at hk
  rw [testBit_or, Bool.or_eq_true] at hk
  exact hk.elim (ha k) (hb k)

set_option maxRecDepth 160000 in
set_option maxHeartbeats 5000000 in
theorem certified : ((combine fullMask 1542).2 >>> 53) &&& (2^99948-1) = 2^99948-1 := by
  decide +kernel

theorem through_100000 {n : ℕ} (hl : 53 ≤ n) (hu : n ≤ 100000) : 1 < a n :=
  certify_mask fullMask_sound certified hl hu
#print axioms through_100000
#print axioms of_boundary
#print axioms long_gaps
end A239428
