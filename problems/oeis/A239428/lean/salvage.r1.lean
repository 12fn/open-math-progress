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
end A239428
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

namespace A239428.Sharp
open OMA.S_oeis_a239428
open Nat hiding log
open Finset Filter Topology
open Real (log)
noncomputable section

def terminals (b u : ℕ) : Finset ℕ :=
  (good b u).filter fun y => ¬ (intervalCount (y+1)).Prime

theorem last_in_level {b t p : ℕ} (hbt : b ≤ t) (hb : intervalCount b < p)
    (ht : p < intervalCount t) : ∃ y ∈ Ioc b t, intervalCount y = p ∧
      intervalCount (y+1) = p+1 := by
  induction t, hbt using Nat.le_induction with
  | base => omega
  | succ t h ih =>
    by_cases hh : p < intervalCount t
    · obtain ⟨y,hy,he⟩ := ih hh
      exact ⟨y, Ioc_subset_Ioc_right (Nat.le_succ _) hy, he⟩
    have ht' := step t
    have he : b < t := by
      by_contra! hn
      rw [show t = b by omega] at hh ht' ht
      omega
    exact ⟨t, mem_Ioc.mpr ⟨he, Nat.le_succ _⟩, by omega, by omega⟩

theorem terminal_levels {b t : ℕ} (hbt : b ≤ t) :
    primeCounting (intervalCount t) ≤ primeCounting (intervalCount b) +
      (terminals b t).card + 2 := by
  rw [← primesLE_card_eq_primeCounting, ← primesLE_card_eq_primeCounting]
  refine le_trans (card_le_card (t := ((intervalCount b).primesLE ∪
    (terminals b t).image intervalCount) ∪ {2, intervalCount t}) ?_)
    ((card_union_le ..).trans (Nat.add_le_add
      ((card_union_le ..).trans (Nat.add_le_add_left card_image_le _)) card_le_two))
  intro p hp
  obtain ⟨ht,hpr⟩ := mem_primesLE.mp hp
  by_cases h : p = 2 ∨ p = intervalCount t
  · exact mem_union.mpr (Or.inr (by simpa using h))
  apply mem_union_left
  rcases le_or_gt p (intervalCount b) with h' | h'
  · exact mem_union_left _ (mem_primesLE.mpr ⟨h', hpr⟩)
  obtain ⟨y,hy,hy',hy''⟩ := last_in_level hbt h' (by omega)
  apply mem_union_right
  refine mem_image.mpr ⟨y, mem_filter.mpr ⟨mem_filter.mpr ⟨hy, hy'.symm ▸ hpr⟩, ?_⟩,hy'⟩
  rw [hy'']
  intro hq
  have h₁ := hpr.eq_two_or_odd
  have h₂ := hq.eq_two_or_odd
  have := hpr.two_le
  omega

theorem terminal_mass :
    ∀ᶠ n : ℕ in atTop, 0.02*C^2*n ≤ ((terminals n (2*n)).card : ℝ) * log n ^ 2 := by
  have hc := Cpos
  filter_upwards [uniform_levels, pow_log_small 2 (by positivity : 0 < 0.01*C^2)]
    with n hn he
  have h : (primeCounting (intervalCount (2*n)) : ℝ) ≤
      primeCounting (intervalCount n) + ((terminals n (2*n)).card : ℝ) + 2 := by
    exact_mod_cast terminal_levels (show n ≤ 2*n by omega)
  linarith only [hn, he, mul_le_mul_of_nonneg_right h (sq_nonneg (log n))]

theorem pairs_lost (b u n : ℕ) :
    (((terminals b u) ×ˢ (terminals b u)).filter fun z => z.1+z.2 = n).card ≤
      (lost n).card := by
  apply card_le_card_of_injOn Prod.fst
  · rintro ⟨x,y⟩ h
    obtain ⟨hxy, he⟩ := mem_filter.mp h
    change x+y = n at he
    obtain ⟨hx,hy⟩ := mem_product.mp hxy
    obtain ⟨hyg,hyn⟩ := mem_filter.mp hy
    have hp := (mem_filter.mp hyg).2
    have := pos_of_good hp
    apply mem_lost.mpr
    change x < n ∧ _
    rw [show n-x = y by omega]
    exact ⟨by omega, (mem_filter.mp (mem_filter.mp hx).1).2, hp, hyn⟩
  · rintro ⟨x, y⟩ h ⟨x', y'⟩ h' he
    have h₁ : x+y=n := (mem_filter.mp h).2
    have h₂ : x'+y'=n := (mem_filter.mp h').2
    change x=x' at he
    exact Prod.ext he (show y=y' by omega)

theorem total_lost (b u : ℕ) :
    (terminals b u).card^2 ≤ ∑ n ∈ Ioc (2*b+1) (2*u), (lost n).card := by
  have h : Set.MapsTo (fun z : ℕ × ℕ => z.1+z.2) ↑(terminals b u ×ˢ terminals b u)
      ↑(Ioc (2*b+1) (2*u)) := by
    rintro ⟨x,y⟩ hxy
    obtain ⟨hx,hy⟩ := mem_product.mp hxy
    have h₁ := mem_Ioc.mp (mem_filter.mp (mem_filter.mp hx).1).1
    have h₂ := mem_Ioc.mp (mem_filter.mp (mem_filter.mp hy).1).1
    exact mem_Ioc.mpr ⟨by dsimp; omega, by dsimp; omega⟩
  rw [sq, ← card_product, card_eq_sum_card_fiberwise h]
  exact sum_le_sum fun n _ => pairs_lost b u n

theorem lost_le (n : ℕ) : (lost n).card ≤ 2*a n := by
  rw [two_mul]
  refine le_trans (card_le_card (t := ordered n) sdiff_subset) ?_
  refine le_trans (card_le_card (t := reps n ∪ (reps n).image (n-·)) ?_)
    ((card_union_le ..).trans (Nat.add_le_add le_rfl card_image_le))
  intro k hk
  have hh := small_mem hk
  have := pos_of_good (mem_ordered.mp hk).2
  rcases le_total k (n-k) with hl | hl
  · rw [min_eq_left hl] at hh
    exact mem_union_left _ hh
  · rw [min_eq_right hl] at hh
    exact mem_union_right _ (mem_image.mpr ⟨n-k, hh, by omega⟩)

theorem mass_large (M : ℕ) :
    ∀ᶠ b : ℕ in atTop, 2*b*M < (terminals b (2*b)).card^2 := by
  have hc := Cpos
  let D := (0.02 * C^2)^2
  have hd : 0 < D := by unfold D; positivity
  filter_upwards [terminal_mass, pow_log_small 4
    (by positivity : 0 < D/(2*M+1 : ℝ)), eventually_gt_atTop 1] with b hb hlog hb₁
  have hp : 0 < log b := Real.log_pos (by exact_mod_cast hb₁)
  have hs := pow_le_pow_left₀ (by positivity) hb 2
  have hl : (2*M+1 : ℝ) * (log b)^4 ≤ D*b := by
    rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity), mul_comm] at hlog
    exact hlog
  have ht : 2*(b:ℝ)*M < ((terminals b (2*b)).card : ℝ)^2 := by
    apply lt_of_mul_lt_mul_right _ (by positivity : 0 ≤ log b ^ 4)
    have hh := mul_le_mul_of_nonneg_left hl (Nat.cast_nonneg (α := ℝ) b)
    unfold D at hh
    linarith only [hs, hh, (by positivity : 0 < (b:ℝ)*log b^4)]
  exact_mod_cast ht

theorem large_every_interval (M : ℕ) :
    ∀ᶠ N : ℕ in atTop, ∃ n ∈ Ioc N (2*N), 2*M < (lost n).card ∧ M < a n := by
  obtain ⟨B,hB⟩ := eventually_atTop.mp (mass_large (2*M))
  filter_upwards [eventually_ge_atTop (2*B)] with N hN
  let b := N/2
  have h := (hB b (by unfold b; omega)).trans_le (total_lost b (2*b))
  have hex : ∃ n ∈ Ioc (2*b+1) (2*(2*b)), 2*M < (lost n).card := by
    by_contra! hh
    apply h.not_ge
    refine (sum_le_card_nsmul _ _ _ hh).trans ?_
    rw [smul_eq_mul, Nat.card_Ioc]
    exact Nat.mul_le_mul_right _ (by omega)
  obtain ⟨n, hn, hl⟩ := hex
  obtain ⟨h₁,h₂⟩ := mem_Ioc.mp hn
  have ha := lost_le n
  unfold b at h₁ h₂
  exact ⟨n, mem_Ioc.mpr ⟨by omega, by omega⟩, hl, by omega⟩

end
end A239428.Sharp

namespace A239428.Edge
open OMA.S_oeis_a239428 Finset

def conv (f g : ℕ → ℤ) (n : ℕ) : ℤ := ∑ x ∈ range (n+1), f x * g (n-x)
def shift (f : ℕ → ℤ) (x : ℕ) := f (x-1)
def Q (x : ℕ) : ℤ := if (intervalCount x).Prime then 1 else 0

theorem conv_comm (f g : ℕ → ℤ) (n : ℕ) : conv f g n = conv g f n := by
  unfold conv
  rw [← sum_range_reflect (fun x => f x * g (n-x))]
  apply sum_congr rfl
  intro i hi
  have := mem_range.mp hi
  rw [Nat.add_sub_cancel, show n-(n-i) = i by omega, mul_comm]

theorem conv_shift {f : ℕ → ℤ} (hf : f 0 = 0) (g : ℕ → ℤ) (n : ℕ) :
    conv (shift f) g (n+1) = conv f g n := by
  unfold conv
  rw [sum_range_succ']
  simp [shift, hf]

theorem conv_sub (f g h : ℕ → ℤ) (n : ℕ) :
    conv (f-g) h n = conv f h n - conv g h n := by
  simp only [conv, Pi.sub_apply, sub_mul, sum_sub_distrib]

theorem conv_square_sub (f g : ℕ → ℤ) (n : ℕ) :
    conv (f-g) (f-g) n = conv f f n + conv g g n - 2 * conv f g n := by
  rw [conv_sub, conv_comm f, conv_comm g, conv_sub, conv_sub, conv_comm g f]
  ring

theorem count_conv (n : ℕ) : conv Q Q n = ↑(ordered n).card := by
  unfold conv ordered
  rw [sum_range_succ, Nat.sub_self, show Q 0 = 0 by decide, mul_zero, add_zero, ← sum_boole]
  apply sum_congr rfl
  intro i hi
  unfold Q
  split_ifs <;> simp_all

abbrev rise (k : ℕ) := ¬ (intervalCount (k-1)).Prime ∧ (intervalCount k).Prime
abbrev fall (k : ℕ) := (intervalCount (k-1)).Prime ∧ ¬ (intervalCount k).Prime

def U (k : ℕ) : ℤ := if rise k then 1 else 0
def V (k : ℕ) : ℤ := if fall k then 1 else 0

theorem change_eq : Q - shift Q = U - V := by
  funext k
  simp only [Pi.sub_apply, shift, Q, U, V, rise, fall]
  split_ifs <;> simp_all

def like (n : ℕ) := (range (n+3)).filter fun x =>
  (rise x ∧ rise (n+2-x)) ∨ (fall x ∧ fall (n+2-x))

def mixed (n : ℕ) := (range (n+3)).filter fun x => rise x ∧ fall (n+2-x)

theorem like_eq (n : ℕ) :
    conv U U (n+2) + conv V V (n+2) = ↑(like n).card := by
  unfold conv like
  rw [← sum_add_distrib, ← sum_boole]
  apply sum_congr rfl
  intro x hx
  by_cases h₁ : (intervalCount (x-1)).Prime <;>
    by_cases h₂ : (intervalCount x).Prime <;>
    simp [U,V,rise,fall,h₁,h₂]

theorem mixed_eq (n : ℕ) :
    conv U V (n+2) = ↑(mixed n).card := by
  unfold conv mixed
  rw [← sum_boole]
  apply sum_congr rfl
  intro x hx
  unfold U V
  split_ifs <;> simp_all

theorem mixed_le (n : ℕ) : (mixed n).card ≤ (ordered (n+1)).card := by
  apply card_le_card
  intro x hx
  obtain ⟨_, ⟨_,h₁⟩, h₂,_⟩ := mem_filter.mp hx
  rw [show n+2-x-1 = n+1-x by omega] at h₂
  exact mem_ordered.mpr ⟨h₁,h₂⟩

theorem second_diff (n : ℕ) :
    ((ordered (n+2)).card : ℤ) + (ordered n).card - 2 * (ordered (n+1)).card =
      (like n).card - 2 * (mixed n).card := by
  have h : Q 0 = 0 := by decide
  have hh := congrArg (fun f => conv f f (n+2)) change_eq
  change conv (Q-shift Q) (Q-shift Q) (n+2) = conv (U-V) (U-V) (n+2) at hh
  rw [conv_square_sub, conv_square_sub, like_eq, mixed_eq,
    conv_shift h, conv_comm Q (shift Q) (n+1), conv_shift h,
    conv_comm Q (shift Q) (n+2), conv_shift h, count_conv, count_conv, count_conv] at hh
  exact hh

theorem obstruction {B i : ℕ} (hb : 1 < a B) (hbi : B < i) (hi : a i ≤ 1) :
    ∃ n ≥ B, (mixed n).card ≤ 2 ∧ 2 * (mixed n).card < (like n).card := by
  let T : Set ℕ := {v | ∃ k ≥ B, (ordered k).card = v}
  have hm : (ordered i).card ∈ T := ⟨i, hbi.le, rfl⟩
  let s := sInf T
  have hs : s ≤ 2 := (Nat.sInf_le hm).trans (ordered_small hi)
  have hmin : ∀ j ≥ B, s ≤ (ordered j).card :=
    fun j hj => Nat.sInf_le (show (ordered j).card ∈ T from ⟨j,hj,rfl⟩)
  have hex : ∃ k, B ≤ k ∧ (ordered k).card = s := Nat.sInf_mem ⟨_,hm⟩
  let k := Nat.find hex
  have hk : B ≤ k ∧ (ordered k).card = s := Nat.find_spec hex
  have hl := ordered_large hb
  have hbk : B < k := by
    by_contra! h
    rw [show k = B by omega] at hk
    omega
  let n := k-1
  have hn : B ≤ n := by unfold n; omega
  have he : n+1 = k := by unfold n; omega
  have hc : (ordered n).card ≠ s :=
    fun h => Nat.find_min hex (show n < k by omega) ⟨hn,h⟩
  have h₁ := hmin n hn
  have h₂ := hmin (n+2) (by omega)
  have h₃ := mixed_le n
  have h₄ := second_diff n
  rw [he] at h₃ h₄
  exact ⟨n, hn, by omega, by omega⟩

theorem of_edges {B : ℕ} (hB : 53 ≤ B) (hbase : ∀ k, 53 ≤ k → k ≤ B → 1 < a k)
    (h : ∀ n ≥ B, (like n).card = 0 ∨ (like n).card + 4 ≤ 4 * (mixed n).card) :
    (∀ n : ℕ, 9 < n → 0 < a n) ∧
    (∀ n : ℕ, 1 ≤ n → (a n = 1 ↔ n ∈ ([8, 10, 11, 26, 33, 50, 52] : List ℕ))) := by
  apply reduction.mpr
  intro k hk
  rcases le_or_gt k B with hle | hgt
  · exact hbase k hk hle
  by_contra! ha
  obtain ⟨n, hn, hx, hpos⟩ := obstruction (hbase _ hB le_rfl) hgt ha
  have := h n hn
  omega

theorem reduce_to_changes
    (h : ∀ n ≥ 100000, (like n).card = 0 ∨ (like n).card + 4 ≤ 4 * (mixed n).card) :
    (∀ n : ℕ, 9 < n → 0 < a n) ∧
    (∀ n : ℕ, 1 ≤ n → (a n = 1 ↔ n ∈ ([8, 10, 11, 26, 33, 50, 52] : List ℕ))) :=
  of_edges (by decide) (fun _ hl hu => through_100000 hl hu) h


open Filter A239428.Sharp

def starts (b u : ℕ) := (Ioc b u).filter rise

theorem first_in_level {b t p : ℕ} (hbt : b ≤ t) (hb : intervalCount b < p)
    (ht : p ≤ intervalCount t) : ∃ y ∈ Ioc b t, intervalCount y = p ∧
      intervalCount (y-1) + 1 = p := by
  induction t, hbt using Nat.le_induction with
  | base => omega
  | succ t h ih =>
    by_cases hh : p ≤ intervalCount t
    · obtain ⟨y,hy,he⟩ := ih hh
      exact ⟨y, Ioc_subset_Ioc_right (Nat.le_succ _) hy, he⟩
    have ht' := step t
    exact ⟨t+1, mem_Ioc.mpr ⟨by omega, le_rfl⟩, by omega, by rw [Nat.add_sub_cancel]; omega⟩

theorem start_levels {b t : ℕ} (hbt : b ≤ t) :
    Nat.primeCounting (intervalCount t) ≤ Nat.primeCounting (intervalCount b) +
      (starts b t).card + 2 := by
  rw [← Nat.primesLE_card_eq_primeCounting, ← Nat.primesLE_card_eq_primeCounting]
  refine le_trans (card_le_card (t := ((intervalCount b).primesLE ∪
    (starts b t).image intervalCount) ∪ {2,3}) ?_)
    ((card_union_le ..).trans (Nat.add_le_add
      ((card_union_le ..).trans (Nat.add_le_add_left card_image_le _)) card_le_two))
  intro p hp
  obtain ⟨ht,hpr⟩ := Nat.mem_primesLE.mp hp
  by_cases h : p = 2 ∨ p = 3
  · exact mem_union.mpr (Or.inr (by simpa using h))
  apply mem_union_left
  rcases le_or_gt p (intervalCount b) with h' | h'
  · exact mem_union_left _ (Nat.mem_primesLE.mpr ⟨h', hpr⟩)
  obtain ⟨y,hy,hy',hy''⟩ := first_in_level hbt h' ht
  apply mem_union_right
  refine mem_image.mpr ⟨y, mem_filter.mpr ⟨hy, ?_,hy'.symm ▸ hpr⟩,hy'⟩
  intro hq
  have h₁ := hpr.eq_two_or_odd
  have h₂ := hq.eq_two_or_odd
  have := hpr.two_le
  omega

theorem many_starts :
    ∀ᶠ n : ℕ in atTop, 0.02*C^2*n ≤ ((starts n (2*n)).card : ℝ) * Real.log n ^ 2 := by
  have hc := Cpos
  filter_upwards [uniform_levels, pow_log_small 2 (by positivity : 0 < 0.01*C^2)]
    with n hn he
  have h : (Nat.primeCounting (intervalCount (2*n)) : ℝ) ≤
      Nat.primeCounting (intervalCount n) + ((starts n (2*n)).card : ℝ) + 2 := by
    exact_mod_cast start_levels (show n ≤ 2*n by omega)
  linarith only [hn, he, mul_le_mul_of_nonneg_right h (sq_nonneg (Real.log n))]

theorem mixed_sum (b : ℕ) :
    (starts b (2*b)).card * (terminals b (2*b)).card ≤
      ∑ n ∈ Ico (2*b) (4*b), (mixed n).card := by
  let T := starts b (2*b) ×ˢ terminals b (2*b)
  let f := fun z : ℕ × ℕ => z.1 + z.2 - 1
  have h : Set.MapsTo f ↑T ↑(Ico (2*b) (4*b)) := by
    rintro ⟨x,y⟩ hxy
    obtain ⟨hx,hy⟩ := mem_product.mp hxy
    have h₁ := mem_Ioc.mp (mem_filter.mp hx).1
    have h₂ := mem_Ioc.mp (mem_filter.mp (mem_filter.mp hy).1).1
    change x+y-1 ∈ Ico (2*b) (4*b)
    exact mem_Ico.mpr ⟨by omega, by omega⟩
  rw [← card_product, card_eq_sum_card_fiberwise h]
  apply sum_le_sum
  intro n hn
  apply card_le_card_of_injOn Prod.fst
  · rintro ⟨x,y⟩ hxy
    obtain ⟨hg, he⟩ := mem_filter.mp hxy
    obtain ⟨hx,hy⟩ := mem_product.mp hg
    obtain ⟨hl, hr⟩ := mem_filter.mp hx
    obtain ⟨hy',he'⟩ := mem_filter.mp hy
    obtain ⟨h₁,h₂⟩ := mem_filter.mp hy'
    have := (mem_Ioc.mp h₁).1
    change x+y-1=n at he
    change x ∈ mixed n
    apply mem_filter.mpr
    refine ⟨mem_range.mpr (by omega), hr, ?_⟩
    rw [show n+2-x = y+1 by omega]
    exact ⟨by simpa using h₂,he'⟩
  · rintro ⟨x,y⟩ h₁ ⟨z,w⟩ h₂ he
    obtain ⟨ha, ha'⟩ := mem_filter.mp h₁
    obtain ⟨hb, hb'⟩ := mem_filter.mp h₂
    have h₃ := (mem_Ioc.mp (mem_filter.mp (mem_product.mp ha).1).1).1
    change x+y-1 = n at ha'
    change z+w-1 = n at hb'
    change x=z at he
    exact Prod.ext he (show y=w by omega)

theorem mixed_large (M : ℕ) :
    ∀ᶠ b : ℕ in atTop, 2*b*M < ∑ n ∈ Ico (2*b) (4*b), (mixed n).card := by
  have hc := Cpos
  let D := (0.02 * C^2)^2
  have hd : 0 < D := by unfold D; positivity
  filter_upwards [terminal_mass, many_starts, pow_log_small 4
    (by positivity : 0 < D/(2*M+1 : ℝ)), eventually_gt_atTop 1] with b hb hs hlog hb₁
  have hp : 0 < Real.log b := Real.log_pos (by exact_mod_cast hb₁)
  have hx := mul_le_mul hs hb (by positivity) (by positivity)
  have hl : (2*M+1 : ℝ) * (Real.log b)^4 ≤ D*b := by
    rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity), mul_comm] at hlog
    exact hlog
  have ht : 2*(b:ℝ)*M < ((starts b (2*b)).card : ℝ)*(terminals b (2*b)).card := by
    apply lt_of_mul_lt_mul_right _ (by positivity : 0 ≤ Real.log b ^ 4)
    have hh := mul_le_mul_of_nonneg_left hl (Nat.cast_nonneg (α := ℝ) b)
    unfold D at hh
    linarith only [hx, hh, (by positivity : 0 < (b:ℝ)*Real.log b^4)]
  exact lt_of_lt_of_le (by exact_mod_cast ht) (mixed_sum b)

theorem imbalance {l u : ℕ} (h : l ≤ u) :
    ((∑ n ∈ Ico l u, (like n).card : ℕ) : ℤ) -
       2 * ((∑ n ∈ Ico l u, (mixed n).card : ℕ) : ℤ) =
      (↑(ordered (u+1)).card - ↑(ordered u).card) -
      (↑(ordered (l+1)).card - ↑(ordered l).card) := by
  let d (n : ℕ) : ℤ := (ordered (n+1)).card - (ordered n).card
  rw [Nat.cast_sum, Nat.cast_sum, mul_sum, ← sum_sub_distrib]
  refine Eq.trans ?_ (sum_Ico_sub d h)
  apply sum_congr rfl
  intro n _
  rw [← second_diff]
  unfold d
  ring

theorem imbalance_bound {l u : ℕ} (h : l ≤ u) :
    ∑ n ∈ Ico l u, (like n).card ≤
      2 * (∑ n ∈ Ico l u, (mixed n).card) + u+1+l := by
  have hh (m : ℕ) : (ordered m).card ≤ m :=
    (card_filter_le _ _).trans (card_range _).le
  have := imbalance h
  have h₁ := hh (u+1)
  have h₂ := hh l
  omega

theorem averaged_edges (M : ℕ) :
    ∀ᶠ b : ℕ in atTop, ∑ n ∈ Ico (2*b) (4*b), ((like n).card + M) <
      3 * (∑ n ∈ Ico (2*b) (4*b), (mixed n).card) := by
  filter_upwards [mixed_large (M+4), eventually_gt_atTop 0] with b hb h
  have h₁ := imbalance_bound (show 2*b ≤ 4*b by omega)
  rw [sum_add_distrib, sum_const, smul_eq_mul, Nat.card_Ico, show 4*b-2*b=2*b by omega]
  rw [mul_add] at hb
  omega

def gate (m : ℕ) : Prop :=
  m = 1 ∨ (3 ≤ m ∧ (2*(m/2)+1).Prime)

def phase (v : ℕ) : Prop := v = 2 ∨ (3 ≤ v ∧ v%2 = 1)

def event (k : ℕ) : Prop :=
  2 ≤ k ∧ (k.Prime ↔ ¬ (2*k-1).Prime) ∧
  gate (min (intervalCount (k-1)) (intervalCount k))

instance (k : ℕ) : Decidable (gate k) := by unfold gate; infer_instance
instance (k : ℕ) : Decidable (phase k) := by unfold phase; infer_instance
instance (k : ℕ) : Decidable (event k) := by unfold event; infer_instance

theorem gate_spec (m : ℕ) :
    gate m ↔ (m.Prime ↔ ¬ (m+1).Prime) := by
  by_cases h : 3 ≤ m
  · have hm : m ≠ 1 := by omega
    simp only [gate, h, hm, false_or, true_and]
    rcases (show m%2=0 ∨ m%2=1 by omega) with he | he
    · have hn : ¬ m.Prime := by
        intro hp
        have := hp.eq_two_or_odd
        omega
      rw [show 2*(m/2)+1 = m+1 by omega]
      tauto
    · have hn : ¬ (m+1).Prime := by
        intro hp
        have := hp.eq_two_or_odd
        omega
      rw [show 2*(m/2)+1 = m by omega]
      tauto
  · interval_cases m <;> decide

theorem phase_spec (m : ℕ) (hg : gate m) :
    (phase m ↔ m.Prime) ∧ (phase (m+1) ↔ (m+1).Prime) := by
  have h := (gate_spec m).mp hg
  unfold phase
  have h1 : m.Prime → m = 2 ∨ m%2 = 1 := fun hp => hp.eq_two_or_odd
  have h2 : (m+1).Prime → m+1 = 2 ∨ (m+1)%2 = 1 := fun hp => hp.eq_two_or_odd
  rcases hg with h' | ⟨h', _⟩
  · subst m
    decide
  · by_cases hp : m.Prime
    · have := h1 hp
      have hn := h.mp hp
      simp [hp, hn]
      omega
    · have hq : (m+1).Prime := by tauto
      have := h2 hq
      simp [hp,hq]
      omega

theorem event_step {k : ℕ} (hk : 2 ≤ k) :
    intervalCount k + (if k.Prime then 1 else 0) =
      intervalCount (k-1) + (if (2*k-1).Prime then 1 else 0) := by
  have h := step_eq (k-1) (by omega)
  rwa [show k-1+1=k by omega, show 2*(k-1)+1=2*k-1 by omega] at h

theorem reversal (k : ℕ) : event k ↔ (rise k ∨ fall k) := by
  by_cases hk : 2 ≤ k
  · have he := event_step hk
    unfold event rise fall
    by_cases ha : k.Prime ↔ ¬ (2*k-1).Prime
    · have h : intervalCount k = intervalCount (k-1)+1 ∨
          intervalCount (k-1) = intervalCount k+1 := by
        split_ifs at he <;> tauto
      rw [gate_spec]
      rcases h with h | h
      · rw [h, min_eq_left (by omega)]
        tauto
      · rw [h, min_eq_right (by omega)]
        tauto
    · have h : intervalCount k = intervalCount (k-1) := by
        split_ifs at he <;> first | omega | tauto
      rw [h]
      tauto
  · interval_cases k <;> decide

theorem event_phase {k : ℕ} (h : event k) :
    phase (intervalCount k) ↔ (intervalCount k).Prime := by
  obtain ⟨hk,ha,hg⟩ := h
  have he := event_step hk
  have hh : intervalCount k = intervalCount (k-1)+1 ∨
      intervalCount (k-1) = intervalCount k+1 := by
    split_ifs at he <;> tauto
  rcases hh with ht | ht
  · rw [min_eq_left (by omega)] at hg
    rw [ht]
    exact (phase_spec _ hg).2
  · rw [min_eq_right (by omega)] at hg
    exact (phase_spec _ hg).1

def aligned (n : ℕ) := (range (n+3)).filter fun x =>
  event x ∧ event (n+2-x) ∧ (phase (intervalCount x) ↔ phase (intervalCount (n+2-x)))

def opposed (n : ℕ) := (range (n+3)).filter fun x =>
  event x ∧ event (n+2-x) ∧ ¬ (phase (intervalCount x) ↔ phase (intervalCount (n+2-x)))

theorem aligned_eq (n : ℕ) : aligned n = like n := by
  apply filter_congr
  intro x _
  by_cases hx : event x
  · by_cases hy : event (n+2-x)
    · rw [event_phase hx, event_phase hy, reversal, reversal]
      unfold rise fall
      tauto
    · rw [reversal] at hy
      rw [reversal, reversal]
      tauto
  · rw [reversal] at hx
    rw [reversal, reversal]
    tauto

theorem opposed_card (n : ℕ) : (opposed n).card = 2*(mixed n).card := by
  have hs : ((opposed n).card : ℤ) = conv U V (n+2) + conv V U (n+2) := by
    unfold opposed conv
    rw [← sum_boole, ← sum_add_distrib]
    apply sum_congr rfl
    intro x _
    have haux (k : ℕ) : (event k ∧ phase (intervalCount k) ↔ rise k) ∧
        (event k ∧ ¬ phase (intervalCount k) ↔ fall k) := by
      by_cases h : event k
      · rw [event_phase h]
        rw [reversal] at h
        rw [reversal]
        unfold rise fall at *
        tauto
      · rw [reversal] at h
        rw [reversal]
        tauto
    have h₁ := haux x
    have h₂ := haux (n+2-x)
    unfold U V
    simp only [← h₁.1, ← h₁.2, ← h₂.1, ← h₂.2]
    by_cases hx : event x <;> by_cases hy : event (n+2-x) <;>
      simp [hx,hy]
    by_cases hx' : phase (intervalCount x) <;> by_cases hy' : phase (intervalCount (n+2-x)) <;> simp [hx',hy']
  rw [conv_comm V U, mixed_eq] at hs
  omega

theorem event_equations {n x : ℕ} (hx : event x) (hy : event (n+2-x)) :
    (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p+q = n+2) ∨
    (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p+q = 2*n+2) ∨
    (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 2*p+q = 2*n+3) := by
  obtain ⟨hx₁,hx₂,_⟩ := hx
  obtain ⟨hy₁,hy₂,_⟩ := hy
  by_cases h₁ : x.Prime
  · by_cases h₂ : (n+2-x).Prime
    · exact Or.inl ⟨_,_,h₁,h₂,by omega⟩
    · exact Or.inr (Or.inr ⟨_,_,h₁,not_not.mp (mt hy₂.mpr h₂),by omega⟩)
  · have hp := not_not.mp (mt hx₂.mpr h₁)
    by_cases h₂ : (n+2-x).Prime
    · exact Or.inr (Or.inr ⟨_,_,h₂,hp,by omega⟩)
    · exact Or.inr (Or.inl ⟨_,_,hp,not_not.mp (mt hy₂.mpr h₂),by omega⟩)

theorem phase_obstruction {B i : ℕ} (hb : 1 < a B) (hbi : B < i) (hi : a i ≤ 1) :
    ∃ n ≥ B, (opposed n).card ≤ 4 ∧ (opposed n).card < (aligned n).card := by
  obtain ⟨n,hn,h₁,h₂⟩ := obstruction hb hbi hi
  exact ⟨n, hn, by rw [opposed_card]; omega, by rw [aligned_eq, opposed_card]; exact h₂⟩
end A239428.Edge
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/488a1f5038b958de7e978b77c1df4cbd9fbff24b/proofs/mo-59653.R1.H1.lean#L8-L1191 (via LTS Wiki)
-- Prime number theorem by @hoodbroskillson. SPDX-License-Identifier: Apache-2.0
section kitPNT
/-!
 Prime Number Theorem kit (namespace `OMAPNT`), self-contained, pinned Mathlib

Route: Newman's analytic theorem (Zagier's version) in Mellin form, with the contour replaced by
rectangles, so only Mathlib's Cauchy-Goursat for rectangles is needed.

* `RI_pole`: rectangle Cauchy formula `∮ H(z)/z dz = 2πi H(0)` for `[-a,c]×[-b,b]`, `0<a≤c`.
* `newman` / `newman_real`: if `a` is bounded measurable on `[1,∞)` and `∫_1^∞ a(x)x^{-z-1}dx`
  extends holomorphically to an open set containing `Re z ≥ 0`, then `∫_1^X a(x)/x dx` converges.
* `taub`: monotone `S` with convergent `∫_1^X (S(x)/x - c)/x dx` has `S(x)/x → c`.
* `tendsto_psiAP`: PNT in arithmetic progressions, `ψ(x;q,b)/x → 1/φ(q)` for `b` a unit
  (input: Mathlib's `LFunctionResidueClassAux` and non-vanishing of Dirichlet L-functions).
* `tendsto_psi_div`, `tendsto_theta_div`, `tendsto_primeCounting_div`,
  `primeCounting_isEquivalent`, `tendsto_primeCounting_nat`: the PNT.
-/

open Complex MeasureTheory Filter Topology Set Asymptotics
open scoped Interval

namespace OMAPNT

/-!  Rectangle integrals -/

/-- Boundary integral of `f` over the rectangle `[x0,x1] × [y0,y1]` (counterclockwise). -/
noncomputable def RI (f : ℂ → ℂ) (x0 x1 y0 y1 : ℝ) : ℂ :=
  (∫ x : ℝ in x0..x1, f (x + y0 * I)) - (∫ x : ℝ in x0..x1, f (x + y1 * I)) +
    I * (∫ y : ℝ in y0..y1, f (x1 + y * I)) - I * (∫ y : ℝ in y0..y1, f (x0 + y * I))

theorem RI_eq_zero {f : ℂ → ℂ} {x0 x1 y0 y1 : ℝ}
    (H : DifferentiableOn ℂ f ([[x0, x1]] ×ℂ [[y0, y1]])) : RI f x0 x1 y0 y1 = 0 := by
  have := Complex.integral_boundary_rect_eq_zero_of_differentiableOn f (x0 + y0 * I)
    (x1 + y1 * I) (by simpa using H)
  simpa [RI, smul_eq_mul] using this

theorem integral_b_div_sq_add_sq {a b : ℝ} (hb : 0 < b) :
    ∫ x : ℝ in (-a)..a, b / (x ^ 2 + b ^ 2) = 2 * Real.arctan (a / b) := by
  have hd : ∀ x ∈ [[-a, a]], HasDerivAt (fun x => Real.arctan (x / b)) (b / (x ^ 2 + b ^ 2)) x := by
    intro x _
    have h1 := (Real.hasDerivAt_arctan (x / b)).comp x ((hasDerivAt_id x).div_const b)
    have hb' : b ≠ 0 := hb.ne'
    have h2 : (1 / (1 + (x / b) ^ 2) * (1 / b)) = b / (x ^ 2 + b ^ 2) := by
      field_simp; ring
    rw [h2] at h1; exact h1
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd]
  · simp [neg_div, Real.arctan_neg]; ring
  · apply ContinuousOn.intervalIntegrable
    apply ContinuousOn.div continuousOn_const (by fun_prop)
    intro x _; positivity

theorem inv_sub_inv_horiz (x b : ℝ) (hb : 0 < b) :
    ((x : ℂ) + (-b : ℝ) * I)⁻¹ - ((x : ℂ) + b * I)⁻¹ = 2 * I * ((b / (x ^ 2 + b ^ 2) : ℝ) : ℂ) := by
  have h1 : ((x : ℂ) + (-b : ℝ) * I) ≠ 0 := by
    intro h; have := congrArg Complex.im h; simp at this; linarith
  have h2 : ((x : ℂ) + b * I) ≠ 0 := by
    intro h; have := congrArg Complex.im h; simp at this; linarith
  have h3 : ((x : ℂ) ^ 2 + (b : ℂ) ^ 2) ≠ 0 := by
    have : (0 : ℝ) < x ^ 2 + b ^ 2 := by positivity
    exact_mod_cast this.ne'
  have hp : ((x : ℂ) + (-b : ℝ) * I) * ((x : ℂ) + b * I) = (x : ℂ) ^ 2 + (b : ℂ) ^ 2 := by
    push_cast; ring_nf; rw [I_sq]; ring
  rw [inv_sub_inv h1 h2, hp, div_eq_iff h3]
  push_cast
  field_simp
  ring

theorem inv_sub_inv_vert (y a : ℝ) (ha : 0 < a) :
    I * ((a : ℂ) + y * I)⁻¹ - I * (((-a : ℝ) : ℂ) + y * I)⁻¹ =
      2 * I * ((a / (y ^ 2 + a ^ 2) : ℝ) : ℂ) := by
  have h1 : ((a : ℂ) + y * I) ≠ 0 := by
    intro h; have := congrArg Complex.re h; simp at this; linarith
  have h2 : (((-a : ℝ) : ℂ) + y * I) ≠ 0 := by
    intro h; have := congrArg Complex.re h; simp at this; linarith
  have h3 : ((y : ℂ) ^ 2 + (a : ℂ) ^ 2) ≠ 0 := by
    have : (0 : ℝ) < y ^ 2 + a ^ 2 := by positivity
    exact_mod_cast this.ne'
  have hp : ((a : ℂ) + y * I) * (((-a : ℝ) : ℂ) + y * I) = -((y : ℂ) ^ 2 + (a : ℂ) ^ 2) := by
    push_cast; ring_nf; rw [I_sq]; ring
  rw [← mul_sub, inv_sub_inv h1 h2, hp]
  push_cast
  field_simp
  ring

theorem ii_inv_horiz {c : ℝ} (hc : c ≠ 0) (x0 x1 : ℝ) :
    IntervalIntegrable (fun x : ℝ => ((x : ℂ) + c * I)⁻¹) volume x0 x1 := by
  apply Continuous.intervalIntegrable
  exact Continuous.inv₀ (by fun_prop) (fun x h => by
    have := congrArg Complex.im h; simp at this; exact hc this)

theorem ii_inv_vert {c : ℝ} (hc : c ≠ 0) (y0 y1 : ℝ) :
    IntervalIntegrable (fun y : ℝ => ((c : ℂ) + y * I)⁻¹) volume y0 y1 := by
  apply Continuous.intervalIntegrable
  exact Continuous.inv₀ (by fun_prop) (fun x h => by
    have := congrArg Complex.re h; simp at this; exact hc this)

theorem RI_inv_sym {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    RI (fun z => z⁻¹) (-a) a (-b) b = 2 * Real.pi * I := by
  unfold RI
  have e1 : (∫ x : ℝ in (-a)..a, ((x : ℂ) + ((-b : ℝ) : ℂ) * I)⁻¹) -
      (∫ x : ℝ in (-a)..a, ((x : ℂ) + (b : ℂ) * I)⁻¹)
      = 2 * I * (((2 * Real.arctan (a / b)) : ℝ) : ℂ) := by
    rw [← intervalIntegral.integral_sub (ii_inv_horiz (by linarith) _ _)
      (ii_inv_horiz hb.ne' _ _)]
    simp_rw [inv_sub_inv_horiz _ _ hb]
    rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_ofReal,
      integral_b_div_sq_add_sq hb]
  have e2 : I * (∫ y : ℝ in (-b)..b, ((a : ℂ) + y * I)⁻¹) -
      I * (∫ y : ℝ in (-b)..b, (((-a : ℝ) : ℂ) + y * I)⁻¹)
      = 2 * I * (((2 * Real.arctan (b / a)) : ℝ) : ℂ) := by
    rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul,
      ← intervalIntegral.integral_sub ((ii_inv_vert ha.ne' _ _).const_mul _)
        ((ii_inv_vert (by linarith) _ _).const_mul _)]
    simp_rw [inv_sub_inv_vert _ _ ha]
    rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_ofReal,
      integral_b_div_sq_add_sq ha]
  have hsplit : ∀ p q r t : ℂ, p - q + r - t = (p - q) + (r - t) := fun _ _ _ _ => by ring
  rw [hsplit, e1, e2]
  have hab : b / a = (a / b)⁻¹ := by rw [inv_div]
  rw [hab, Real.arctan_inv_of_pos (div_pos ha hb)]
  push_cast
  ring

/-- Integrability of `f` on the four sides of a rectangle. -/
def RIable (f : ℂ → ℂ) (x0 x1 y0 y1 : ℝ) : Prop :=
  IntervalIntegrable (fun x : ℝ => f (x + y0 * I)) volume x0 x1 ∧
  IntervalIntegrable (fun x : ℝ => f (x + y1 * I)) volume x0 x1 ∧
  IntervalIntegrable (fun y : ℝ => f (x1 + y * I)) volume y0 y1 ∧
  IntervalIntegrable (fun y : ℝ => f (x0 + y * I)) volume y0 y1

theorem RIable_of_contOn {f : ℂ → ℂ} {x0 x1 y0 y1 : ℝ}
    (hf : ContinuousOn f ([[x0, x1]] ×ℂ [[y0, y1]] \ {0}))
    (hx0 : x0 ≠ 0) (hx1 : x1 ≠ 0) (hy0 : y0 ≠ 0) (hy1 : y1 ≠ 0) : RIable f x0 x1 y0 y1 := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> apply ContinuousOn.intervalIntegrable <;>
    refine hf.comp (Continuous.continuousOn (by fun_prop)) ?_ <;> intro t ht <;>
    simp only [Set.mem_sdiff, mem_reProdIm, mem_singleton_iff] <;>
    refine ⟨⟨by simp [ht], by simp [ht]⟩, fun h => ?_⟩ <;>
    first
    | (have := congrArg Complex.im h; simp at this; tauto)
    | (have := congrArg Complex.re h; simp at this; tauto)

theorem RI_add {f g : ℂ → ℂ} {x0 x1 y0 y1 : ℝ} (hf : RIable f x0 x1 y0 y1)
    (hg : RIable g x0 x1 y0 y1) :
    RI (fun z => f z + g z) x0 x1 y0 y1 = RI f x0 x1 y0 y1 + RI g x0 x1 y0 y1 := by
  unfold RI
  rw [intervalIntegral.integral_add hf.1 hg.1, intervalIntegral.integral_add hf.2.1 hg.2.1,
    intervalIntegral.integral_add hf.2.2.1 hg.2.2.1, intervalIntegral.integral_add hf.2.2.2 hg.2.2.2]
  ring

theorem RI_const_mul (k : ℂ) (f : ℂ → ℂ) (x0 x1 y0 y1 : ℝ) :
    RI (fun z => k * f z) x0 x1 y0 y1 = k * RI f x0 x1 y0 y1 := by
  unfold RI
  simp only [intervalIntegral.integral_const_mul]
  ring

theorem RI_congr {f g : ℂ → ℂ} {x0 x1 y0 y1 : ℝ} (h : ∀ z, z ≠ 0 → f z = g z)
    (hx0 : x0 ≠ 0) (hx1 : x1 ≠ 0) (hy0 : y0 ≠ 0) (hy1 : y1 ≠ 0) :
    RI f x0 x1 y0 y1 = RI g x0 x1 y0 y1 := by
  unfold RI
  have e1 : ∀ c : ℝ, c ≠ 0 → ∀ x : ℝ, f (x + c * I) = g (x + c * I) := fun c hc x =>
    h _ (fun h' => by have := congrArg Complex.im h'; simp at this; exact hc this)
  have e2 : ∀ c : ℝ, c ≠ 0 → ∀ y : ℝ, f (c + y * I) = g (c + y * I) := fun c hc y =>
    h _ (fun h' => by have := congrArg Complex.re h'; simp at this; exact hc this)
  simp only [e1 _ hy0, e1 _ hy1, e2 _ hx0, e2 _ hx1]

theorem RI_split {f : ℂ → ℂ} {x0 m x1 y0 y1 : ℝ}
    (h1 : IntervalIntegrable (fun x : ℝ => f (x + y0 * I)) volume x0 m)
    (h2 : IntervalIntegrable (fun x : ℝ => f (x + y0 * I)) volume m x1)
    (h3 : IntervalIntegrable (fun x : ℝ => f (x + y1 * I)) volume x0 m)
    (h4 : IntervalIntegrable (fun x : ℝ => f (x + y1 * I)) volume m x1) :
    RI f x0 x1 y0 y1 = RI f x0 m y0 y1 + RI f m x1 y0 y1 := by
  unfold RI
  rw [← intervalIntegral.integral_add_adjacent_intervals h1 h2,
    ← intervalIntegral.integral_add_adjacent_intervals h3 h4]
  ring

theorem RI_inv {a b c : ℝ} (ha : 0 < a) (hb : 0 < b) (hac : a ≤ c) :
    RI (fun z => z⁻¹) (-a) c (-b) b = 2 * Real.pi * I := by
  rw [RI_split (m := a) (ii_inv_horiz (by simp; linarith) _ _) (ii_inv_horiz (by simp; linarith) _ _)
    (ii_inv_horiz hb.ne' _ _) (ii_inv_horiz hb.ne' _ _), RI_inv_sym ha hb, RI_eq_zero, add_zero]
  intro z hz
  apply DifferentiableAt.differentiableWithinAt
  apply differentiableAt_inv
  intro h
  rw [mem_reProdIm, h] at hz
  simp [uIcc_of_le hac] at hz
  linarith [hz.1]

theorem RI_pole {H : ℂ → ℂ} {V : Set ℂ} {a b c : ℝ} (ha : 0 < a) (hb : 0 < b) (hac : a ≤ c)
    (hV : IsOpen V) (hR : [[-a, c]] ×ℂ [[-b, b]] ⊆ V) (hH : DifferentiableOn ℂ H V) :
    RI (fun z => H z / z) (-a) c (-b) b = 2 * Real.pi * I * H 0 := by
  have h0 : (0 : ℂ) ∈ V := hR (by
    simp only [mem_reProdIm, zero_re, zero_im]
    exact ⟨mem_uIcc.mpr (Or.inl ⟨by linarith, by linarith⟩),
      mem_uIcc.mpr (Or.inl ⟨by linarith, by linarith⟩)⟩)
  have hg : DifferentiableOn ℂ (dslope H 0) V :=
    (differentiableOn_dslope (hV.mem_nhds h0)).mpr hH
  have hx0 : (-a) ≠ 0 := by linarith
  have hx1 : c ≠ 0 := by linarith
  have hy0 : (-b) ≠ 0 := by linarith
  have hy1 : b ≠ 0 := by linarith
  have hcongr : RI (fun z => H z / z) (-a) c (-b) b =
      RI (fun z => dslope H 0 z + H 0 * z⁻¹) (-a) c (-b) b := by
    apply RI_congr _ hx0 hx1 hy0 hy1
    intro z hz
    rw [dslope_of_ne _ hz, slope_def_field]
    field_simp
    ring
  have hgc : ContinuousOn (dslope H 0) ([[-a, c]] ×ℂ [[-b, b]] \ {0}) :=
    hg.continuousOn.mono (sdiff_subset.trans hR)
  have hic : ContinuousOn (fun z : ℂ => H 0 * z⁻¹) ([[-a, c]] ×ℂ [[-b, b]] \ {0}) := by
    apply ContinuousOn.mul continuousOn_const
    exact continuousOn_inv₀.mono (fun z hz => hz.2)
  rw [hcongr, RI_add (RIable_of_contOn hgc hx0 hx1 hy0 hy1) (RIable_of_contOn hic hx0 hx1 hy0 hy1),
    RI_const_mul, RI_inv ha hb hac, RI_eq_zero (hg.mono hR)]
  ring

/-!  Newman's analytic theorem, Mellin form -/

/-- Truncated Mellin transform `∫_1^X a(x) x^{-z-1} dx`. -/
noncomputable def GX (a : ℝ → ℝ) (X : ℝ) (z : ℂ) : ℂ :=
  ∫ x in (1 : ℝ)..X, (a x : ℂ) * (x : ℂ) ^ (-z - 1)

/-- Mellin transform `∫_1^∞ a(x) x^{-z-1} dx`. -/
noncomputable def Gint (a : ℝ → ℝ) (z : ℂ) : ℂ :=
  ∫ x in Ioi (1 : ℝ), (a x : ℂ) * (x : ℂ) ^ (-z - 1)

section analytic

variable {a : ℝ → ℝ} {B : ℝ}

theorem norm_integrand_le (hbd : ∀ x, 1 ≤ x → |a x| ≤ B) (z : ℂ) {x : ℝ} (hx : 1 ≤ x) :
    ‖(a x : ℂ) * (x : ℂ) ^ (-z - 1)‖ ≤ B * x ^ (-z.re - 1) := by
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, norm_cpow_eq_rpow_re_of_pos (by linarith)]
  simp only [sub_re, neg_re, one_re]
  exact mul_le_mul_of_nonneg_right (hbd x hx) (Real.rpow_nonneg (by linarith) _)

theorem aesm_integrand (hmeas : Measurable a) (z : ℂ) (μ : Measure ℝ) :
    AEStronglyMeasurable (fun x : ℝ => (a x : ℂ) * (x : ℂ) ^ (-z - 1)) μ := by
  apply Measurable.aestronglyMeasurable
  exact (Complex.measurable_ofReal.comp hmeas).mul (Complex.measurable_ofReal.pow_const _)

theorem integrableOn_integrand (hmeas : Measurable a) (hbd : ∀ x, 1 ≤ x → |a x| ≤ B)
    {z : ℂ} (hz : 0 < z.re) {c : ℝ} (hc : 1 ≤ c) :
    IntegrableOn (fun x : ℝ => (a x : ℂ) * (x : ℂ) ^ (-z - 1)) (Ioi c) := by
  refine Integrable.mono'
    ((integrableOn_Ioi_rpow_of_lt (by linarith : -z.re - 1 < -1) (by linarith)).const_mul B)
    (aesm_integrand hmeas z _) ?_
  refine (ae_restrict_iff' measurableSet_Ioi).mpr (Eventually.of_forall fun x hx => ?_)
  exact norm_integrand_le hbd z (le_trans hc (le_of_lt hx))

theorem tail_eq (hmeas : Measurable a) (hbd : ∀ x, 1 ≤ x → |a x| ≤ B)
    {z : ℂ} (hz : 0 < z.re) {X : ℝ} (hX : 1 ≤ X) :
    Gint a z - GX a X z = ∫ x in Ioi X, (a x : ℂ) * (x : ℂ) ^ (-z - 1) := by
  unfold Gint GX
  rw [intervalIntegral.integral_of_le hX, ← Ioc_union_Ioi_eq_Ioi hX,
    setIntegral_union (Ioc_disjoint_Ioi le_rfl) measurableSet_Ioi
      ((integrableOn_integrand hmeas hbd hz le_rfl).mono_set Ioc_subset_Ioi_self)
      (integrableOn_integrand hmeas hbd hz hX)]
  ring

theorem tail_bound (hmeas : Measurable a) (hbd : ∀ x, 1 ≤ x → |a x| ≤ B)
    {z : ℂ} (hz : 0 < z.re) {X : ℝ} (hX : 1 ≤ X) :
    ‖Gint a z - GX a X z‖ ≤ B * (X ^ (-z.re) / z.re) := by
  rw [tail_eq hmeas hbd hz hX]
  have hint := (integrableOn_Ioi_rpow_of_lt (by linarith : -z.re - 1 < -1)
    (by linarith : (0 : ℝ) < X)).const_mul B
  calc _ ≤ ∫ x in Ioi X, B * x ^ (-z.re - 1) := by
        refine norm_integral_le_of_norm_le hint ?_
        refine (ae_restrict_iff' measurableSet_Ioi).mpr (Eventually.of_forall fun x hx => ?_)
        exact norm_integrand_le hbd z (le_trans hX (le_of_lt hx))
    _ = B * (X ^ (-z.re) / z.re) := by
        rw [integral_const_mul, integral_Ioi_rpow_of_lt (by linarith) (by linarith)]
        congr 1
        rw [show -z.re - 1 + 1 = -z.re by ring, neg_div, div_neg, neg_neg]

theorem head_bound (hbd : ∀ x, 1 ≤ x → |a x| ≤ B)
    {z : ℂ} (hz : z.re < 0) {X : ℝ} (hX : 1 ≤ X) :
    ‖GX a X z‖ ≤ B * (X ^ (-z.re) / (-z.re)) := by
  have hB : 0 ≤ B := le_trans (abs_nonneg _) (hbd 1 le_rfl)
  have h0 : (0 : ℝ) ∉ [[1, X]] := by
    rw [uIcc_of_le hX]; intro h; linarith [h.1]
  unfold GX
  calc _ ≤ ∫ x in (1 : ℝ)..X, B * x ^ (-z.re - 1) := by
        refine intervalIntegral.norm_integral_le_of_norm_le hX
          (Eventually.of_forall fun x hx => norm_integrand_le hbd z (le_of_lt hx.1)) ?_
        exact (intervalIntegral.intervalIntegrable_rpow (Or.inr h0)).const_mul B
    _ = B * ((X ^ (-z.re) - 1) / (-z.re)) := by
        rw [intervalIntegral.integral_const_mul,
          integral_rpow (Or.inr ⟨by intro h; linarith, h0⟩)]
        congr 1
        rw [show -z.re - 1 + 1 = -z.re by ring, Real.one_rpow]
    _ ≤ B * (X ^ (-z.re) / (-z.re)) := by
        apply mul_le_mul_of_nonneg_left _ hB
        apply div_le_div_of_nonneg_right _ (by linarith)
        linarith

theorem rpow_neg_mul_exp {X σ : ℝ} (hX : 0 < X) :
    X ^ (-σ) * Real.exp (σ * Real.log X) = 1 := by
  rw [Real.rpow_def_of_pos hX, ← Real.exp_add]
  simp only [mul_neg, Real.exp_eq_one_iff]
  ring

theorem tail_bound_exp (hmeas : Measurable a) (hbd : ∀ x, 1 ≤ x → |a x| ≤ B)
    {z : ℂ} (hz : 0 < z.re) {X : ℝ} (hX : 1 ≤ X) :
    ‖Gint a z - GX a X z‖ * Real.exp (z.re * Real.log X) ≤ B / z.re := by
  have h := mul_le_mul_of_nonneg_right (tail_bound hmeas hbd hz hX)
    (Real.exp_pos (z.re * Real.log X)).le
  calc _ ≤ _ := h
    _ = B / z.re * (X ^ (-z.re) * Real.exp (z.re * Real.log X)) := by ring
    _ = B / z.re := by rw [rpow_neg_mul_exp (by linarith), mul_one]

theorem head_bound_exp (hbd : ∀ x, 1 ≤ x → |a x| ≤ B)
    {z : ℂ} (hz : z.re < 0) {X : ℝ} (hX : 1 ≤ X) :
    ‖GX a X z‖ * Real.exp (z.re * Real.log X) ≤ B / (-z.re) := by
  have h := mul_le_mul_of_nonneg_right (head_bound hbd hz hX)
    (Real.exp_pos (z.re * Real.log X)).le
  calc _ ≤ _ := h
    _ = B / (-z.re) * (X ^ (-z.re) * Real.exp (z.re * Real.log X)) := by ring
    _ = B / (-z.re) := by rw [rpow_neg_mul_exp (by linarith), mul_one]

theorem GX_differentiable (hmeas : Measurable a) (hbd : ∀ x, 1 ≤ x → |a x| ≤ B)
    {X : ℝ} (hX : 1 ≤ X) : Differentiable ℂ (GX a X) := by
  set f : ℝ → ℂ := (Ioc 1 X).indicator (fun t => (a t : ℂ)) with hf
  have hfe : ∀ z, GX a X z = mellin f (-z) := by
    intro z
    unfold GX mellin
    rw [intervalIntegral.integral_of_le hX]
    have : ∀ t : ℝ, (t : ℂ) ^ (-z - 1) • f t =
        (Ioc 1 X).indicator (fun t => (a t : ℂ) * (t : ℂ) ^ (-z - 1)) t := by
      intro t; by_cases ht : t ∈ Ioc 1 X <;> simp [f, ht, mul_comm]
    simp_rw [this]
    rw [setIntegral_indicator measurableSet_Ioc]
    have hsub : Ioi (0 : ℝ) ∩ Ioc 1 X = Ioc 1 X := inter_eq_right.mpr
      (fun t (ht : t ∈ Ioc 1 X) => show t ∈ Ioi (0 : ℝ) from by simp only [mem_Ioi]; linarith [ht.1])
    rw [hsub]
  have hfeq : GX a X = fun z => mellin f (-z) := funext hfe
  rw [hfeq]
  intro z
  have hm : DifferentiableAt ℂ (mellin f) (-z) := by
    refine mellin_differentiableAt_of_isBigO_rpow (a := -z.re + 1) (b := -z.re - 1) ?_ ?_ ?_ ?_ ?_
    · refine LocallyIntegrable.locallyIntegrableOn (Integrable.locallyIntegrable ?_) _
      rw [hf, integrable_indicator_iff measurableSet_Ioc]
      refine Measure.integrableOn_of_bounded (M := B) (by simp [Real.volume_Ioc])
        (Complex.measurable_ofReal.comp hmeas).aestronglyMeasurable ?_
      refine (ae_restrict_iff' measurableSet_Ioc).mpr (Eventually.of_forall fun x hx => ?_)
      simpa using hbd x (le_of_lt hx.1)
    · refine (isBigO_zero _ _).congr' ?_ EventuallyEq.rfl
      filter_upwards [eventually_gt_atTop X] with t ht
      simp [f, ht.not_ge]
    · simp
    · refine (isBigO_zero _ _).congr' ?_ EventuallyEq.rfl
      filter_upwards [Ioo_mem_nhdsGT (zero_lt_one' ℝ)] with t ht
      have : t ∉ Ioc 1 X := fun h => by linarith [h.1, ht.2]
      simp [f, this]
    · simp

  exact hm.comp z differentiableAt_id.neg

end analytic

/-!  Kernel estimates -/

/-- Newman's kernel numerator `X^z (1 + z^2/R^2)` with `L = log X`. -/
noncomputable def KN (L R : ℝ) (z : ℂ) : ℂ := Complex.exp (z * L) * (1 + z ^ 2 / (R : ℂ) ^ 2)

theorem KN_zero (L R : ℝ) : KN L R 0 = 1 := by simp [KN]

theorem KN_differentiable (L R : ℝ) : Differentiable ℂ (KN L R) := by
  unfold KN; fun_prop

theorem norm_PK (P z : ℂ) (L R : ℝ) :
    ‖P * KN L R z / z‖ = ‖P‖ * Real.exp (z.re * L) * ‖1 + z ^ 2 / (R : ℂ) ^ 2‖ / ‖z‖ := by
  unfold KN
  rw [norm_div, norm_mul, norm_mul, Complex.norm_exp]
  simp only [mul_re, ofReal_re, ofReal_im, mul_zero, sub_zero]
  ring

theorem pt_gen {P z : ℂ} {L R c d e : ℝ} (hP : ‖P‖ * Real.exp (z.re * L) ≤ c)
    (hq : ‖1 + z ^ 2 / (R : ℂ) ^ 2‖ ≤ d) (hz : e ≤ ‖z‖) (he : 0 < e) (hd : 0 ≤ d) :
    ‖P * KN L R z / z‖ ≤ c * d / e := by
  rw [norm_PK]
  have h1 : 0 ≤ ‖P‖ * Real.exp (z.re * L) := by positivity
  have hc : 0 ≤ c := le_trans h1 hP
  apply div_le_div₀ (mul_nonneg hc hd) (mul_le_mul hP hq (norm_nonneg _) hc) he hz

theorem q_top {z : ℂ} {R : ℝ} (hR : 0 < R) (hy : |z.im| = R) (hx : |z.re| ≤ R) :
    ‖1 + z ^ 2 / (R : ℂ) ^ 2‖ ≤ 3 * |z.re| / R := by
  set x := z.re
  set y := z.im
  have hz : z = x + y * I := (re_add_im z).symm
  have hy2 : (y : ℂ) ^ 2 = (R : ℂ) ^ 2 := by
    have : y ^ 2 = R ^ 2 := by rw [← sq_abs y, hy]
    exact_mod_cast this
  have hR2 : (R : ℂ) ^ 2 ≠ 0 := by exact_mod_cast (pow_pos hR 2).ne'
  have e : 1 + z ^ 2 / (R : ℂ) ^ 2 = ((x : ℂ) ^ 2 + 2 * x * y * I) / (R : ℂ) ^ 2 := by
    rw [eq_div_iff hR2, add_mul, div_mul_cancel₀ _ hR2, hz]
    linear_combination (-1 : ℂ) * hy2 + (y : ℂ) ^ 2 * I_sq
  rw [e, norm_div]
  have hn : ‖(x : ℂ) ^ 2 + 2 * x * y * I‖ ≤ |x| ^ 2 + 2 * |x| * |y| := by
    refine (norm_add_le _ _).trans (le_of_eq ?_)
    simp [Complex.norm_real]
  rw [norm_pow, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hR,
    div_le_div_iff₀ (by positivity) hR]
  have hx0 := abs_nonneg x
  rw [hy] at hn
  nlinarith [mul_le_mul_of_nonneg_left hx hx0]

theorem q_box {z : ℂ} {R : ℝ} (hR : 0 < R) (hx : |z.re| ≤ R) (hy : |z.im| ≤ R) :
    ‖1 + z ^ 2 / (R : ℂ) ^ 2‖ ≤ 5 := by
  have hzn : ‖z‖ ≤ 2 * R := by
    calc ‖z‖ = ‖(z.re : ℂ) + z.im * I‖ := by rw [re_add_im]
      _ ≤ ‖(z.re : ℂ)‖ + ‖(z.im : ℂ) * I‖ := norm_add_le _ _
      _ = |z.re| + |z.im| := by simp [Complex.norm_real]
      _ ≤ 2 * R := by linarith
  calc ‖1 + z ^ 2 / (R : ℂ) ^ 2‖ ≤ ‖(1 : ℂ)‖ + ‖z ^ 2 / (R : ℂ) ^ 2‖ := norm_add_le _ _
    _ = 1 + ‖z‖ ^ 2 / R ^ 2 := by
        rw [norm_div, norm_pow, norm_pow, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hR,
          norm_one]
    _ ≤ 1 + (2 * R) ^ 2 / R ^ 2 := by
        gcongr
    _ = 5 := by field_simp; ring

theorem abs_mul_exp_le {x L : ℝ} (hx : x ≤ 0) (hL : 0 < L) :
    |x| * Real.exp (x * L) ≤ 1 / L := by
  rw [abs_of_nonpos hx, le_div_iff₀ hL]
  have h1 := Real.add_one_le_exp (-(x * L))
  have h2 : Real.exp (-(x * L)) * Real.exp (x * L) = 1 := by
    rw [← Real.exp_add]; simp
  have h3 := Real.exp_pos (x * L)
  nlinarith

/-!  Newman's contour estimate -/

theorem ii_h {F : ℂ → ℂ} {S : Set ℂ} (hF : ContinuousOn F S) {c p q : ℝ}
    (h : ∀ x ∈ [[p, q]], (x : ℂ) + c * I ∈ S) :
    IntervalIntegrable (fun x : ℝ => F (x + c * I)) volume p q :=
  (hF.comp (Continuous.continuousOn (by fun_prop)) h).intervalIntegrable

theorem ii_v {F : ℂ → ℂ} {S : Set ℂ} (hF : ContinuousOn F S) {c p q : ℝ}
    (h : ∀ y ∈ [[p, q]], (c : ℂ) + y * I ∈ S) :
    IntervalIntegrable (fun y : ℝ => F (c + y * I)) volume p q :=
  (hF.comp (Continuous.continuousOn (by fun_prop)) h).intervalIntegrable

theorem memh {x c x0 x1 y0 y1 : ℝ} (hx : x ∈ [[x0, x1]]) (hc : c ∈ [[y0, y1]]) (hc0 : c ≠ 0) :
    (x : ℂ) + c * I ∈ [[x0, x1]] ×ℂ [[y0, y1]] \ {0} := by
  refine ⟨by simp [mem_reProdIm, hx, hc], fun h => ?_⟩
  have := congrArg Complex.im (mem_singleton_iff.mp h); simp at this; exact hc0 this

theorem memv {c y x0 x1 y0 y1 : ℝ} (hc : c ∈ [[x0, x1]]) (hy : y ∈ [[y0, y1]]) (hc0 : c ≠ 0) :
    (c : ℂ) + y * I ∈ [[x0, x1]] ×ℂ [[y0, y1]] \ {0} := by
  refine ⟨by simp [mem_reProdIm, hy, hc], fun h => ?_⟩
  have := congrArg Complex.re (mem_singleton_iff.mp h); simp at this; exact hc0 this

theorem uIcc_sub {x a b c d : ℝ} (hab : a ≤ b) (hcd : c ≤ d) (hca : c ≤ a) (hbd : b ≤ d)
    (hx : x ∈ [[a, b]]) : x ∈ [[c, d]] := by
  rw [uIcc_of_le hab] at hx; rw [uIcc_of_le hcd]; exact ⟨by linarith [hx.1], by linarith [hx.2]⟩

theorem nb {F : ℝ → ℂ} {C a b : ℝ} (hab : a ≤ b) (h : ∀ x ∈ Ioc a b, ‖F x‖ ≤ C) :
    ‖∫ x in a..b, F x‖ ≤ C * (b - a) := by
  have := intervalIntegral.norm_integral_le_of_norm_le_const (f := F) (C := C)
    (fun x hx => h x (by rwa [uIoc_of_le hab] at hx))
  rwa [abs_of_nonneg (by linarith)] at this

theorem norm9 (a1 a2 a3 f1 f2 f3 h1 h2 h3 : ℂ) :
    ‖(a1 - a2 + I * a3) + (f1 - f2 - I * f3) - (h1 - h2 - I * h3)‖ ≤
      ‖a1‖ + ‖a2‖ + ‖a3‖ + ‖f1‖ + ‖f2‖ + ‖f3‖ + ‖h1‖ + ‖h2‖ + ‖h3‖ := by
  have hI : ∀ w : ℂ, ‖I * w‖ = ‖w‖ := fun w => by rw [norm_mul, Complex.norm_I, one_mul]
  have e1 := norm_sub_le ((a1 - a2 + I * a3) + (f1 - f2 - I * f3)) (h1 - h2 - I * h3)
  have e2 := norm_add_le (a1 - a2 + I * a3) (f1 - f2 - I * f3)
  have e3 := norm_add_le (a1 - a2) (I * a3)
  have e4 := norm_sub_le a1 a2
  have e5 := norm_sub_le (f1 - f2) (I * f3)
  have e6 := norm_sub_le f1 f2
  have e7 := norm_sub_le (h1 - h2) (I * h3)
  have e8 := norm_sub_le h1 h2
  rw [hI] at e3 e5 e7
  linarith

section core

variable {a : ℝ → ℝ} {B : ℝ}

theorem newman_core (hmeas : Measurable a) (hbd : ∀ x, 1 ≤ x → |a x| ≤ B)
    {G : ℂ → ℂ} {U : Set ℂ} (hU : IsOpen U) (hHP : ∀ z : ℂ, 0 ≤ z.re → z ∈ U)
    (hG : DifferentiableOn ℂ G U) (hGeq : ∀ z : ℂ, 0 < z.re → G z = Gint a z)
    {R : ℝ} (hR : 0 < R) :
    ∃ C δ : ℝ, 0 < δ ∧ ∀ X : ℝ, 1 < X →
      2 * Real.pi * ‖G 0 - GX a X 0‖ ≤
        32 * B / R + C / Real.log X + C * Real.exp (-(δ * Real.log X)) := by
  have hB : 0 ≤ B := le_trans (abs_nonneg _) (hbd 1 le_rfl)
  have hK0 : IsCompact ([[0, R]] ×ℂ [[-R, R]]) := isCompact_uIcc.reProdIm isCompact_uIcc
  have hK0U : [[0, R]] ×ℂ [[-R, R]] ⊆ U := fun z hz => hHP z (by
    rw [mem_reProdIm, uIcc_of_le hR.le] at hz; exact hz.1.1)
  obtain ⟨δ0, hδ0, hthick⟩ := hK0.exists_cthickening_subset_open hU hK0U
  set δ := min δ0 R with hδdef
  have hδ : 0 < δ := lt_min hδ0 hR
  have hδR : δ ≤ R := min_le_right _ _
  have hδδ0 : δ ≤ δ0 := min_le_left _ _
  have hDU : [[-δ, R]] ×ℂ [[-R, R]] ⊆ U := by
    intro z hz
    rw [mem_reProdIm, uIcc_of_le (by linarith), uIcc_of_le (by linarith)] at hz
    by_cases h0 : 0 ≤ z.re
    · exact hK0U (by
        rw [mem_reProdIm, uIcc_of_le hR.le, uIcc_of_le (by linarith)]
        exact ⟨⟨h0, hz.1.2⟩, hz.2⟩)
    · apply hthick
      refine Metric.mem_cthickening_of_dist_le z ((z.im : ℂ) * I) δ0 _ ?_ ?_
      · rw [mem_reProdIm, uIcc_of_le hR.le, uIcc_of_le (by linarith)]
        simp only [mul_re, ofReal_re, I_re, mul_zero, ofReal_im, I_im, mul_one, sub_self,
          mul_im, add_zero]
        exact ⟨⟨le_rfl, hR.le⟩, hz.2⟩
      · rw [Complex.dist_eq]
        have : z - (z.im : ℂ) * I = (z.re : ℂ) := by
          apply Complex.ext <;> simp
        rw [this, Complex.norm_real, Real.norm_eq_abs, abs_of_neg (by linarith)]
        linarith [hz.1.1]
  have hDc : IsCompact ([[-δ, R]] ×ℂ [[-R, R]]) := isCompact_uIcc.reProdIm isCompact_uIcc
  obtain ⟨M0, hM0⟩ := hDc.exists_bound_of_continuousOn (hG.continuousOn.mono hDU)
  set M := max M0 0
  have hM : 0 ≤ M := le_max_right _ _
  have hGM : ∀ z ∈ [[-δ, R]] ×ℂ [[-R, R]], ‖G z‖ ≤ M :=
    fun z hz => (hM0 z hz).trans (le_max_left _ _)
  refine ⟨6 * M * δ / R ^ 2 + 10 * M * R / δ, δ, hδ, fun X hX => ?_⟩
  set L := Real.log X with hLdef
  have hL : 0 < L := Real.log_pos hX
  have hX1 : 1 ≤ X := hX.le
  set f : ℂ → ℂ := fun z => G z * KN L R z / z with hfdef
  set g : ℂ → ℂ := fun z => GX a X z * KN L R z / z with hgdef
  have hP1 : RI f (-δ) R (-R) R = 2 * Real.pi * I * G 0 := by
    have := RI_pole (H := fun z => G z * KN L R z) hδ hR hδR hU hDU
      (hG.mul (KN_differentiable L R).differentiableOn)
    rw [KN_zero, mul_one] at this
    exact this
  have hP2 : RI g (-R) R (-R) R = 2 * Real.pi * I * GX a X 0 := by
    have := RI_pole (H := fun z => GX a X z * KN L R z) hR hR le_rfl isOpen_univ (subset_univ _)
      ((GX_differentiable hmeas hbd hX1).mul (KN_differentiable L R)).differentiableOn
    rw [KN_zero, mul_one] at this
    exact this
  have hfc : ContinuousOn f ([[-δ, R]] ×ℂ [[-R, R]] \ {0}) := by
    apply ContinuousOn.div ((hG.continuousOn.mono (sdiff_subset.trans hDU)).mul
      (KN_differentiable L R).continuous.continuousOn) continuousOn_id
    intro z hz; exact hz.2
  have hgc : ContinuousOn g ([[-R, R]] ×ℂ [[-R, R]] \ {0}) := by
    apply ContinuousOn.div ((GX_differentiable hmeas hbd hX1).continuous.continuousOn.mul
      (KN_differentiable L R).continuous.continuousOn) continuousOn_id
    intro z hz; exact hz.2
  have hR0 : R ≠ 0 := hR.ne'
  have hmR0 : (-R) ≠ 0 := by linarith
  have hmRm : (-R) ∈ [[-R, R]] := left_mem_uIcc
  have hRm : R ∈ [[-R, R]] := right_mem_uIcc
  have hRmD : R ∈ [[-δ, R]] := right_mem_uIcc
  have hRδ : -R ≤ -δ := by linarith
  -- integrability
  have fb1 : IntervalIntegrable (fun x : ℝ => f (x + ((-R : ℝ) : ℂ) * I)) volume (-δ) 0 :=
    ii_h hfc (fun x hx => memh (uIcc_sub (by linarith) (by linarith) le_rfl hR.le hx) hmRm hmR0)
  have fb2 : IntervalIntegrable (fun x : ℝ => f (x + ((-R : ℝ) : ℂ) * I)) volume 0 R :=
    ii_h hfc (fun x hx => memh (uIcc_sub hR.le (by linarith) (by linarith) le_rfl hx) hmRm hmR0)
  have ft1 : IntervalIntegrable (fun x : ℝ => f (x + (R : ℂ) * I)) volume (-δ) 0 :=
    ii_h hfc (fun x hx => memh (uIcc_sub (by linarith) (by linarith) le_rfl hR.le hx) hRm hR0)
  have ft2 : IntervalIntegrable (fun x : ℝ => f (x + (R : ℂ) * I)) volume 0 R :=
    ii_h hfc (fun x hx => memh (uIcc_sub hR.le (by linarith) (by linarith) le_rfl hx) hRm hR0)
  have gb1 : IntervalIntegrable (fun x : ℝ => g (x + ((-R : ℝ) : ℂ) * I)) volume (-R) 0 :=
    ii_h hgc (fun x hx => memh (uIcc_sub (by linarith) (by linarith) le_rfl hR.le hx) hmRm hmR0)
  have gb2 : IntervalIntegrable (fun x : ℝ => g (x + ((-R : ℝ) : ℂ) * I)) volume 0 R :=
    ii_h hgc (fun x hx => memh (uIcc_sub hR.le (by linarith) (by linarith) le_rfl hx) hmRm hmR0)
  have gt1 : IntervalIntegrable (fun x : ℝ => g (x + (R : ℂ) * I)) volume (-R) 0 :=
    ii_h hgc (fun x hx => memh (uIcc_sub (by linarith) (by linarith) le_rfl hR.le hx) hRm hR0)
  have gt2 : IntervalIntegrable (fun x : ℝ => g (x + (R : ℂ) * I)) volume 0 R :=
    ii_h hgc (fun x hx => memh (uIcc_sub hR.le (by linarith) (by linarith) le_rfl hx) hRm hR0)
  have fr : IntervalIntegrable (fun y : ℝ => f ((R : ℂ) + y * I)) volume (-R) R :=
    ii_v hfc (fun y hy => memv hRmD hy hR0)
  have gr : IntervalIntegrable (fun y : ℝ => g ((R : ℂ) + y * I)) volume (-R) R :=
    ii_v hgc (fun y hy => memv hRm hy hR0)
  -- decomposition
  unfold RI at hP1 hP2
  rw [← intervalIntegral.integral_add_adjacent_intervals fb1 fb2,
    ← intervalIntegral.integral_add_adjacent_intervals ft1 ft2] at hP1
  rw [← intervalIntegral.integral_add_adjacent_intervals gb1 gb2,
    ← intervalIntegral.integral_add_adjacent_intervals gt1 gt2] at hP2
  have hA1 := intervalIntegral.integral_sub fb2 gb2
  have hA2 := intervalIntegral.integral_sub ft2 gt2
  have hA3 := intervalIntegral.integral_sub fr gr
  have key : 2 * Real.pi * I * (G 0 - GX a X 0) =
      ((∫ x in (0 : ℝ)..R, (f (x + ((-R : ℝ) : ℂ) * I) - g (x + ((-R : ℝ) : ℂ) * I))) -
        (∫ x in (0 : ℝ)..R, (f (x + (R : ℂ) * I) - g (x + (R : ℂ) * I))) +
        I * (∫ y in (-R)..R, (f ((R : ℂ) + y * I) - g ((R : ℂ) + y * I)))) +
      ((∫ x in (-δ)..0, f (x + ((-R : ℝ) : ℂ) * I)) - (∫ x in (-δ)..0, f (x + (R : ℂ) * I)) -
        I * (∫ y in (-R)..R, f (((-δ : ℝ) : ℂ) + y * I))) -
      ((∫ x in (-R)..0, g (x + ((-R : ℝ) : ℂ) * I)) - (∫ x in (-R)..0, g (x + (R : ℂ) * I)) -
        I * (∫ y in (-R)..R, g (((-R : ℝ) : ℂ) + y * I))) := by
    rw [mul_sub, ← hP1, ← hP2, hA1, hA2, hA3]
    ring
  -- pointwise bounds
  have hRpos2 : 0 < R ^ 2 := by positivity
  have pA : ∀ z : ℂ, 0 < z.re → z.re ≤ R → |z.im| = R → ‖f z - g z‖ ≤ 3 * B / R ^ 2 := by
    intro z h1 h2 h3
    have e : f z - g z = (Gint a z - GX a X z) * KN L R z / z := by
      simp only [hfdef, hgdef, hGeq z h1]; ring
    rw [e]
    have := pt_gen (L := L) (R := R) (P := Gint a z - GX a X z) (z := z)
      (tail_bound_exp hmeas hbd h1 hX1) (q_top hR h3 (by rw [abs_of_pos h1]; exact h2))
      (by rw [← h3]; exact abs_im_le_norm z) hR (by positivity)
    calc _ ≤ _ := this
      _ = 3 * B / R ^ 2 := by rw [abs_of_pos h1]; have := h1.ne'; field_simp
  have pAv : ∀ z : ℂ, z.re = R → |z.im| ≤ R → ‖f z - g z‖ ≤ 5 * B / R ^ 2 := by
    intro z h1 h3
    have h1' : 0 < z.re := h1 ▸ hR
    have e : f z - g z = (Gint a z - GX a X z) * KN L R z / z := by
      simp only [hfdef, hgdef, hGeq z h1']; ring
    rw [e]
    have := pt_gen (L := L) (R := R) (P := Gint a z - GX a X z) (z := z)
      (tail_bound_exp hmeas hbd h1' hX1) (q_box hR (by rw [h1, abs_of_pos hR]) h3)
      (by have := abs_re_le_norm z; rw [h1, abs_of_pos hR] at this; exact this) hR (by norm_num)
    calc _ ≤ _ := this
      _ = 5 * B / R ^ 2 := by rw [h1]; field_simp
  have pH : ∀ z : ℂ, -R ≤ z.re → z.re ≤ 0 → |z.im| = R → ‖g z‖ ≤ 3 * B / R ^ 2 := by
    intro z h1 h2 h3
    have hzR : |z.re| ≤ R := abs_le.mpr ⟨h1, by linarith⟩
    have hzn : R ≤ ‖z‖ := by rw [← h3]; exact abs_im_le_norm z
    rcases lt_or_eq_of_le h2 with h2 | h2
    · have := pt_gen (L := L) (R := R) (P := GX a X z) (z := z)
        (head_bound_exp hbd h2 hX1) (q_top hR h3 hzR) hzn hR (by positivity)
      calc _ ≤ _ := this
        _ = 3 * B / R ^ 2 := by
          rw [abs_of_neg h2]; have : z.re ≠ 0 := by linarith
          field_simp
    · have := pt_gen (L := L) (R := R) (P := GX a X z) (z := z) le_rfl (q_top hR h3 hzR) hzn hR
        (by positivity)
      rw [h2] at this
      simp only [abs_zero, mul_zero, zero_div] at this
      exact this.trans (by positivity)
  have pHv : ∀ z : ℂ, z.re = -R → |z.im| ≤ R → ‖g z‖ ≤ 5 * B / R ^ 2 := by
    intro z h1 h3
    have h1' : z.re < 0 := by linarith
    have := pt_gen (L := L) (R := R) (P := GX a X z) (z := z)
      (head_bound_exp hbd h1' hX1) (q_box hR (by rw [h1, abs_neg, abs_of_pos hR]) h3)
      (by have := abs_re_le_norm z; rw [h1, abs_neg, abs_of_pos hR] at this; exact this) hR
      (by norm_num)
    calc _ ≤ _ := this
      _ = 5 * B / R ^ 2 := by rw [h1, neg_neg]; field_simp
  have pF : ∀ z : ℂ, -δ ≤ z.re → z.re ≤ 0 → |z.im| = R → ‖f z‖ ≤ 3 * M / (R ^ 2 * L) := by
    intro z h1 h2 h3
    have hzR : |z.re| ≤ R := abs_le.mpr ⟨by linarith, by linarith⟩
    have hzD : z ∈ [[-δ, R]] ×ℂ [[-R, R]] := by
      rw [mem_reProdIm, uIcc_of_le (by linarith), uIcc_of_le (by linarith)]
      exact ⟨⟨h1, by linarith⟩, abs_le.mp h3.le⟩
    have hP : ‖G z‖ * Real.exp (z.re * L) ≤ M * Real.exp (z.re * L) :=
      mul_le_mul_of_nonneg_right (hGM z hzD) (Real.exp_pos _).le
    have := pt_gen (L := L) (R := R) (P := G z) (z := z) hP (q_top hR h3 hzR)
      (by rw [← h3]; exact abs_im_le_norm z) hR (by positivity)
    have hk := abs_mul_exp_le h2 hL
    calc ‖f z‖ = ‖G z * KN L R z / z‖ := rfl
      _ ≤ _ := this
      _ = 3 * M / R ^ 2 * (|z.re| * Real.exp (z.re * L)) := by field_simp
      _ ≤ 3 * M / R ^ 2 * (1 / L) := mul_le_mul_of_nonneg_left hk (by positivity)
      _ = 3 * M / (R ^ 2 * L) := by field_simp
  have pFv : ∀ z : ℂ, z.re = -δ → |z.im| ≤ R → ‖f z‖ ≤ 5 * M * Real.exp (-(δ * L)) / δ := by
    intro z h1 h3
    have hzD : z ∈ [[-δ, R]] ×ℂ [[-R, R]] := by
      rw [mem_reProdIm, uIcc_of_le (by linarith), uIcc_of_le (by linarith)]
      exact ⟨⟨by linarith, by linarith⟩, abs_le.mp h3⟩
    have hP : ‖G z‖ * Real.exp (z.re * L) ≤ M * Real.exp (-(δ * L)) := by
      rw [h1, neg_mul]
      exact mul_le_mul_of_nonneg_right (hGM z hzD) (Real.exp_pos _).le
    have := pt_gen (L := L) (R := R) (P := G z) (z := z) hP
      (q_box hR (by rw [h1, abs_neg, abs_of_pos hδ]; exact hδR) h3)
      (by have := abs_re_le_norm z; rw [h1, abs_neg, abs_of_pos hδ] at this; exact this) hδ
      (by norm_num)
    calc ‖f z‖ = ‖G z * KN L R z / z‖ := rfl
      _ ≤ _ := this
      _ = 5 * M * Real.exp (-(δ * L)) / δ := by ring
  -- integral bounds
  have habsR : |(-R)| = R := by rw [abs_neg, abs_of_pos hR]
  have n1 : ‖∫ x in (0 : ℝ)..R, (f (x + ((-R : ℝ) : ℂ) * I) - g (x + ((-R : ℝ) : ℂ) * I))‖ ≤
      3 * B / R ^ 2 * (R - 0) :=
    nb hR.le (fun x hx => pA _ (by simpa using hx.1) (by simpa using hx.2) (by simpa using habsR))
  have n2 : ‖∫ x in (0 : ℝ)..R, (f (x + (R : ℂ) * I) - g (x + (R : ℂ) * I))‖ ≤
      3 * B / R ^ 2 * (R - 0) :=
    nb hR.le (fun x hx => pA _ (by simpa using hx.1) (by simpa using hx.2)
      (by simp [abs_of_pos hR]))
  have n3 : ‖∫ y in (-R)..R, (f ((R : ℂ) + y * I) - g ((R : ℂ) + y * I))‖ ≤
      5 * B / R ^ 2 * (R - -R) :=
    nb (by linarith) (fun y hy => pAv _ (by simp) (by simpa using abs_le.mpr ⟨hy.1.le, hy.2⟩))
  have n4 : ‖∫ x in (-δ)..0, f (x + ((-R : ℝ) : ℂ) * I)‖ ≤ 3 * M / (R ^ 2 * L) * (0 - -δ) :=
    nb (by linarith) (fun x hx => pF _ (by simpa using hx.1.le) (by simpa using hx.2)
      (by simpa using habsR))
  have n5 : ‖∫ x in (-δ)..0, f (x + (R : ℂ) * I)‖ ≤ 3 * M / (R ^ 2 * L) * (0 - -δ) :=
    nb (by linarith) (fun x hx => pF _ (by simpa using hx.1.le) (by simpa using hx.2)
      (by simp [abs_of_pos hR]))
  have n6 : ‖∫ y in (-R)..R, f (((-δ : ℝ) : ℂ) + y * I)‖ ≤
      5 * M * Real.exp (-(δ * L)) / δ * (R - -R) :=
    nb (by linarith) (fun y hy => pFv _ (by simp) (by simpa using abs_le.mpr ⟨hy.1.le, hy.2⟩))
  have n7 : ‖∫ x in (-R)..0, g (x + ((-R : ℝ) : ℂ) * I)‖ ≤ 3 * B / R ^ 2 * (0 - -R) :=
    nb (by linarith) (fun x hx => pH _ (by simpa using hx.1.le) (by simpa using hx.2)
      (by simpa using habsR))
  have n8 : ‖∫ x in (-R)..0, g (x + (R : ℂ) * I)‖ ≤ 3 * B / R ^ 2 * (0 - -R) :=
    nb (by linarith) (fun x hx => pH _ (by simpa using hx.1.le) (by simpa using hx.2)
      (by simp [abs_of_pos hR]))
  have n9 : ‖∫ y in (-R)..R, g (((-R : ℝ) : ℂ) + y * I)‖ ≤ 5 * B / R ^ 2 * (R - -R) :=
    nb (by linarith) (fun y hy => pHv _ (by simp) (by simpa using abs_le.mpr ⟨hy.1.le, hy.2⟩))
  have hnorm : ‖2 * Real.pi * I * (G 0 - GX a X 0)‖ = 2 * Real.pi * ‖G 0 - GX a X 0‖ := by
    rw [norm_mul, norm_mul, norm_mul, Complex.norm_I, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos Real.pi_pos]
    simp
  rw [← hnorm, key]
  refine (norm9 _ _ _ _ _ _ _ _ _).trans ?_
  set e := Real.exp (-(δ * L)) with hedef
  have he : 0 ≤ e := (Real.exp_pos _).le
  have c1 : 3 * B / R ^ 2 * (R - 0) = 3 * B / R := by field_simp; ring
  have c3 : 5 * B / R ^ 2 * (R - -R) = 10 * B / R := by field_simp; ring
  have c7 : 3 * B / R ^ 2 * (0 - -R) = 3 * B / R := by field_simp; ring
  have c4 : 3 * M / (R ^ 2 * L) * (0 - -δ) = 3 * M * δ / R ^ 2 / L := by field_simp; ring
  have c6 : 5 * M * e / δ * (R - -R) = 10 * M * R / δ * e := by field_simp; ring
  have hCL : (6 * M * δ / R ^ 2 + 10 * M * R / δ) / L =
      6 * M * δ / R ^ 2 / L + 10 * M * R / δ / L := add_div _ _ _
  have hCe : (6 * M * δ / R ^ 2 + 10 * M * R / δ) * e =
      6 * M * δ / R ^ 2 * e + 10 * M * R / δ * e := add_mul _ _ _
  have p1 : 0 ≤ 10 * M * R / δ / L := by positivity
  have p2 : 0 ≤ 6 * M * δ / R ^ 2 * e := by positivity
  have c32 : 32 * B / R = 3 * B / R + 3 * B / R + 10 * B / R + 3 * B / R + 3 * B / R +
      10 * B / R := by ring
  have c44 : 6 * M * δ / R ^ 2 / L = 3 * M * δ / R ^ 2 / L + 3 * M * δ / R ^ 2 / L := by ring
  linarith

end core

section newmanthm

variable {a : ℝ → ℝ} {B : ℝ}

/-- **Newman's analytic theorem** (Mellin form): if `a` is bounded and measurable on `[1,∞)` and
its Mellin transform `∫_1^∞ a(x) x^{-z-1} dx` extends holomorphically to an open set containing
`Re z ≥ 0`, then `∫_1^X a(x)/x dx` converges to the value at `0`. -/
theorem newman (hmeas : Measurable a) (hbd : ∀ x, 1 ≤ x → |a x| ≤ B)
    {G : ℂ → ℂ} {U : Set ℂ} (hU : IsOpen U) (hHP : ∀ z : ℂ, 0 ≤ z.re → z ∈ U)
    (hG : DifferentiableOn ℂ G U) (hGeq : ∀ z : ℂ, 0 < z.re → G z = Gint a z) :
    Tendsto (fun X => GX a X 0) atTop (𝓝 (G 0)) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  have hB : 0 ≤ B := le_trans (abs_nonneg _) (hbd 1 le_rfl)
  have hpe : 0 < Real.pi * ε := mul_pos Real.pi_pos hε
  set R := 32 * (B + 1) / (Real.pi * ε) with hRdef
  have hR : 0 < R := by positivity
  obtain ⟨C, δ, hδ, hb⟩ := newman_core hmeas hbd hU hHP hG hGeq hR
  have hT : Tendsto (fun X => C / Real.log X + C * Real.exp (-(δ * Real.log X))) atTop (𝓝 0) := by
    have h1 : Tendsto (fun X => C / Real.log X) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop Real.tendsto_log_atTop
    have h2 : Tendsto (fun X => Real.exp (-(δ * Real.log X))) atTop (𝓝 0) :=
      Real.tendsto_exp_neg_atTop_nhds_zero.comp (Real.tendsto_log_atTop.const_mul_atTop hδ)
    simpa using h1.add (h2.const_mul C)
  have hev := (hT.eventually (gt_mem_nhds hpe)).and (eventually_gt_atTop (1 : ℝ))
  obtain ⟨N, hN⟩ := eventually_atTop.mp hev
  refine ⟨N, fun X hX => ?_⟩
  obtain ⟨hE, hX1⟩ := hN X hX
  have h32 : 32 * B / R < Real.pi * ε := by
    rw [hRdef, div_div_eq_mul_div, div_lt_iff₀ (by positivity)]
    nlinarith
  have := hb X hX1
  rw [dist_eq_norm, norm_sub_rev]
  nlinarith [Real.pi_pos]

/-- Real form of Newman's theorem. -/
theorem newman_real (hmeas : Measurable a) (hbd : ∀ x, 1 ≤ x → |a x| ≤ B)
    {G : ℂ → ℂ} {U : Set ℂ} (hU : IsOpen U) (hHP : ∀ z : ℂ, 0 ≤ z.re → z ∈ U)
    (hG : DifferentiableOn ℂ G U) (hGeq : ∀ z : ℂ, 0 < z.re → G z = Gint a z) :
    Tendsto (fun X => ∫ x in (1 : ℝ)..X, a x / x) atTop (𝓝 (G 0).re) := by
  have h := (Complex.continuous_re.tendsto _).comp (newman hmeas hbd hU hHP hG hGeq)
  refine h.congr (fun X => ?_)
  simp only [Function.comp, GX]
  have : ∀ x : ℝ, (a x : ℂ) * (x : ℂ) ^ (-(0 : ℂ) - 1) = ((a x / x : ℝ) : ℂ) := by
    intro x
    rw [neg_zero, zero_sub, cpow_neg_one]
    push_cast
    ring
  simp_rw [this, intervalIntegral.integral_ofReal, ofReal_re]

end newmanthm

/-!  Tauberian step: convergence of `∫ (S(x)/x - c)/x` forces `S(x)/x → c` -/

section tauberian

theorem taub {S : ℝ → ℝ} {c l : ℝ} (hc : 0 < c) (hmono : Monotone S)
    (hI : Tendsto (fun X => ∫ x in (1 : ℝ)..X, (S x / x - c) / x) atTop (𝓝 l)) :
    Tendsto (fun x => S x / x) atTop (𝓝 c) := by
  set F : ℝ → ℝ := fun x => (S x / x - c) / x with hF
  set I : ℝ → ℝ := fun X => ∫ x in (1 : ℝ)..X, F x with hIdef
  have hii : ∀ p q : ℝ, 0 < p → 0 < q → IntervalIntegrable F volume p q := by
    intro p q hp hq
    have h0 : ∀ x ∈ [[p, q]], x ≠ 0 := by
      intro x hx
      rcases le_total p q with h | h
      · rw [uIcc_of_le h] at hx; linarith [hx.1]
      · rw [uIcc_of_ge h] at hx; linarith [hx.1]
    have h1 : IntervalIntegrable (fun x => S x * (x⁻¹ * x⁻¹)) volume p q :=
      (hmono.intervalIntegrable).mul_continuousOn
        ((continuousOn_inv₀.mono (fun x hx => h0 x hx)).mul
          (continuousOn_inv₀.mono (fun x hx => h0 x hx)))
    have h2 : IntervalIntegrable (fun x : ℝ => c * x⁻¹) volume p q :=
      (ContinuousOn.intervalIntegrable
        (continuousOn_const.mul (continuousOn_inv₀.mono (fun x hx => h0 x hx))))
    refine (h1.sub h2).congr ?_
    intro x _
    simp only [hF]
    ring
  have hdiff : ∀ p q : ℝ, 1 ≤ p → 1 ≤ q → I q - I p = ∫ x in p..q, F x := by
    intro p q hp hq
    exact intervalIntegral.integral_interval_sub_left (hii 1 q one_pos (by linarith))
      (hii 1 p one_pos (by linarith))
  have hC : ∀ μ : ℝ, 0 < μ → Tendsto (fun x => I (μ * x) - I x) atTop (𝓝 0) := by
    intro μ hμ
    have := (hI.comp (tendsto_id.const_mul_atTop hμ)).sub hI
    simpa using this
  -- upper bound
  have up : ∀ ε > 0, ∀ᶠ x in atTop, S x / x ≤ c + ε := by
    intro ε hε
    by_contra h
    rw [not_eventually] at h
    set μ := 1 + ε / (2 * c) with hμ
    have hμ1 : 1 < μ := by have : 0 < ε / (2 * c) := by positivity
                           linarith
    have hμ0 : 0 < μ := by linarith
    set d := (c + ε) / μ - c with hd
    have hdpos : 0 < d := by
      rw [hd, sub_pos, lt_div_iff₀ hμ0, hμ]
      field_simp
      nlinarith
    set κ := d * (μ - 1) / μ with hκ
    have hκpos : 0 < κ := by positivity
    obtain ⟨x, hxS, hxC, hx1⟩ :=
      (h.and_eventually (((hC μ hμ0).eventually (eventually_lt_nhds hκpos)).and
        (eventually_ge_atTop 1))).exists
    have hx0 : 0 < x := by linarith
    have hxS' : (c + ε) * x < S x := by
      rw [not_le, lt_div_iff₀ hx0] at hxS; exact hxS
    have hxle : x ≤ μ * x := by nlinarith
    have hge : κ ≤ ∫ t in x..μ * x, F t := by
      have hm := intervalIntegral.integral_mono_on hxle
        (intervalIntegrable_const (c := d / (μ * x))) (hii x (μ * x) hx0 (by positivity)) ?_
      · rw [intervalIntegral.integral_const, smul_eq_mul] at hm
        refine le_trans (le_of_eq ?_) hm
        rw [hκ]; field_simp
      · intro t ht
        have ht0 : 0 < t := by linarith [ht.1]
        have hSt : (c + ε) * x < S t := lt_of_lt_of_le hxS' (hmono ht.1)
        have h2 : d ≤ S t / t - c := by
          rw [hd, sub_le_sub_iff_right, div_le_div_iff₀ hμ0 ht0]
          have : (c + ε) * t ≤ (c + ε) * (μ * x) := by
            apply mul_le_mul_of_nonneg_left ht.2; linarith
          nlinarith
        have h3 : d / (μ * x) ≤ d / t := div_le_div_of_nonneg_left hdpos.le ht0 ht.2
        have h4 : d / t ≤ (S t / t - c) / t := div_le_div_of_nonneg_right h2 ht0.le
        simp only [hF]
        linarith
    have := hdiff x (μ * x) hx1 (by nlinarith)
    simp only [hIdef] at hxC this
    linarith
  -- lower bound
  have lo : ∀ ε > 0, ε < c → ∀ᶠ x in atTop, c - ε ≤ S x / x := by
    intro ε hε hεc
    by_contra h
    rw [not_eventually] at h
    set μ := 1 + ε / (2 * c) with hμ
    have hμ1 : 1 < μ := by have : 0 < ε / (2 * c) := by positivity
                           linarith
    have hμ0 : 0 < μ := by linarith
    set d := c - (c - ε) * μ with hd
    have hdpos : 0 < d := by
      rw [hd, hμ]
      have : (c - ε) * (1 + ε / (2 * c)) = c - ε / 2 - ε ^ 2 / (2 * c) := by field_simp; ring
      rw [this]
      have : 0 < ε ^ 2 / (2 * c) := by positivity
      linarith
    set κ := d * (1 - μ⁻¹) with hκ
    have hκpos : 0 < κ := by
      have : μ⁻¹ < 1 := inv_lt_one_of_one_lt₀ hμ1
      have : 0 < 1 - μ⁻¹ := by linarith
      positivity
    have hC' : Tendsto (fun y => I (μ⁻¹ * y) - I y) atTop (𝓝 0) := hC μ⁻¹ (inv_pos.mpr hμ0)
    obtain ⟨y, hyS, hyC, hy1⟩ :=
      (h.and_eventually ((hC'.eventually (eventually_lt_nhds hκpos)).and
        (eventually_ge_atTop μ))).exists
    have hy0 : 0 < y := by linarith
    set x := μ⁻¹ * y with hxdef
    have hx0 : 0 < x := by positivity
    have hx1 : 1 ≤ x := by
      rw [hxdef, ← div_eq_inv_mul, le_div_iff₀ hμ0]; linarith
    have hyx : y = μ * x := by rw [hxdef]; field_simp
    have hyS' : S y < (c - ε) * y := by
      rw [not_le, div_lt_iff₀ hy0] at hyS; exact hyS
    have hxle : x ≤ y := by rw [hyx]; nlinarith
    have hle : ∫ t in x..y, F t ≤ -κ := by
      have hm := intervalIntegral.integral_mono_on hxle (hii x y hx0 hy0)
        (intervalIntegrable_const (c := -d / y)) ?_
      · rw [intervalIntegral.integral_const, smul_eq_mul] at hm
        refine le_trans hm (le_of_eq ?_)
        rw [hκ, hyx]; field_simp
      · intro t ht
        have ht0 : 0 < t := by linarith [ht.1]
        have hSt : S t < (c - ε) * y := lt_of_le_of_lt (hmono ht.2) hyS'
        have hyt : y ≤ μ * t := by rw [hyx]; nlinarith [ht.1]
        have h2 : S t / t - c ≤ -d := by
          rw [hd, div_sub' ht0.ne', div_le_iff₀ ht0]
          have : (c - ε) * y ≤ (c - ε) * (μ * t) :=
            mul_le_mul_of_nonneg_left hyt (by linarith)
          nlinarith
        have h3 : (S t / t - c) / t ≤ -d / t := div_le_div_of_nonneg_right h2 ht0.le
        have h4 : -d / t ≤ -d / y := by
          rw [neg_div, neg_div, neg_le_neg_iff]
          exact div_le_div_of_nonneg_left hdpos.le ht0 ht.2
        simp only [hF]
        linarith
    have := hdiff x y hx1 (by linarith)
    simp only [hIdef] at hyC this
    linarith
  rw [tendsto_order]
  constructor
  · intro a' ha'
    set ε := min ((c - a') / 2) (c / 2) with hε
    have hε0 : 0 < ε := lt_min (by linarith) (by linarith)
    have hεc : ε < c := lt_of_le_of_lt (min_le_right _ _) (by linarith)
    have hεa : ε < c - a' := lt_of_le_of_lt (min_le_left _ _) (by linarith)
    filter_upwards [lo ε hε0 hεc] with x hx
    linarith
  · intro a' ha'
    filter_upwards [up ((a' - c) / 2) (by linarith)] with x hx
    linarith

end tauberian

/-!  Primes in arithmetic progressions and the Prime Number Theorem -/

section application

open ArithmeticFunction ArithmeticFunction.vonMangoldt DirichletCharacter

variable {q : ℕ}

/-- Chebyshev's `ψ` restricted to the residue class `b` mod `q`. -/
noncomputable def psiAP (b : ZMod q) (x : ℝ) : ℝ :=
  ∑ k ∈ Finset.Icc 1 ⌊x⌋₊, residueClass b k

theorem psiAP_nonneg (b : ZMod q) (x : ℝ) : 0 ≤ psiAP b x :=
  Finset.sum_nonneg fun k _ => residueClass_nonneg b k

theorem psiAP_mono (b : ZMod q) : Monotone (psiAP b) := by
  intro x y hxy
  apply Finset.sum_le_sum_of_subset_of_nonneg
    (Finset.Icc_subset_Icc le_rfl (Nat.floor_le_floor hxy))
  intro k _ _; exact residueClass_nonneg b k

theorem Icc_one_eq_Ioc_zero (n : ℕ) : Finset.Icc 1 n = Finset.Ioc 0 n := by
  ext k; simp only [Finset.mem_Icc, Finset.mem_Ioc]; omega

theorem psiAP_le (b : ZMod q) {x : ℝ} (hx : 0 ≤ x) : psiAP b x ≤ (Real.log 4 + 4) * x := by
  refine le_trans ?_ (Chebyshev.psi_le_const_mul_self hx)
  rw [Chebyshev.psi, psiAP, Icc_one_eq_Ioc_zero]
  exact Finset.sum_le_sum fun k _ => residueClass_le b k

theorem psiAP_measurable (b : ZMod q) : Measurable (psiAP b) :=
  (measurable_from_nat (f := fun n => ∑ k ∈ Finset.Icc 1 n, residueClass b k)).comp
    Nat.measurable_floor

theorem psiAP_div_bound (b : ZMod q) {x : ℝ} (hx : 1 ≤ x) :
    |psiAP b x / x| ≤ Real.log 4 + 4 := by
  have hx0 : 0 < x := by linarith
  rw [abs_of_nonneg (div_nonneg (psiAP_nonneg b x) hx0.le), div_le_iff₀ hx0]
  exact psiAP_le b hx0.le

theorem A_bound (b : ZMod q) {x : ℝ} (hx : 1 ≤ x) :
    |psiAP b x / x - (q.totient : ℝ)⁻¹| ≤ Real.log 4 + 4 + (q.totient : ℝ)⁻¹ := by
  have h1 := psiAP_div_bound b hx
  have h2 : 0 ≤ (q.totient : ℝ)⁻¹ := by positivity
  calc _ ≤ |psiAP b x / x| + |(q.totient : ℝ)⁻¹| := abs_sub _ _
    _ ≤ _ := by rw [abs_of_nonneg h2]; linarith

theorem A_measurable (b : ZMod q) :
    Measurable (fun x => psiAP b x / x - (q.totient : ℝ)⁻¹) :=
  ((psiAP_measurable b).div measurable_id).sub measurable_const

variable [NeZero q]

/-- The open set on which the auxiliary function is holomorphic (shifted by one). -/
def Uq (q : ℕ) [NeZero q] : Set ℂ :=
  {z | z + 1 ≠ 0} ∩ {z | LFunctionTrivChar₁ q (z + 1) ≠ 0} ∩
    ⋂ χ ∈ {χ : DirichletCharacter ℂ q | χ ≠ 1}, {z | LFunction χ (z + 1) ≠ 0}

theorem Uq_open : IsOpen (Uq q) := by
  refine ((isOpen_ne_fun (by fun_prop) continuous_const).inter
    (isOpen_ne_fun ((differentiable_LFunctionTrivChar₁ q).continuous.comp (by fun_prop))
      continuous_const)).inter ?_
  refine Set.Finite.isOpen_biInter (Set.toFinite _) fun χ hχ => ?_
  exact isOpen_ne_fun ((differentiable_LFunction hχ).continuous.comp (by fun_prop))
    continuous_const

theorem LFunctionTrivChar₁_ne_zero {s : ℂ} (hs : 1 ≤ s.re) : LFunctionTrivChar₁ q s ≠ 0 := by
  rcases eq_or_ne s 1 with rfl | h1
  · exact LFunctionTrivChar₁_apply_one_ne_zero q
  · simp only [LFunctionTrivChar₁, Function.update_of_ne h1]
    exact mul_ne_zero (sub_ne_zero.mpr h1) (LFunction_ne_zero_of_one_le_re 1 (.inr h1) hs)

theorem mem_Uq {z : ℂ} (hz : 0 ≤ z.re) : z ∈ Uq q := by
  have hs : 1 ≤ (z + 1).re := by simp; linarith
  refine ⟨⟨?_, LFunctionTrivChar₁_ne_zero hs⟩, ?_⟩
  · intro h; have := congrArg Complex.re h; simp at this; linarith
  · simp only [mem_iInter₂, mem_ofPred_eq]
    intro χ hχ
    exact LFunction_ne_zero_of_one_le_re χ (.inl hχ) hs

/-- The shifted auxiliary function `(Aux(z+1) - 1/φ(q)) / (z+1)`. -/
noncomputable def Gq (b : ZMod q) (z : ℂ) : ℂ :=
  (LFunctionResidueClassAux b (z + 1) - (q.totient : ℂ)⁻¹) / (z + 1)

theorem aux_differentiableAt (b : ZMod q) {s : ℂ} (h1 : LFunctionTrivChar₁ q s ≠ 0)
    (h2 : ∀ χ : DirichletCharacter ℂ q, χ ≠ 1 → LFunction χ s ≠ 0) :
    DifferentiableAt ℂ (LFunctionResidueClassAux b) s := by
  unfold LFunctionResidueClassAux
  apply DifferentiableAt.const_mul
  apply DifferentiableAt.sub
  · apply DifferentiableAt.div _ (differentiable_LFunctionTrivChar₁ q s) h1
    exact (((differentiable_LFunctionTrivChar₁ q).analyticAt s).deriv.differentiableAt).neg
  · apply DifferentiableAt.fun_sum
    intro χ hχ
    have hχ1 : χ ≠ 1 := by simpa using hχ
    apply DifferentiableAt.div _ (differentiable_LFunction hχ1 s) (h2 χ hχ1)
    exact (((differentiable_LFunction hχ1).analyticAt s).deriv.differentiableAt).const_mul _

theorem Gq_differentiableOn (b : ZMod q) : DifferentiableOn ℂ (Gq b) (Uq q) := by
  intro z hz
  obtain ⟨⟨hz1, hz2⟩, hz3⟩ := hz
  simp only [mem_iInter₂, mem_ofPred_eq] at hz1 hz2 hz3
  apply DifferentiableAt.differentiableWithinAt
  unfold Gq
  have hD : DifferentiableAt ℂ
      (fun w => LFunctionResidueClassAux b (w + 1) - (q.totient : ℂ)⁻¹) z :=
    ((aux_differentiableAt b hz2 hz3).comp z (by fun_prop : DifferentiableAt ℂ (fun w : ℂ => w + 1) z)).sub_const _
  exact hD.div (by fun_prop) hz1

theorem Gq_eq (b : ZMod q) (hb : IsUnit b) {z : ℂ} (hz : 0 < z.re) :
    Gq b z = Gint (fun x => psiAP b x / x - (q.totient : ℝ)⁻¹) z := by
  set s := z + 1 with hsdef
  have hs : 1 < s.re := by simp [hsdef]; linarith
  have hz0 : z ≠ 0 := fun h => by simp [h] at hz
  have hs0 : s ≠ 0 := fun h => by simp [h] at hs; linarith
  have hre : (-z - 1).re < -1 := by simp; linarith
  have I1 : IntegrableOn (fun t : ℝ => ((psiAP b t / t : ℝ) : ℂ) * (t : ℂ) ^ (-z - 1)) (Ioi 1) :=
    integrableOn_integrand ((psiAP_measurable b).div measurable_id)
      (fun x hx => psiAP_div_bound b hx) hz le_rfl
  have I2 : IntegrableOn (fun t : ℝ => ((q.totient : ℝ)⁻¹ : ℂ) * (t : ℂ) ^ (-z - 1)) (Ioi 1) :=
    (integrableOn_Ioi_cpow_of_lt hre one_pos).const_mul _
  have h1 : Gint (fun x => psiAP b x / x - (q.totient : ℝ)⁻¹) z =
      (∫ t in Ioi (1 : ℝ), ((psiAP b t / t : ℝ) : ℂ) * (t : ℂ) ^ (-z - 1)) -
        ∫ t in Ioi (1 : ℝ), ((q.totient : ℝ)⁻¹ : ℂ) * (t : ℂ) ^ (-z - 1) := by
    unfold Gint
    rw [← integral_sub I1 I2]
    congr 1; ext t; push_cast; ring
  have h2 : ∫ t in Ioi (1 : ℝ), ((q.totient : ℝ)⁻¹ : ℂ) * (t : ℂ) ^ (-z - 1) =
      ((q.totient : ℝ)⁻¹ : ℂ) / z := by
    rw [integral_const_mul, integral_Ioi_cpow_of_lt hre one_pos]
    simp only [ofReal_one, one_cpow, sub_add_cancel]
    field_simp
  have h3 : ∫ t in Ioi (1 : ℝ), ((psiAP b t / t : ℝ) : ℂ) * (t : ℂ) ^ (-z - 1) =
      ∫ t in Ioi (1 : ℝ), (∑ k ∈ Finset.Icc 1 ⌊t⌋₊, ((residueClass b k : ℝ) : ℂ)) *
        (t : ℂ) ^ (-(s + 1)) := by
    refine setIntegral_congr_fun measurableSet_Ioi (fun t ht => ?_)
    have ht0 : (t : ℂ) ≠ 0 := ofReal_ne_zero.mpr (by simp at ht; linarith)
    have e : -(s + 1) = (-z - 1) - 1 := by rw [hsdef]; ring
    simp only [e, cpow_sub _ _ ht0, cpow_one, psiAP]
    push_cast
    field_simp
  have hS : LSeriesSummable (fun n : ℕ => ((residueClass b n : ℝ) : ℂ)) s :=
    LSeriesSummable_of_abscissaOfAbsConv_lt_re
      ((abscissaOfAbsConv_residueClass_le_one b).trans_lt (by exact_mod_cast hs))
  have hO : (fun n : ℕ => ∑ k ∈ Finset.Icc 1 n, (fun n : ℕ => ((residueClass b n : ℝ) : ℂ)) k) =O[atTop]
      fun n : ℕ => (n : ℝ) ^ (1 : ℝ) := by
    refine Asymptotics.IsBigO.of_bound (Real.log 4 + 4) (Eventually.of_forall fun n => ?_)
    have e : (∑ k ∈ Finset.Icc 1 n, (fun n : ℕ => ((residueClass b n : ℝ) : ℂ)) k) = ((psiAP b n : ℝ) : ℂ) := by
      simp [psiAP, Nat.floor_natCast]
    rw [e, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (psiAP_nonneg b _),
      Real.rpow_one, Real.norm_eq_abs, abs_of_nonneg (Nat.cast_nonneg _)]
    exact psiAP_le b (Nat.cast_nonneg _)
  have h4 := LSeries_eq_mul_integral (fun n : ℕ => ((residueClass b n : ℝ) : ℂ)) zero_le_one hs hS hO
  have h5 := eqOn_LFunctionResidueClassAux hb (show s ∈ {s : ℂ | 1 < s.re} from hs)
  simp only at h5
  have hsz : s - 1 = z := by rw [hsdef]; ring
  rw [hsz] at h5
  rw [h1, h2, h3]
  unfold Gq
  rw [← hsdef, h5, h4]
  push_cast
  field_simp
  ring

/-- **Prime number theorem in arithmetic progressions**: `ψ(x; q, b) / x → 1/φ(q)`. -/
theorem tendsto_psiAP (b : ZMod q) (hb : IsUnit b) :
    Tendsto (fun x => psiAP b x / x) atTop (𝓝 (q.totient : ℝ)⁻¹) := by
  have hc : 0 < (q.totient : ℝ)⁻¹ := by
    have : 0 < q.totient := Nat.totient_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne q))
    positivity
  exact taub hc (psiAP_mono b)
    (newman_real (A_measurable b) (fun x hx => A_bound b hx) Uq_open (fun z hz => mem_Uq hz)
      (Gq_differentiableOn b) (fun z hz => Gq_eq b hb hz))

end application

/-!  The Prime Number Theorem -/

section pnt

theorem psiAP_one (x : ℝ) : psiAP (1 : ZMod 1) x = Chebyshev.psi x := by
  rw [psiAP, Chebyshev.psi, Icc_one_eq_Ioc_zero]
  refine Finset.sum_congr rfl fun k _ => ?_
  exact Set.indicator_of_mem (s := {n : ℕ | (n : ZMod 1) = 1}) (Subsingleton.elim _ _) _

/-- `ψ(x) / x → 1`. -/
theorem tendsto_psi_div : Tendsto (fun x => Chebyshev.psi x / x) atTop (𝓝 1) := by
  have := tendsto_psiAP (q := 1) (1 : ZMod 1) isUnit_one
  simpa [psiAP_one] using this

/-- `θ(x) / x → 1`. -/
theorem tendsto_theta_div : Tendsto (fun x => Chebyshev.theta x / x) atTop (𝓝 1) := by
  obtain ⟨C, hC⟩ := Chebyshev.psi_sub_theta_le_mul_sqrt
  have h0 : Tendsto (fun x => (Chebyshev.psi x - Chebyshev.theta x) / x) atTop (𝓝 0) := by
    have hlim : Tendsto (fun x : ℝ => C / Real.sqrt x) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop Real.tendsto_sqrt_atTop
    refine squeeze_zero' ?_ ?_ hlim
    · filter_upwards [eventually_gt_atTop 0] with x hx
      exact div_nonneg (sub_nonneg.mpr (Chebyshev.theta_le_psi x)) hx.le
    · filter_upwards [eventually_gt_atTop 0] with x hx
      have hs : 0 < Real.sqrt x := Real.sqrt_pos.mpr hx
      have hsq : Real.sqrt x * Real.sqrt x = x := Real.mul_self_sqrt hx.le
      calc (Chebyshev.psi x - Chebyshev.theta x) / x ≤ C * Real.sqrt x / x :=
            div_le_div_of_nonneg_right (hC x) hx.le
        _ = C / Real.sqrt x := by
            rw [div_eq_div_iff hx.ne' hs.ne', mul_assoc, hsq]
  have := tendsto_psi_div.sub h0
  simp only [sub_zero] at this
  refine this.congr fun x => ?_
  ring

/-- **Prime Number Theorem**: `π(x) / (x / log x) → 1`. -/
theorem tendsto_primeCounting_div : Tendsto
    (fun x : ℝ => (Nat.primeCounting ⌊x⌋₊ : ℝ) / (x / Real.log x)) atTop (𝓝 1) := by
  obtain ⟨C, hC⟩ := Chebyshev.primeCounting_sub_theta_div_log_isBigO.bound
  have hE : Tendsto (fun x => ((Nat.primeCounting ⌊x⌋₊ : ℝ) - Chebyshev.theta x / Real.log x) *
      (Real.log x / x)) atTop (𝓝 0) := by
    have hlim : Tendsto (fun x : ℝ => |C| / Real.log x) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop Real.tendsto_log_atTop
    refine squeeze_zero_norm' ?_ hlim
    filter_upwards [hC, eventually_gt_atTop 1] with x hx hx1
    have hl : 0 < Real.log x := Real.log_pos hx1
    have hx0 : 0 < x := by linarith
    rw [norm_mul, Real.norm_eq_abs (Real.log x / x), abs_of_pos (by positivity)]
    rw [Real.norm_eq_abs (x / Real.log x ^ 2), abs_of_pos (by positivity)] at hx
    calc _ ≤ C * (x / Real.log x ^ 2) * (Real.log x / x) :=
          mul_le_mul_of_nonneg_right hx (by positivity)
      _ = C / Real.log x := by field_simp
      _ ≤ |C| / Real.log x := div_le_div_of_nonneg_right (le_abs_self C) hl.le
  have := tendsto_theta_div.add hE
  simp only [add_zero] at this
  refine this.congr' ?_
  filter_upwards [eventually_gt_atTop 1] with x hx
  have hl : 0 < Real.log x := Real.log_pos hx
  have hx0 : 0 < x := by linarith
  field_simp
  ring

/-- **Prime Number Theorem**, asymptotic-equivalence form: `π(x) ~ x / log x`. -/
theorem primeCounting_isEquivalent : (fun x : ℝ => (Nat.primeCounting ⌊x⌋₊ : ℝ)) ~[atTop]
    (fun x : ℝ => x / Real.log x) :=
  isEquivalent_of_tendsto_one tendsto_primeCounting_div

/-- **Prime Number Theorem** for natural numbers: `π(n) / (n / log n) → 1`. -/
theorem tendsto_primeCounting_nat : Tendsto
    (fun n : ℕ => (Nat.primeCounting n : ℝ) / ((n : ℝ) / Real.log n)) atTop (𝓝 1) := by
  have := tendsto_primeCounting_div.comp tendsto_natCast_atTop_atTop
  refine this.congr fun n => ?_
  simp [Function.comp, Nat.floor_natCast]

end pnt

end OMAPNT

end kitPNT
namespace A239428.Short
open OMA.S_oeis_a239428 A239428.Edge A239428.Sharp
open Filter Finset Topology Real

def rate (f : ℕ → ℕ) (d : ℕ) (c : ℝ) :=
  Tendsto (fun n : ℕ => (f n : ℝ) * log n ^ d / n) atTop (𝓝 c)

theorem log_power (d : ℕ) :
    Tendsto (fun n : ℕ => log n ^ d / (n : ℝ)) atTop (𝓝 0) := by
  exact (isLittleO_pow_log_id_atTop (n := d)).tendsto_div_nhds_zero.comp
    tendsto_natCast_atTop_atTop

theorem grows {f : ℕ → ℕ} {d : ℕ} {c : ℝ} (hc : 0 < c) (h : rate f d c) :
    Tendsto f atTop atTop := by
  apply tendsto_atTop.mpr
  intro B
  have hh := (log_power d).const_mul (B : ℝ)
  rw [mul_zero] at hh
  unfold rate at h
  filter_upwards [hh.eventually (gt_mem_nhds (show (0 : ℝ) < c/2 by positivity)),
    h.eventually (lt_mem_nhds (show c/2 < c by linarith)), eventually_gt_atTop 1]
    with n hb hn hn1
  by_contra! hf
  have hl : 0 < log n := log_pos (by exact_mod_cast hn1)
  have hx : (f n : ℝ) ≤ B := by exact_mod_cast hf.le
  rw [← mul_div_assoc] at hb
  exact (hb.trans hn).not_ge (div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_right hx (by positivity)) (by positivity))

theorem log_ratio {f : ℕ → ℕ} {d : ℕ} {c : ℝ} (hc : 0 < c) (h : rate f d c) :
    Tendsto (fun n : ℕ => log (f n) / log n) atTop (𝓝 1) := by
  have hg := grows hc h
  have hl := tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ))
  unfold rate at h
  have h₁ := (h.log hc.ne').div_atTop hl
  have h₂ := (isLittleO_log_id_atTop.tendsto_div_nhds_zero.comp hl).const_mul (d : ℝ)
  have hh := (h₁.sub h₂).add_const 1
  norm_num at hh
  refine hh.congr' ?_
  filter_upwards [hg.eventually (eventually_gt_atTop 1), eventually_gt_atTop 1] with n hf hn
  have hp : 0 < log n := log_pos (by exact_mod_cast hn)
  rw [Real.log_div (by positivity) (by positivity), Real.log_mul (by positivity)
    (by positivity), Real.log_pow]
  field_simp
  ring

theorem compose_pi {f : ℕ → ℕ} {d : ℕ} {c : ℝ} (hc : 0 < c) (h : rate f d c) :
    rate (fun n => Nat.primeCounting (f n)) (d+1) c := by
  have hg := grows hc h
  have hπ := OMAPNT.tendsto_primeCounting_nat.comp hg
  have hl := log_ratio hc h
  unfold rate at *
  have hh := (hπ.mul h).div hl one_ne_zero
  rw [one_mul, div_one] at hh
  refine hh.congr' ?_
  filter_upwards [hg.eventually (eventually_gt_atTop 1), eventually_gt_atTop 1] with n hf hn
  have hp : 0 < log n := log_pos (by exact_mod_cast hn)
  have hq : 0 < log (f n) := log_pos (by exact_mod_cast hf)
  simp only [Function.comp_apply, pow_succ, Pi.div_apply]
  field_simp

theorem linear_rate (k : ℕ) : rate (fun n => k*n) 0 k := by
  unfold rate
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with n hn
  simp only [Nat.cast_mul, pow_zero, mul_one]
  field_simp

theorem interval_rate {k : ℕ} (hk : 0 < k) :
    rate (fun n => intervalCount (k*n)) 1 k := by
  have h := compose_pi (by positivity) (linear_rate k)
  have h' := compose_pi (by positivity) (linear_rate (2*k))
  unfold rate at *
  have hh := h'.sub h
  rw [Nat.cast_mul, Nat.cast_two, show 2*(k : ℝ) - k = k by ring] at hh
  refine hh.congr fun n => ?_
  simp only [intervalCount, mul_assoc 2 k n]
  rw [Nat.cast_sub (Nat.monotone_primeCounting (show k*n ≤ 2*(k*n) by omega))]
  ring

theorem level_rate {k : ℕ} (hk : 0 < k) :
    rate (fun n => Nat.primeCounting (intervalCount (k*n))) 2 k :=
  compose_pi (by positivity) (interval_rate hk)

theorem level_difference {k : ℕ} (hk : 0 < k) :
    ∀ᶠ n : ℕ in atTop,
      (Nat.primeCounting (intervalCount (k*n)) : ℝ) * log n ^ 2 + n/2 ≤
      (Nat.primeCounting (intervalCount ((k+1)*n)) : ℝ) * log n ^ 2 := by
  have h := level_rate hk
  have h' := level_rate (Nat.succ_pos k)
  unfold rate at *
  have hh := h'.sub h
  rw [Nat.cast_succ, add_sub_cancel_left] at hh
  filter_upwards [hh.eventually (lt_mem_nhds (show (1:ℝ)/2 < 1 by norm_num)),
      eventually_gt_atTop 0] with n ht hn
  rw [← sub_div, lt_div_iff₀ (by positivity : (0:ℝ) < n)] at ht
  simp only [Nat.succ_eq_add_one] at ht
  linarith
theorem mixed_window (b u : ℕ) :
    (starts b u).card * (terminals b u).card ≤
      ∑ n ∈ Ico (2*b) (2*u), (mixed n).card := by
  let T := starts b u ×ˢ terminals b u
  let f := fun z : ℕ × ℕ => z.1 + z.2 - 1
  have h : Set.MapsTo f ↑T ↑(Ico (2*b) (2*u)) := by
    rintro ⟨x,y⟩ hxy
    obtain ⟨hx,hy⟩ := mem_product.mp hxy
    have h₁ := mem_Ioc.mp (mem_filter.mp hx).1
    have h₂ := mem_Ioc.mp (mem_filter.mp (mem_filter.mp hy).1).1
    change x+y-1 ∈ Ico (2*b) (2*u)
    exact mem_Ico.mpr ⟨by omega, by omega⟩
  rw [← card_product, card_eq_sum_card_fiberwise h]
  apply sum_le_sum
  intro n hn
  apply card_le_card_of_injOn Prod.fst
  · rintro ⟨x,y⟩ hxy
    obtain ⟨hg, he⟩ := mem_filter.mp hxy
    obtain ⟨hx,hy⟩ := mem_product.mp hg
    obtain ⟨hl, hr⟩ := mem_filter.mp hx
    obtain ⟨hy',he'⟩ := mem_filter.mp hy
    obtain ⟨h₁,h₂⟩ := mem_filter.mp hy'
    have := (mem_Ioc.mp h₁).1
    change x+y-1=n at he
    change x ∈ mixed n
    apply mem_filter.mpr
    refine ⟨mem_range.mpr (by omega), hr, ?_⟩
    rw [show n+2-x = y+1 by omega]
    exact ⟨by simpa using h₂,he'⟩
  · rintro ⟨x,y⟩ h₁ ⟨z,w⟩ h₂ he
    obtain ⟨ha, ha'⟩ := mem_filter.mp h₁
    obtain ⟨hb, hb'⟩ := mem_filter.mp h₂
    have h₃ := (mem_Ioc.mp (mem_filter.mp (mem_product.mp ha).1).1).1
    change x+y-1 = n at ha'
    change z+w-1 = n at hb'
    change x=z at he
    exact Prod.ext he (show y=w by omega)

theorem plentiful {k : ℕ} (hk : 0 < k) :
    ∀ᶠ n : ℕ in atTop,
      (n:ℝ)/4 ≤ (starts (k*n) ((k+1)*n)).card * log n ^ 2 ∧
      (n:ℝ)/4 ≤ (terminals (k*n) ((k+1)*n)).card * log n ^ 2 := by
  filter_upwards [level_difference hk, pow_log_small 2 (show (0:ℝ) < 1/8 by norm_num)]
    with n hgap hlog
  have hn : k*n ≤ (k+1)*n := by gcongr; omega
  have aux (m : ℕ) (hm : Nat.primeCounting (intervalCount ((k+1)*n)) ≤
      Nat.primeCounting (intervalCount (k*n)) + m + 2) :
      (n:ℝ)/4 ≤ m*log n^2 := by
    have h' : (Nat.primeCounting (intervalCount ((k+1)*n)) : ℝ) ≤
        (Nat.primeCounting (intervalCount (k*n)) : ℝ) + m + 2 := by exact_mod_cast hm
    linarith only [hgap,hlog,mul_le_mul_of_nonneg_right h' (sq_nonneg (log n))]
  exact ⟨aux _ (start_levels hn), aux _ (terminal_levels hn)⟩

theorem mixed_windows {k : ℕ} (hk : 0 < k) (M : ℕ) :
    ∀ᶠ n : ℕ in atTop, n*M <
      ∑ m ∈ Ico (2*(k*n)) (2*((k+1)*n)), (mixed m).card := by
  filter_upwards [plentiful hk, pow_log_small 4
    (show 0 < 1 / (16*((M:ℝ)+1)) by positivity), eventually_gt_atTop 1] with n h ht hn
  have hl : 0 < log n := log_pos (by exact_mod_cast hn)
  have hp := mul_le_mul h.1 h.2 (by positivity) (by positivity)
  rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity)] at ht
  have hh : (n:ℝ)*M <
      (starts (k*n) ((k+1)*n)).card * ((terminals (k*n) ((k+1)*n)).card : ℝ) := by
    apply lt_of_mul_lt_mul_right _ (by positivity : 0 ≤ log n ^ 4)
    linarith only [hp, mul_le_mul_of_nonneg_left ht (Nat.cast_nonneg (α := ℝ) n),
      (by positivity : 0 < (n:ℝ) * log n ^ 4)]
  exact lt_of_lt_of_le (by exact_mod_cast hh) (mixed_window _ _)

theorem favorable_window {k : ℕ} (hk : 0 < k) (M : ℕ) :
    ∀ᶠ n : ℕ in atTop, ∃ t ∈ Ico (2*(k*n)) (2*((k+1)*n)),
      (like t).card + M < 3*(mixed t).card := by
  filter_upwards [mixed_windows hk (4*k + 2*M + 4), eventually_gt_atTop 0] with n hn h
  have h₁ := imbalance_bound (show 2*(k*n) ≤ 2*((k+1)*n) by gcongr; omega)
  by_contra! hbad
  have hh := sum_le_sum (s := Ico (2*(k*n)) (2*((k+1)*n))) hbad
  rw [← mul_sum, sum_add_distrib, sum_const, smul_eq_mul, Nat.card_Ico,
    show 2*((k+1)*n)-2*(k*n)=2*n by rw [add_mul, one_mul, mul_add]; omega] at hh
  linarith only [h, h₁, hn, hh]

theorem mixed_le_count (t : ℕ) : (mixed t).card ≤ 2 * a (t+1) := by
  refine (mixed_le t).trans ?_
  rw [two_mul]
  refine le_trans (card_le_card (t := reps (t+1) ∪ (reps (t+1)).image (t+1-·)) ?_)
    ((card_union_le ..).trans (Nat.add_le_add le_rfl card_image_le))
  intro k hk
  have hh := small_mem hk
  have := pos_of_good (mem_ordered.mp hk).2
  rcases le_total k (t+1-k) with hl | hl
  · rw [min_eq_left hl] at hh
    exact mem_union_left _ hh
  · rw [min_eq_right hl] at hh
    exact mem_union_right _ (mem_image.mpr ⟨t+1-k, hh, by omega⟩)

theorem short_ranges {d : ℕ} (hd : 0 < d) (M : ℕ) :
    ∀ᶠ N : ℕ in atTop, ∃ t, N ≤ t ∧ d*(t+1) ≤ (d+1)*N ∧
      M < a (t+1) ∧ (like t).card + 4 ≤ 4*(mixed t).card := by
  let k := 2*d
  have hk : 0 < k := by unfold k; omega
  have ht : Tendsto (fun N : ℕ => N/(2*k) + 1) atTop atTop := by
    apply tendsto_atTop.mpr
    intro M
    filter_upwards [(Nat.tendsto_div_const_atTop (n := 2*k) (by positivity)).eventually
      (eventually_ge_atTop M)] with N hh
    exact hh.trans (Nat.le_succ _)
  filter_upwards [ht.eventually (favorable_window hk (6*M+4)),
    ht.eventually (eventually_ge_atTop (2*(d+1)))] with N hN hlow
  let n := N/(2*k)+1
  have hn : 2*(d+1) ≤ n := hlow
  obtain ⟨t,h₁,h₂⟩ := hN
  change t ∈ Ico (2*(k*n)) (2*((k+1)*n)) at h₁
  obtain ⟨hl,hu⟩ := mem_Ico.mp h₁
  have hlo : N < 2*k*n := Nat.lt_mul_div_succ N (by positivity)
  have hhi : 2*k*n ≤ N + 2*k := by
    unfold n
    rw [mul_add, mul_one]
    exact Nat.add_le_add_right (Nat.mul_div_le _ _) _
  have hm := mixed_le_count t
  refine ⟨t, by rw [mul_assoc] at hlo; omega, ?_, by omega, by omega⟩
  calc
    _ ≤ d*(2*((k+1)*n)) := Nat.mul_le_mul_left d hu
    _ ≤ (d+1)*N := by
      have ha := Nat.mul_le_mul_left (d+1) hhi
      have hb := Nat.mul_le_mul_left k hn
      unfold k at *
      linarith only [ha,hb]
end A239428.Short

namespace A239428.Gaps
open OMA.S_oeis_a239428 Nat Filter Finset

theorem tot_mul_le (d : ℕ) : ∀ a : ℕ, totient (d*a) ≤ d * totient a := by
  induction d using Nat.recOnMul with
  | zero => simp
  | one => simp
  | prime p hp =>
    intro a
    by_cases h : p ∣ a
    · exact (totient_mul_of_prime_of_dvd hp h).le
    · rw [totient_mul_of_prime_of_not_dvd hp h]
      exact Nat.mul_le_mul_right _ (by omega)
  | mul m n hm hn =>
    intro a
    rw [mul_assoc, mul_assoc]
    exact (hm _).trans (Nat.mul_le_mul_left _ (hn a))

theorem small_totient (C : ℕ) : ∃ A : ℕ, 0 < A ∧ C * A.totient ≤ A := by
  obtain ⟨M,hM⟩ := (Real.tendsto_sum_range_one_div_nat_succ_atTop.eventually
    (eventually_ge_atTop (C : ℝ))).exists
  let A := M.factorial
  have ha : 0 < A := Nat.factorial_pos _
  refine ⟨A,ha,?_⟩
  have h : (C : ℝ) * A.totient ≤ A := calc
    _ ≤ (∑ i ∈ range M, 1 / ((i : ℝ)+1)) * A.totient :=
      mul_le_mul_of_nonneg_right hM (by positivity)
    _ ≤ ∑ i ∈ range M, (↑(totient (A/(i+1))) : ℝ) := by
      rw [sum_mul]
      apply sum_le_sum
      intro i hi
      have hd : i+1 ∣ A := dvd_factorial (by omega) (mem_range.mp hi)
      have hh := tot_mul_le (i+1) (A/(i+1))
      rw [Nat.mul_div_cancel' hd] at hh
      rw [div_mul_eq_mul_div, one_mul, div_le_iff₀ (by positivity), mul_comm]
      exact_mod_cast hh
    _ = ∑ i ∈ Icc 1 M, (↑(totient (A/i)) : ℝ) := by
      apply sum_bij (fun i _ => i+1)
      · intro i hi; exact mem_Icc.mpr ⟨by omega,mem_range.mp hi⟩
      · intro i _ j _ hij; omega
      · intro i hi
        obtain ⟨hl,hu⟩ := mem_Icc.mp hi
        exact ⟨i-1, mem_range.mpr (by omega), by omega⟩
      · intro i hi; rfl
    _ ≤ ∑ i ∈ A.divisors, (↑(totient (A/i)) : ℝ) := by
      apply sum_le_sum_of_subset_of_nonneg
      · intro i hi
        obtain ⟨hl,hu⟩ := mem_Icc.mp hi
        exact Nat.mem_divisors.mpr ⟨dvd_factorial hl hu, ha.ne'⟩
      · intros; positivity
    _ = A := by rw [← Nat.cast_sum, Nat.sum_div_divisors, sum_totient]
  exact_mod_cast h

theorem short_rise {r A C n k : ℕ} (ha : 0 < A) (hn : A ≤ 2*(n-k))
    (hφ : 4*C*A.totient ≤ A) (hr : 2*A.totient ≤ r) (hk : k ≤ C*r)
    (hkn : k ≤ n) : intervalCount n ≤ intervalCount (n-k) + r := by
  have hp := primeCounting_add_le ha.ne' hn (2*k)
  rw [show 2*(n-k)+2*k=2*n by omega] at hp
  have hs : A.totient * (2*k/A+1) ≤ r := by
    have h₁ := Nat.mul_le_mul_left A.totient (Nat.mul_div_le (2*k) A)
    have h₂ := Nat.mul_le_mul_left (2*A.totient) hk
    have h₃ := Nat.mul_le_mul_right r hφ
    have h₄ := Nat.mul_le_mul_left A hr
    apply Nat.le_of_mul_le_mul_left _ ha
    linarith only [h₁,h₂,h₃,h₄]
  have hm := monotone_primeCounting (Nat.sub_le n k)
  unfold intervalCount
  omega

/-- A restriction on the size of the smaller summand which would suffice for
    the eventual version of Legendre's conjecture. -/
theorem small_witness_implies_prime_between_squares (C : ℕ)
    (h : ∀ᶠ n : ℕ in atTop, ∃ k ∈ reps n, k ≤ C * (intervalCount n).sqrt) :
    ∀ᶠ r : ℕ in atTop, ∃ p, p.Prime ∧ r^2 < p ∧ p < (r+1)^2 := by
  obtain ⟨A,hA,hφ⟩ := small_totient (4*C)
  obtain ⟨N,hN⟩ := eventually_atTop.mp h
  filter_upwards [eventually_ge_atTop N, eventually_ge_atTop A,
    eventually_ge_atTop (2*A.totient), eventually_gt_atTop 0] with r hn ha hr hr0
  obtain ⟨n,hsize,he,hfirst⟩ := first_hit (r^2 + 2*r)
  obtain ⟨k,hk,hsmall⟩ := hN n (by omega)
  obtain ⟨hm,_,hp⟩ := mem_filter.mp hk
  obtain ⟨hk₁,hk₂⟩ := mem_Icc.mp hm
  have hs : (intervalCount n).sqrt ≤ r := by
    have := Nat.sqrt_le (intervalCount n)
    nlinarith
  have hu := hsmall.trans (Nat.mul_le_mul_left C hs)
  have hf := hfirst (n-k) (by omega)
  have hl := short_rise hA (by omega : A ≤ 2*(n-k)) hφ hr hu (by omega)
  exact ⟨intervalCount (n-k),hp,by omega,by nlinarith⟩
end A239428.Gaps

namespace A239428.Hue
open OMA.S_oeis_a239428 A239428.Edge A239428.Sharp A239428.Short
open Finset Filter
open _root_.Nat hiding log
open Real (log)

def colored (b t e : ℕ) := (good b t).filter (fun x => x%2 = e)
def twins (b t e : ℕ) :=
  (colored b t e).filter fun x => (2*x-1).Prime ∧ (2*x+1).Prime

theorem up_prime {y : ℕ} (hy : 0 < y) (h : intervalCount y + 1 = intervalCount (y+1)) :
    (2*y+1).Prime := by
  have := step_eq y hy
  split_ifs at this <;> omega

theorem left_prime {x : ℕ} (hx : 1 < x)
    (h : intervalCount (x-1) + 1 = intervalCount x) : (2*x-1).Prime := by
  have hh := up_prime (y := x-1) (by omega) (by rwa [Nat.sub_add_cancel (by omega)])
  rwa [show 2*(x-1)+1=2*x-1 by omega] at hh

theorem color_or_twins {b t p e : ℕ} (hb : 2 ≤ b) (hbt : b ≤ t)
    (hp : p.Prime) (hl : intervalCount b < p) (hu : p < intervalCount t) (he : e < 2) :
    ∃ z ∈ colored b t e ∪ twins b t (1-e), intervalCount z = p := by
  have mem {z : ℕ} (hz : b < z) (hz' : z ≤ t) (hz'' : intervalCount z = p) :
      z ∈ good b t := mem_filter.mpr ⟨mem_Ioc.mpr ⟨hz,hz'⟩, hz''.symm ▸ hp⟩
  rcases show e=0 ∨ e=1 by omega with rfl | rfl
  · obtain ⟨x,hx,hf,hg⟩ := first_in_level hbt hl hu.le
    obtain ⟨h₁,h₂⟩ := mem_Ioc.mp hx
    have hx' : x < t := by
      by_contra! h
      rw [show x=t by omega] at hf
      omega
    by_cases h : x%2 = 0
    · exact ⟨x, mem_union_left _ (mem_filter.mpr ⟨mem h₁ h₂ hf,h⟩),hf⟩
    by_cases h' : intervalCount (x+1) = p
    · exact ⟨x+1, mem_union_left _ (mem_filter.mpr ⟨mem (by omega) hx' h',by omega⟩),h'⟩
    have ha : ¬ (x+1).Prime := by
      intro hn
      have := hn.eq_two_or_odd
      omega
    have hh := step_eq x (by omega)
    rw [if_neg ha, hf] at hh
    have ht : (2*x+1).Prime := by split_ifs at hh <;> omega
    exact ⟨x,mem_union_right _ (mem_filter.mpr ⟨mem_filter.mpr ⟨mem h₁ h₂ hf,by omega⟩,
      left_prime (by omega) (hg.trans hf.symm),ht⟩),hf⟩
  · obtain ⟨x,hx,hf,hg⟩ := last_in_level hbt hl hu
    obtain ⟨h₁,h₂⟩ := mem_Ioc.mp hx
    by_cases h : x%2 = 1
    · exact ⟨x, mem_union_left _ (mem_filter.mpr ⟨mem h₁ h₂ hf,h⟩),hf⟩
    by_cases h' : intervalCount (x-1) = p
    · have hx' : b < x-1 := by
        by_contra! h
        rw [show x-1=b by omega] at h'
        omega
      exact ⟨x-1, mem_union_left _ (mem_filter.mpr ⟨mem hx' (by omega) h',by omega⟩),h'⟩
    have ha : ¬ x.Prime := by
      intro hn
      have := hn.eq_two_or_odd
      omega
    have hh := step_eq (x-1) (by omega)
    rw [Nat.sub_add_cancel (by omega), if_neg ha, hf] at hh
    have ht : intervalCount (x-1)+1 = intervalCount x := by split_ifs at hh <;> omega
    exact ⟨x,mem_union_right _ (mem_filter.mpr ⟨mem_filter.mpr ⟨mem h₁ h₂ hf,by omega⟩,
      left_prime (by omega) ht,up_prime (by omega) (by omega)⟩),hf⟩

theorem color_bound {b t e : ℕ} (hb : 2 ≤ b) (hbt : b ≤ t) (he : e < 2) :
    primeCounting (intervalCount t) ≤ primeCounting (intervalCount b) +
      (colored b t e).card + (twins b t (1-e)).card + 1 := by
  rw [← primesLE_card_eq_primeCounting, ← primesLE_card_eq_primeCounting, add_assoc _ _ (twins ..).card]
  refine le_trans (card_le_card (t := ((intervalCount b).primesLE ∪
      (colored b t e ∪ twins b t (1-e)).image intervalCount) ∪ {intervalCount t}) ?_)
    ((card_union_le ..).trans (Nat.add_le_add ((card_union_le ..).trans
      (Nat.add_le_add_left (card_image_le.trans (card_union_le ..)) _)) (by simp)))
  intro p hp
  obtain ⟨hpt,hp⟩ := mem_primesLE.mp hp
  rcases lt_or_eq_of_le hpt with h | h
  · apply mem_union_left
    rcases le_or_gt p (intervalCount b) with h' | h'
    · exact mem_union_left _ (mem_primesLE.mpr ⟨h',hp⟩)
    exact mem_union_right _ (mem_image.mpr (color_or_twins hb hbt hp h' h he))
  · exact mem_union_right _ (mem_singleton.mpr h)

theorem color_sum {b t e f : ℕ} :
    (colored b t e).card * (colored b t f).card ≤
      ∑ n ∈ (Ioc (2*b) (2*t)).filter (fun n => n%2 = (e+f)%2), 2*a n := by
  let I := (Ioc (2*b) (2*t)).filter (fun n => n%2 = (e+f)%2)
  let P := colored b t e ×ˢ colored b t f
  have h : Set.MapsTo (fun z : ℕ × ℕ => z.1 + z.2) ↑P ↑I := by
    rintro ⟨x,y⟩ hxy
    obtain ⟨hx,hy⟩ := mem_product.mp hxy
    obtain ⟨hx,hx'⟩ := mem_filter.mp hx
    obtain ⟨hy,hy'⟩ := mem_filter.mp hy
    have h₁ := mem_Ioc.mp (mem_filter.mp hx).1
    have h₂ := mem_Ioc.mp (mem_filter.mp hy).1
    change x+y ∈ I
    exact mem_filter.mpr ⟨mem_Ioc.mpr ⟨by omega, by omega⟩,by omega⟩
  rw [← card_product, card_eq_sum_card_fiberwise h]
  apply sum_le_sum
  intro n hn
  apply le_trans _ (fiber_le b t n)
  apply card_le_card
  intro z hz
  obtain ⟨hz,he⟩ := mem_filter.mp hz
  obtain ⟨hx,hy⟩ := mem_product.mp hz
  exact mem_filter.mpr ⟨mem_product.mpr ⟨(mem_filter.mp hx).1,(mem_filter.mp hy).1⟩,he⟩

theorem color_many {k e : ℕ} (hk : 0 < k) (he : e < 2) :
    ∀ᶠ n : ℕ in atTop, (n:ℝ)/8 ≤ (colored (k*n) ((k+1)*n) e).card * log n ^ 2 ∨
      (n:ℝ)/8 ≤ (twins (k*n) ((k+1)*n) (1-e)).card * log n ^ 2 := by
  filter_upwards [level_difference hk, pow_log_small 2 (show (0:ℝ) < 1/8 by norm_num),
    eventually_ge_atTop 2] with n hgap hlog hn
  let b := k*n
  let t := (k+1)*n
  have hh := color_bound (hn.trans (Nat.le_mul_of_pos_left n hk))
    (Nat.mul_le_mul_right n (Nat.le_succ _)) he
  have h' : (primeCounting (intervalCount t) : ℝ) ≤ primeCounting (intervalCount b) +
      ((colored b t e).card : ℝ) + (twins b t (1-e)).card + 1 := by exact_mod_cast hh
  unfold t b at h'
  by_contra! h
  linarith only [hgap,hlog,h.1,h.2,mul_le_mul_of_nonneg_right h' (sq_nonneg (log n))]

theorem color_product (M k : ℕ) :
    ∀ᶠ n : ℕ in atTop, ∀ e f : ℕ,
      (n:ℝ)/8 ≤ (colored (k*n) ((k+1)*n) e).card * log n ^ 2 →
      (n:ℝ)/8 ≤ (colored (k*n) ((k+1)*n) f).card * log n ^ 2 →
      ∃ m ∈ Ioc (2*(k*n)) (2*((k+1)*n)), m%2 = (e+f)%2 ∧ M < a m := by
  filter_upwards [pow_log_small 4 (show 0 < 1 / (64*(4*(M:ℝ)+1)) by positivity),
    eventually_gt_atTop 1] with n ht hn
  intro e f he hf
  let b := k*n
  let t := (k+1)*n
  let I := (Ioc (2*b) (2*t)).filter (fun m => m%2=(e+f)%2)
  have hl : 0 < log n := Real.log_pos (by exact_mod_cast hn)
  have hp := mul_le_mul he hf (by positivity) (by positivity)
  rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity)] at ht
  have hh : (n:ℝ)*(4*M) <
      (colored (k*n) ((k+1)*n) e).card * ((colored (k*n) ((k+1)*n) f).card : ℝ) := by
    apply lt_of_mul_lt_mul_right _ (by positivity : 0 ≤ log n ^ 4)
    linarith only [hp, mul_le_mul_of_nonneg_left ht (Nat.cast_nonneg (α := ℝ) n),
      (by positivity : 0 < (n:ℝ) * log n ^ 4)]
  have he' : n*(4*M) < (colored b t e).card * (colored b t f).card := by
    unfold b t
    exact_mod_cast hh
  by_contra! hm
  have hsum : (∑ m ∈ I, 2*a m) ≤ n*(4*M) := calc
    _ ≤ ∑ _m ∈ I, 2*M := by
      apply sum_le_sum
      intro m h
      obtain ⟨hi,hf'⟩ := mem_filter.mp h
      exact Nat.mul_le_mul_left 2 (hm _ hi hf')
    _ ≤ (Ioc (2*b) (2*t)).card * (2*M) := by
      rw [sum_const, smul_eq_mul]
      exact Nat.mul_le_mul_right _ (card_filter_le ..)
    _ = _ := by
      rw [Nat.card_Ioc, show 2*t-2*b=2*n by unfold t b; rw [add_mul,one_mul]; omega]
      ring
  exact he'.not_ge (color_sum.trans hsum)

theorem odd_or_twins {k : ℕ} (hk : 0 < k) (M : ℕ) :
    ∀ᶠ n : ℕ in atTop,
    (∃ m ∈ Ioc (2*(k*n)) (2*((k+1)*n)), m%2 = 1 ∧ M < a m) ∨
    (∃ e < 2, (n:ℝ)/8 ≤ (twins (k*n) ((k+1)*n) e).card * log n ^ 2) := by
  filter_upwards [color_many hk (show 0 < 2 by decide), color_many hk (show 1 < 2 by decide),
    color_product M k] with n he ho hp
  rcases he with he | he
  · rcases ho with ho | ho
    · exact Or.inl (hp 0 1 he ho)
    · exact Or.inr ⟨0,by decide,ho⟩
  · exact Or.inr ⟨1,by decide,he⟩

theorem even_large {k : ℕ} (hk : 0 < k) (M : ℕ) :
    ∀ᶠ n : ℕ in atTop, ∃ m ∈ Ioc (2*(k*n)) (2*((k+1)*n)), m%2 = 0 ∧ M < a m := by
  filter_upwards [color_many hk (show 0 < 2 by decide), color_product M k] with n he hp
  rcases he with he | he
  · exact hp 0 0 he he
  have h : (n:ℝ)/8 ≤ (colored (k*n) ((k+1)*n) 1).card * log n ^ 2 := by
    apply he.trans
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast card_filter_le _ _) (by positivity)
  exact hp 1 1 h h

theorem tail_block (h : ∀ n : ℕ, 9 < n → 0 < a n) (K D : ℕ) :
    ∃ b > K, ∀ n ∈ Icc b (b+D),
      ∃ x > K, ∃ y > K, x+y=n ∧ (intervalCount x).Prime ∧ (intervalCount y).Prime := by
  obtain ⟨t,ht,hg⟩ := long_gaps (K+D+10)
  refine ⟨t-D, by omega, ?_⟩
  intro n hn
  obtain ⟨hn₁,hn₂⟩ := mem_Icc.mp hn
  obtain ⟨x,hx⟩ := card_pos.mp (show 0 < (reps n).card from h n (by omega))
  obtain ⟨hx,hp,hq⟩ := mem_filter.mp hx
  have hx' := mem_Icc.mp hx
  have hh : K < x := by
    by_contra! h'
    have he := hg (t-n+x) (by omega)
    rw [show t-(t-n+x)=n-x by omega] at he
    exact he hq
  exact ⟨x,hh,n-x,by omega,by omega,hp,hq⟩

theorem tail_mod (h : ∀ n : ℕ, 9 < n → 0 < a n) (K : ℕ) {d r : ℕ} (hr : r < d) :
    ∃ x > K, ∃ y > K, (x+y)%d=r ∧ (intervalCount x).Prime ∧ (intervalCount y).Prime := by
  obtain ⟨b,_,hb⟩ := tail_block h K (2*d)
  let n := r+d*(b/d+1)
  have hm := Nat.mul_div_le b d
  have ht := Nat.lt_mul_div_succ b (show 0 < d by omega)
  have hn : n ∈ Icc b (b+2*d) := by
    unfold n
    rw [mem_Icc]
    rw [mul_add,mul_one] at ht ⊢
    omega
  obtain ⟨x,hx,y,hy,he,hp,hq⟩ := hb n hn
  refine ⟨x,hx,y,hy,?_,hp,hq⟩
  rw [he, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hr]

theorem both_parities (h : ∀ n : ℕ, 9 < n → 0 < a n) (K : ℕ) :
    ∃ x > K, ∃ y > K, x%2=0 ∧ y%2=1 ∧ (intervalCount x).Prime ∧ (intervalCount y).Prime := by
  obtain ⟨x,hx,y,hy,he,hp,hq⟩ := tail_mod h K (show 1 < 2 by decide)
  by_cases hh : x%2=0
  · exact ⟨x,hx,y,hy,hh,by omega,hp,hq⟩
  · exact ⟨y,hy,x,hx,by omega,by omega,hq,hp⟩
end A239428.Hue

namespace A239428.Seg
open OMA.S_oeis_a239428 Nat

def window (p i L : ℕ) := (p >>> i) &&& (2^L-1)

def go (a b q j : ℕ) : ℕ → ℕ → ℕ → ℕ → ℕ × ℕ
  | 0, _, c, s => (c,s)
  | r+1, k, c, s =>
    let v := c + (b.testBit (2*k+1)).toNat - (a.testBit (k+1)).toNat
    go a b q j r (k+1) v (s ||| ((q.testBit (v-j)).toNat <<< (k+1)))

def block (p i c B : ℕ) : ℕ × ℕ :=
  go (window p i (B+1)) (window p (2*i) (2*B+1)) (window p (c-B) (2*B+1))
    (c-B) B 0 c 0

def segments (p B : ℕ) : ℕ → ℕ → ℕ → ℕ → ℕ × ℕ
  | 0, _, c, s => (c,s)
  | r+1, i, c, s =>
    let t := block p i c B
    segments p B r (i+B) t.1 (s ||| (t.2 <<< i))

def small := scan (sieve 6500 13 80) 3237 1 1 0

def correct (i c d : ℕ) : Bool :=
  let p := sieve 2000003 21 1413
  let t := segments p 1000 45 i c small
  let s := segments p 1000 5 (i+45000) t.1 t.2
  t.1 == d && window (combine s.2 3237).2 (i+3238) 46763 == 2^46763-1

theorem window_spec {p i L k : ℕ} (hk : k < L) :
    (window p i L).testBit k = p.testBit (i+k) := by
  simp [window, testBit_shiftRight, hk]

def LocalSound (i s : ℕ) := ∀ k, s.testBit k = true → (intervalCount (i+k)).Prime

theorem go_spec {i a b q j : ℕ} (hi : 0 < i) {r k s : ℕ}
    (ha : ∀ l ≤ k+r, a.testBit l = true ↔ (i+l).Prime)
    (hb : ∀ l ≤ 2*(k+r), b.testBit l = true ↔ (2*i+l).Prime)
    (hq : ∀ l ≤ k+r, q.testBit (intervalCount (i+l)-j) = true ↔
      (intervalCount (i+l)).Prime)
    (hs : LocalSound i s) :
    (go a b q j r k (intervalCount (i+k)) s).1 = intervalCount (i+(k+r)) ∧
    LocalSound i (go a b q j r k (intervalCount (i+k)) s).2 := by
  induction r generalizing k s with
  | zero => exact ⟨rfl,hs⟩
  | succ r ih =>
    have he := step_eq (i+k) (by omega)
    rw [show 2*(i+k)+1 = 2*i+(2*k+1) by omega, add_assoc i k 1] at he
    simp only [← ha (k+1) (by omega),
      ← hb (2*k+1) (by omega)] at he
    have hv : intervalCount (i+k) + (b.testBit (2*k+1)).toNat -
        (a.testBit (k+1)).toNat = intervalCount (i+(k+1)) := by
      cases h₁ : b.testBit (2*k+1) <;> cases h₂ : a.testBit (k+1) <;>
        simp [h₁,h₂] at he ⊢ <;> omega
    rw [go, hv, show k+(r+1) = k+1+r by omega]
    apply ih (fun l hl => ha l (by omega)) (fun l hl => hb l (by omega))
      (fun l hl => hq l (by omega))
    intro l hl
    rw [testBit_or, Bool.or_eq_true] at hl
    rcases hl with h | h
    · exact hs l h
    rw [testBit_shiftLeft, Bool.and_eq_true, decide_eq_true_eq] at h
    cases hl' : q.testBit (intervalCount (i+(k+1))-j) with
    | false => simp [hl'] at h
    | true =>
      rw [hl', Bool.toNat_true, show (1 : ℕ) = 2^0 by rfl, testBit_two_pow,
        decide_eq_true_eq] at h
      rw [show l = k+1 by omega]
      exact (hq _ (by omega)).mp hl'

theorem fall_le (i : ℕ) (hi : 0 < i) (l : ℕ) :
    intervalCount i ≤ intervalCount (i+l) + l := by
  induction l with
  | zero => simp
  | succ l ih =>
    rw [← add_assoc i l 1]
    have he := step_eq (i+l) (by omega)
    split_ifs at he <;> omega

theorem block_spec {p L i B : ℕ} (hi : 0 < i) (hL : 2*(i+B) < L)
    (hp : ∀ k < L, p.testBit k = true ↔ k.Prime) :
    (block p i (intervalCount i) B).1 = intervalCount (i+B) ∧
    LocalSound i (block p i (intervalCount i) B).2 := by
  rw [block, show intervalCount (i+B) = intervalCount (i+(0+B)) by simp]
  apply go_spec (k := 0) hi
  · intro l hl
    rw [window_spec (by omega)]
    exact hp _ (by omega)
  · intro l hl
    rw [window_spec (by omega)]
    exact hp _ (by omega)
  · intro l hl
    have ha := interval_le_add i l
    have hb := fall_le i hi l
    have hc := interval_le_add 0 i
    rw [zero_add, show intervalCount 0 = 0 by decide, zero_add] at hc
    rw [window_spec (by omega), Nat.add_sub_of_le (by omega)]
    exact hp _ (by omega)
  · intro k hk
    simp at hk

theorem segments_spec {p L B i r s : ℕ} (hi : 0 < i) (hL : 2*(i+r*B) < L)
    (hp : ∀ k < L, p.testBit k = true ↔ k.Prime) (hs : SoundMask s) :
    (segments p B r i (intervalCount i) s).1 = intervalCount (i+r*B) ∧
    SoundMask (segments p B r i (intervalCount i) s).2 := by
  induction r generalizing i s with
  | zero => simp [segments, hs]
  | succ r ih =>
    rw [Nat.succ_mul r B] at hL
    have hh := block_spec (B := B) hi (by omega) hp
    rw [segments, hh.1, Nat.succ_mul r B, show i+(r*B+B) = i+B+r*B by omega]
    apply ih (by omega) (by omega)
    intro l hl
    rw [testBit_or, Bool.or_eq_true] at hl
    rcases hl with h | h
    · exact hs l h
    rw [testBit_shiftLeft, Bool.and_eq_true, decide_eq_true_eq] at h
    have h' := hh.2 _ h.2
    rwa [Nat.add_sub_of_le h.1] at h'

theorem small_sound : SoundMask small := by
  have hp : ∀ i < 6500, (sieve 6500 13 80).testBit i = true ↔ i.Prime :=
    fun _ hi => sieve_spec hi (by decide) (by decide)
  have h := scan_sound (j := 3237) hp (by decide : 1 ≤ 1) (by decide)
    (show SoundMask 0 by intro k hk; simp at hk)
  rw [show intervalCount 1 = 1 by decide] at h
  exact h

def Verified (i c : ℕ) : Prop := 0 < i ∧ intervalCount i = c ∧
  ∀ n, 53 ≤ n → n ≤ i+5000 → 1 < a n

theorem from_window {v i L n : ℕ} (hl : i ≤ n) (hu : n < i+L)
    (hv : window v i L = 2^L - 1) : v.testBit n = true := by
  have hh := congrArg (fun x : ℕ => x.testBit (n-i)) hv
  simp only [window_spec (show n-i < L by omega), Nat.add_sub_of_le hl,
    testBit_two_pow_sub_one, decide_eq_true (show n-i < L by omega)] at hh
  exact hh

set_option maxRecDepth 8000 in
theorem extend {i c d : ℕ} (hv : Verified i c) (hi : i ≤ 950001)
    (ht : correct i c d = true) : Verified (i+45000) d := by
  obtain ⟨h, rfl, hc⟩ := hv
  let p := sieve 2000003 21 1413
  let t := segments p 1000 45 i (intervalCount i) small
  let s := segments p 1000 5 (i+45000) t.1 t.2
  have hp : ∀ k < 2000003, p.testBit k = true ↔ k.Prime :=
    fun _ hk => sieve_spec hk (by decide) (by decide)
  have ht' : t.1 = intervalCount (i+45000) ∧ SoundMask t.2 :=
    segments_spec (r := 45) (B := 1000) h (by omega) hp small_sound
  have hs : SoundMask s.2 := by
    unfold s
    rw [ht'.1]
    exact (segments_spec (r := 5) (B := 1000) (by omega : 0 < i+45000)
      (by omega) hp ht'.2).2
  change (t.1 == d && window (combine s.2 3237).2 (i+3238) 46763 == 2^46763-1) = true at ht
  rw [Bool.and_eq_true, beq_iff_eq, beq_iff_eq] at ht
  refine ⟨by omega,ht'.1.symm.trans ht.1,?_⟩
  intro n hn hu
  by_cases hlo : n ≤ i+5000
  · exact hc _ hn hlo
  apply (combine_sound hs n 3237).2
  exact from_window (i := i+3238) (L := 46763) (by omega) (by omega) ht.2

set_option maxRecDepth 240000
set_option maxHeartbeats 8000000
set_option Elab.async false
theorem cert50001 : correct 50001 4459 8013 = true := by decide +kernel
theorem cert95001 : correct 95001 8013 11423 = true := by decide +kernel
theorem cert140001 : correct 140001 11423 14777 = true := by decide +kernel
theorem cert185001 : correct 185001 14777 18021 = true := by decide +kernel
theorem cert230001 : correct 230001 18021 21284 = true := by decide +kernel
theorem cert275001 : correct 275001 21284 24466 = true := by decide +kernel
theorem cert320001 : correct 320001 24466 27648 = true := by decide +kernel
theorem cert365001 : correct 365001 27648 30802 = true := by decide +kernel
theorem cert410001 : correct 410001 30802 33943 = true := by decide +kernel
theorem cert455001 : correct 455001 33943 36960 = true := by decide +kernel
theorem cert500001 : correct 500001 36960 40027 = true := by decide +kernel
theorem cert545001 : correct 545001 40027 43139 = true := by decide +kernel
theorem cert590001 : correct 590001 43139 46183 = true := by decide +kernel
theorem cert635001 : correct 635001 46183 49195 = true := by decide +kernel
theorem cert680001 : correct 680001 49195 52212 = true := by decide +kernel
theorem cert725001 : correct 725001 52212 55232 = true := by decide +kernel
theorem cert770001 : correct 770001 55232 58198 = true := by decide +kernel
theorem cert815001 : correct 815001 58198 61180 = true := by decide +kernel
theorem cert860001 : correct 860001 61180 64142 = true := by decide +kernel
theorem cert905001 : correct 905001 64142 67122 = true := by decide +kernel
theorem cert950001 : correct 950001 67122 70081 = true := by decide +kernel

theorem through_million {n : ℕ} (hl : 53 ≤ n) (hu : n ≤ 1000001) : 1 < a n := by
  have h50001 : Verified 50001 4459 :=
    ⟨by decide,midpoint,fun _ h l => through_100000 h (by omega)⟩
  have h95001 : Verified 95001 8013 := extend h50001 (by decide) cert50001
  have h140001 : Verified 140001 11423 := extend h95001 (by decide) cert95001
  have h185001 : Verified 185001 14777 := extend h140001 (by decide) cert140001
  have h230001 : Verified 230001 18021 := extend h185001 (by decide) cert185001
  have h275001 : Verified 275001 21284 := extend h230001 (by decide) cert230001
  have h320001 : Verified 320001 24466 := extend h275001 (by decide) cert275001
  have h365001 : Verified 365001 27648 := extend h320001 (by decide) cert320001
  have h410001 : Verified 410001 30802 := extend h365001 (by decide) cert365001
  have h455001 : Verified 455001 33943 := extend h410001 (by decide) cert410001
  have h500001 : Verified 500001 36960 := extend h455001 (by decide) cert455001
  have h545001 : Verified 545001 40027 := extend h500001 (by decide) cert500001
  have h590001 : Verified 590001 43139 := extend h545001 (by decide) cert545001
  have h635001 : Verified 635001 46183 := extend h590001 (by decide) cert590001
  have h680001 : Verified 680001 49195 := extend h635001 (by decide) cert635001
  have h725001 : Verified 725001 52212 := extend h680001 (by decide) cert680001
  have h770001 : Verified 770001 55232 := extend h725001 (by decide) cert725001
  have h815001 : Verified 815001 58198 := extend h770001 (by decide) cert770001
  have h860001 : Verified 860001 61180 := extend h815001 (by decide) cert815001
  have h905001 : Verified 905001 64142 := extend h860001 (by decide) cert860001
  have h950001 : Verified 950001 67122 := extend h905001 (by decide) cert905001
  have h995001 : Verified 995001 70081 := extend h950001 (by decide) cert950001
  exact h995001.2.2 n hl hu
theorem reduce_million
    (h : ∀ n ≥ 1000001, (Edge.like n).card = 0 ∨ (Edge.like n).card + 4 ≤ 4 * (Edge.mixed n).card) :
    (∀ n : ℕ, 9 < n → 0 < a n) ∧
    (∀ n : ℕ, 1 ≤ n → (a n = 1 ↔ n ∈ ([8, 10, 11, 26, 33, 50, 52] : List ℕ))) :=
  Edge.of_edges (by decide : 53 ≤ 1000001) (fun _ => through_million) h
end A239428.Seg

namespace A239428.Scale
open OMA.S_oeis_a239428 Nat Finset

def pop : ℕ → ℕ → ℕ
  | 0, p => p &&& 1
  | j+1, p => pop j (p &&& (2^(2^j)-1)) + pop j (p >>> (2^j))

theorem pop_spec (j p : ℕ) :
    pop j p = ((range (2^j)).filter (fun i => p.testBit i)).card := by
  induction j generalizing p with
  | zero =>
    rw [pop, pow_zero, range_one]
    rw [card_eq_sum_ones, sum_filter, sum_singleton]
    by_cases hp : p.testBit 0 = true
    · simp [hp]
      have h' := congrArg Bool.toNat hp
      simpa [Nat.testBit] using h'
    · simp [hp]
      have h' := congrArg Bool.toNat (Bool.eq_false_iff.mpr hp)
      simpa [Nat.testBit] using h'
  | succ j ih =>
    rw [pop,ih,ih,show 2^(j+1) = 2^j+2^j by rw [pow_succ,mul_two]]
    simp only [card_eq_sum_ones, sum_filter]
    rw [sum_range_add]
    apply congrArg₂ (· + ·)
    · apply sum_congr rfl
      intro i hi
      simp [mem_range.mp hi]
    · apply sum_congr rfl
      intro i _
      simp [testBit_shiftRight]

set_option maxRecDepth 180000 in
set_option maxHeartbeats 5000000 in
theorem mask_count : pop 17 (fullMask &&& (2^100002-1)) = 12168 := by decide +kernel

theorem prime_count : pop 14 (sieve 8393 14 91) = 1051 := by decide +kernel

set_option maxRecDepth 24000 in
set_option maxHeartbeats 700000 in
theorem index_count : intervalCount 100001 = 8392 := by
  have hv : Seg.Verified 50001 4459 :=
    ⟨by decide,midpoint,fun _ h l => through_100000 h (by omega)⟩
  have h₁ : intervalCount 95001 = 8013 :=
    (Seg.extend hv (by decide) Seg.cert50001).2.1
  have hp : ∀ i < 200003, (sieve 200003 18 446).testBit i = true ↔ i.Prime :=
    fun _ hi => sieve_spec hi (by decide) (by decide)
  have hh := scanC_correct (j := 5000) hp (by decide : 1 ≤ 95001) (by decide)
  rw [h₁, show 95001+5000 = 100001 by decide] at hh
  exact hh.symm.trans (by decide +kernel)

theorem good_count {s B j : ℕ} (hs : SoundMask s) :
    pop j (s &&& (2^(B+1)-1)) ≤ (good 0 B).card := by
  rw [pop_spec]
  apply card_le_card
  intro x hx
  have hh := (mem_filter.mp hx).2
  rw [testBit_and, Bool.and_eq_true, testBit_two_pow_sub_one, decide_eq_true_eq] at hh
  have hp := hs x hh.1
  exact mem_filter.mpr ⟨mem_Ioc.mpr ⟨pos_of_good hp, Nat.le_of_lt_succ hh.2⟩,hp⟩

theorem pi_count {L e r : ℕ} (he : L ≤ 2^e) (hr : L ≤ (r+2)^2) :
    primeCounting (L-1) ≤ pop e (sieve L e r) := by
  rw [pop_spec, ← primesLE_card_eq_primeCounting]
  apply card_le_card
  intro x hx
  obtain ⟨hle,hp⟩ := mem_primesLE.mp hx
  have := hp.two_le
  exact mem_filter.mpr ⟨mem_range.mpr (by omega),(sieve_spec (by omega) he hr).mpr hp⟩

theorem beyond {t u : ℕ} (ht : 100001 ≤ t) (hu : t ≤ u)
    (h₁ : 12168 ≤ (good 0 100001).card)
    (h₂ : primeCounting (intervalCount 100001) ≤ 1051) :
    11000 + primeCounting (intervalCount t) ≤ (good 0 u).card := by
  have hm := levels ht hu
  have he : good 0 u = good 0 100001 ∪ good 100001 u := by
    unfold good
    rw [← filter_union, Ioc_union_Ioc_eq_Ioc (by decide) (ht.trans hu)]
  have hd : Disjoint (good 0 100001) (good 100001 u) := by
    rw [disjoint_left]
    intro x hx hy
    have h := mem_Ioc.mp (mem_filter.mp hx).1
    have h' := mem_Ioc.mp (mem_filter.mp hy).1
    omega
  rw [he,card_union_of_disjoint hd]
  omega

theorem head_lower : 12168 ≤ (good 0 100001).card := by
  have h := good_count (B := 100001) (j := 17) fullMask_sound
  rw [show 100001+1 = 100002 by rfl] at h
  exact mask_count.ge.trans h

theorem count_upper : primeCounting (intervalCount 100001) ≤ 1051 := by
  rw [index_count]
  have h := pi_count (L := 8393) (e := 14) (r := 91) (by decide) (by decide)
  rw [prime_count] at h
  exact h

def estimate (m : ℕ) : ℕ :=
  let r := m/2
  let x := 2^(m-4)
  let L := (2^m - (m+1))/m
  let U := ((2*r)*2^r + 4*x)/(2*r)
  let d := m-6
  11000 + (min ((L-U)/4) (2^d) - (d+1))/d

theorem estimate_lower {m n : ℕ} (hm : 24 ≤ m) (hn : 2^m ≤ n) :
    estimate m ≤ (good 0 (n/2)).card := by
  let x := 2^(m-4)
  have hx : 100001 ≤ x :=
    le_trans (by decide : 100001 ≤ 2^20) (Nat.pow_le_pow_right (by decide) (by omega))
  have he : 16*x = 2^m := by
    unfold x
    rw [show 16 = 2^4 by decide, ← pow_add, Nat.add_sub_of_le (by omega)]
  obtain ⟨t,ht,hf⟩ := four_steps x
  obtain ⟨hl,hu⟩ := mem_Icc.mp ht
  rw [he] at hf
  have hh := beyond (hx.trans hl) (show t ≤ n/2 by omega) head_lower count_upper
  apply le_trans _ hh
  let r := m/2
  let L := (2^m - (m+1))/m
  let U := ((2*r)*2^r + 4*x)/(2*r)
  have ha : L ≤ primeCounting (2^m) := by
    have h := pi_lower (le_refl (2^m))
    exact Nat.div_le_of_le_mul (by omega)
  have hb : primeCounting x ≤ U := by
    unfold U
    rw [Nat.le_div_iff_mul_le (by unfold r; omega), mul_comm]
    exact pi_upper x r
  let d := m-6
  let y := min ((L-U)/4) (2^d)
  have hy : y ≤ intervalCount t := by unfold y; omega
  have hp := pi_lower (show y ≤ 2^d from min_le_right _ _)
  change 11000 + (y-(d+1))/d ≤ _
  apply Nat.add_le_add_left
  apply le_trans _ (monotone_primeCounting hy)
  exact Nat.div_le_of_le_mul (by omega)

set_option maxRecDepth 4096 in
theorem estimate_strong : ∀ i : Fin 10,
    (i.val+24+11) * 2^(i.val+24+1) < 5 * (estimate (i.val+24))^2 := by
  decide +kernel

def poly (j : ℕ) := 4*(2*j+12)*(16*(2*j)^2)^2

theorem poly_step (j : ℕ) : poly (j+17+1) ≤ 4*poly (j+17) := by
  unfold poly
  ring_nf
  gcongr <;> norm_num

theorem poly_strong {j : ℕ} (hj : 17 ≤ j) : poly j < 5*2^(2*j) := by
  induction j, hj using Nat.le_induction with
  | base => decide
  | succ j h ih =>
    have hs := poly_step (j-17)
    rw [Nat.sub_add_cancel h] at hs
    rw [mul_add, mul_one, pow_add]
    omega

theorem big_bound {m n : ℕ} (hm : 34 ≤ m) (hn : 2^m ≤ n) :
    (m+11)*2^(m+1) < 5*(good 0 (n/2)).card^2 := by
  let j := m/2
  have hj : 17 ≤ j := by unfold j; omega
  have he : 2*j ≤ m := by unfold j; omega
  have hu : m ≤ 2*j+1 := by unfold j; omega
  let b := 2^(2*j-9)
  have hb : 512*b = 2^(2*j) := by
    unfold b
    rw [show 512 = 2^9 by decide, ← pow_add, Nat.add_sub_of_le (by omega)]
  have hN := (Nat.pow_le_pow_right (by decide : 0 < 2) he).trans hn
  let R := (good 0 (n/2)).card
  let D := 16*(2*j)^2
  have hs : 2^(2*j) ≤ D*R := by
    have hd := dyadic_mass (show 16 ≤ j by omega) hb
    rw [hb] at hd
    apply le_trans hd
    apply Nat.mul_le_mul_left
    apply card_le_card
    intro k hk
    obtain ⟨h,hg⟩ := mem_filter.mp hk
    obtain ⟨hl,hr⟩ := mem_Ioc.mp h
    exact mem_filter.mpr ⟨mem_Ioc.mpr ⟨by omega,by omega⟩,hg⟩
  have hp := poly_strong hj
  change 4*(2*j+12)*D^2 < 5*2^(2*j) at hp
  apply lt_of_le_of_lt (b := (2*j+12)*2^(2*j+2))
  · exact Nat.mul_le_mul (by omega) (Nat.pow_le_pow_right (by decide) (by omega))
  apply lt_of_mul_lt_mul_right _ (Nat.zero_le (D^2))
  calc
    _ = 4*(2*j+12)*D^2 * 2^(2*j) := by rw [pow_add]; ring
    _ < 5*2^(2*j) * 2^(2*j) := Nat.mul_lt_mul_of_pos_right hp (by positivity)
    _ ≤ 5*(D*R) * (D*R) := by gcongr
    _ = _ := by change _ = 5*R^2*D^2; ring

theorem all_bound {m n : ℕ} (h : 1000001 < n) (hn : 2^m ≤ n) :
    (m+11)*2^(m+1) < 5*(good 0 (n/2)).card^2 := by
  by_cases hl : m ≤ 23
  · have hs : 12168 ≤ (good 0 (n/2)).card := by
      apply head_lower.trans
      apply card_le_card
      exact filter_subset_filter _ (Ioc_subset_Ioc_right (by omega))
    calc
      _ ≤ (23+11)*2^(23+1) := by gcongr; decide
      _ < 5*12168^2 := by decide
      _ ≤ _ := by gcongr
  by_cases hu : 34 ≤ m
  · exact big_bound hu hn
  have ht := estimate_strong ⟨m-24,by omega⟩
  dsimp only at ht
  rw [Nat.sub_add_cancel (by omega : 24 ≤ m)] at ht
  exact lt_of_lt_of_le ht (Nat.mul_le_mul_left 5 (Nat.pow_le_pow_left
    (estimate_lower (by omega) hn) _))

def F (n j : ℕ) := ∑ m ∈ Icc (n+1-2^j) n, (ordered m).card

theorem top_sum {n j : ℕ} (hn : n < 2^j) : (good 0 (n/2)).card^2 ≤ F n j := by
  let G := good 0 (n/2)
  have h : Set.MapsTo (fun z : ℕ × ℕ => z.1+z.2) ↑(G ×ˢ G) ↑(Icc (n+1-2^j) n) := by
    rintro ⟨x,y⟩ hxy
    obtain ⟨hx,hy⟩ := mem_product.mp hxy
    have hx' := mem_Ioc.mp (mem_filter.mp hx).1
    have hy' := mem_Ioc.mp (mem_filter.mp hy).1
    exact mem_Icc.mpr ⟨by dsimp; omega, by dsimp; omega⟩
  rw [sq, ← card_product, card_eq_sum_card_fiberwise h]
  apply sum_le_sum
  intro m hm
  apply card_le_card_of_injOn Prod.fst
  · rintro ⟨x,y⟩ hx
    obtain ⟨hxy,he⟩ := mem_filter.mp hx
    obtain ⟨hx',hy'⟩ := mem_product.mp hxy
    have ht : m-x = y := by change x+y=m at he; omega
    exact mem_ordered.mpr ⟨(mem_filter.mp hx').2,ht.symm ▸ (mem_filter.mp hy').2⟩
  · rintro ⟨x,y⟩ h₁ ⟨z,w⟩ h₂ he
    have ha : x+y=m := (mem_filter.mp h₁).2
    have hb : z+w=m := (mem_filter.mp h₂).2
    change x=z at he
    exact Prod.ext he (show y=w by omega)

theorem iteration {n : ℕ} (ha : a n ≤ 1) {j : ℕ}
    (h : ∀ i < j, (i+10)*F n (i+1) ≤ 2*(i+11)*F n i) :
    5*F n j ≤ (j+10)*2^j := by
  induction j with
  | zero =>
    have hh := ordered_small ha
    simp [F]
    omega
  | succ j ih =>
    have hh := ih (fun i hi => h i (by omega))
    have ht := h j (by omega)
    apply le_of_mul_le_mul_left _ (show 0 < j+10 by omega)
    rw [pow_succ]
    linarith only [ht, Nat.mul_le_mul_left (2*(j+11)) hh]

theorem bad_scale {n : ℕ} (hn : 1000001 < n) (ha : a n ≤ 1) :
    ∃ j ≤ Nat.log 2 n, 2*(j+11)*F n j < (j+10)*F n (j+1) := by
  by_contra! h
  let m := Nat.log 2 n
  have hb := all_bound hn (pow_log_le_self 2 (by omega : n ≠ 0))
  have ht := top_sum (lt_pow_succ_log_self (by decide : 1 < 2) n)
  have hs := iteration (j := m+1) ha (fun i hi => h i (by unfold m at hi; omega))
  unfold m at hs
  exact hb.not_ge ((Nat.mul_le_mul_left 5 ht).trans hs)

theorem of_doubling
    (h : ∀ n > 1000001, ∀ j ≤ Nat.log 2 n, (j+10)*F n (j+1) ≤ 2*(j+11)*F n j) :
    (∀ n : ℕ, 9 < n → 0 < a n) ∧
    (∀ n : ℕ, 1 ≤ n → (a n = 1 ↔ n ∈ ([8, 10, 11, 26, 33, 50, 52] : List ℕ))) := by
  apply reduction.mpr
  intro n hn
  rcases le_or_gt n 1000001 with hl | hl
  · exact Seg.through_million hn hl
  by_contra! ha
  obtain ⟨j,hj,h'⟩ := bad_scale hl ha
  exact h'.not_ge (h n hl j hj)
end A239428.Scale

namespace A239428.Residues
open OMA.S_oeis_a239428 Nat Finset

def bucket (S : Finset ℕ) (q a : ℕ) := S.filter fun x => x%q=a
def popular (S : Finset ℕ) (q a : ℕ) : Prop := S.card ≤ 4*q*(bucket S q a).card

instance (S : Finset ℕ) (q a : ℕ) : Decidable (popular S q a) := by
  unfold popular
  infer_instance

def back (q r a : ℕ) := (r+q-a)%q

theorem back_add {q r a : ℕ} (hr : r < q) (ha : a < q) :
    (a + back q r a)%q = r := by
  rw [back, Nat.add_mod_mod, Nat.add_sub_of_le (by omega), Nat.add_mod_right, Nat.mod_eq_of_lt hr]

theorem back_back {q r a : ℕ} (hr : r < q) (ha : a < q) :
    back q r (back q r a) = a := by
  have hb := Nat.mod_lt (r+q-a) (show 0 < q by omega)
  have h₁ := back_add hr (show back q r a < q from hb)
  have h₂ := back_add hr ha
  rw [add_comm a] at h₂
  have hh : back q r a + back q r (back q r a) ≡ back q r a + a [MOD q] :=
    h₁.trans h₂.symm
  exact (Nat.ModEq.add_left_cancel' _ hh).eq_of_lt_of_lt (Nat.mod_lt _ (by omega)) ha

def indicator (S : Finset ℕ) (q a : ℕ) : ℤ := if popular S q a then 1 else 0

def weight (S : Finset ℕ) (q r a : ℕ) : ℤ :=
  indicator S q a - indicator S q (back q r a)

theorem weight_bound (S : Finset ℕ) (q r a : ℕ) :
    -1 ≤ weight S q r a ∧ weight S q r a ≤ 1 := by
  unfold weight indicator
  split_ifs <;> omega

theorem weight_zero (S : Finset ℕ) {q r : ℕ} (hr : r < q) :
    ∑ a ∈ range q, weight S q r a = 0 := by
  simp only [weight, sum_sub_distrib, sub_eq_zero]
  refine sum_bij' (fun a _ => back q r a) (fun a _ => back q r a)
    (fun _ _ => mem_range.mpr (Nat.mod_lt _ (by omega)))
    (fun _ _ => mem_range.mpr (Nat.mod_lt _ (by omega)))
    (fun _ h => back_back hr (mem_range.mp h))
    (fun _ h => back_back hr (mem_range.mp h)) ?_
  intro a ha
  rw [back_back hr (mem_range.mp ha)]

theorem unpopular_bound (S : Finset ℕ) {q : ℕ} (hq : 0 < q) :
    4 * (S.filter fun x => ¬popular S q (x%q)).card ≤ S.card := by
  let U := (range q).filter fun a => ¬popular S q a
  have he : (S.filter fun x => ¬popular S q (x%q)).card =
      ∑ a ∈ U, (bucket S q a).card := by
    unfold bucket
    rw [sum_card_fiberwise_eq_card_filter]
    congr 1
    exact filter_congr (fun x _ => by simp [U,Nat.mod_lt x hq])
  rw [he]
  apply le_of_mul_le_mul_right _ hq
  calc
    _ = ∑ a ∈ U, 4*q*(bucket S q a).card := by rw [← mul_sum]; ring
    _ ≤ ∑ _a ∈ U, S.card := by
      apply sum_le_sum
      intro a ha
      exact (lt_of_not_ge (mem_filter.mp ha).2).le
    _ ≤ _ := by
      rw [sum_const,smul_eq_mul,mul_comm]
      exact Nat.mul_le_mul_left _ ((card_filter_le ..).trans_eq (card_range _))

def misses (S : Finset ℕ) (q r : ℕ) : Prop :=
  ∀ a < q, popular S q a → ¬popular S q (back q r a)

theorem weight_large {S : Finset ℕ} {q r : ℕ} (hq : 0 < q) (h : misses S q r) :
    (S.card:ℤ) ≤ 2 * ∑ x ∈ S, weight S q r (x%q) := by
  have ht : (∑ x ∈ S, ((1:ℤ) - 2*(if ¬popular S q (x%q) then 1 else 0))) ≤
      ∑ x ∈ S, weight S q r (x%q) := by
    apply sum_le_sum
    intro x _
    by_cases hx : popular S q (x%q)
    · simp [weight,indicator,hx,h _ (Nat.mod_lt _ hq) hx]
    · simpa [hx] using (weight_bound S q r (x%q)).1
  rw [sum_sub_distrib, ← mul_sum, sum_boole, sum_const, nsmul_eq_mul, mul_one] at ht
  have hu := unpopular_bound S hq
  omega

theorem crt_zero {p q : ℕ} (hp : 0 < p) (hq : 0 < q) (hc : p.Coprime q)
    {f g : ℕ → ℤ} (hf : ∑ a ∈ range p, f a = 0) :
    ∑ x ∈ range (p*q), f (x%p) * g (x%q) = 0 := by
  have he : (∑ z ∈ range p ×ˢ range q, f z.1 * g z.2) = 0 := by
    rw [sum_product]
    simp only [← mul_sum, ← sum_mul, hf, zero_mul]
  rw [← he]
  apply sum_bij (fun x _ => (x%p,x%q))
  · exact fun x _ => mem_product.mpr ⟨mem_range.mpr (Nat.mod_lt _ hp),
      mem_range.mpr (Nat.mod_lt _ hq)⟩
  · intro x hx y hy he
    have hh : x ≡ y [MOD p*q] := (modEq_and_modEq_iff_modEq_mul hc).mp
      ⟨congrArg Prod.fst he,congrArg Prod.snd he⟩
    exact hh.eq_of_lt_of_lt (mem_range.mp hx) (mem_range.mp hy)
  · rintro ⟨a,b⟩ hab
    obtain ⟨ha,hb⟩ := mem_product.mp hab
    let z := Nat.chineseRemainder hc a b
    have h₁ : z.val%p=a%p := z.property.1
    have h₂ : z.val%q=b%q := z.property.2
    refine ⟨z.val%(p*q),mem_range.mpr (Nat.mod_lt _ (by positivity)),?_⟩
    simp only [mod_mod_of_dvd _ (dvd_mul_right p q), mod_mod_of_dvd _ (dvd_mul_left q p),
      h₁,h₂,Nat.mod_eq_of_lt (mem_range.mp ha), Nat.mod_eq_of_lt (mem_range.mp hb)]
  · exact fun _ _ => rfl

theorem period_bound {d : ℕ} (hd : 0 < d) (f : ℕ → ℤ)
    (hz : ∑ i ∈ range d, f i = 0) (hs : ∀ i, f (d+i) = f i) (hf : ∀ i, f i ≤ 1) :
    ∀ n, ∑ i ∈ range n, f i ≤ (d : ℤ) := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    rcases lt_or_ge n d with hn | hn
    · have h := sum_le_card_nsmul (range n) f 1 (fun i _ => hf i)
      rw [card_range, nsmul_eq_mul, mul_one] at h
      exact h.trans (by exact_mod_cast hn.le)
    · rw [← Nat.add_sub_of_le hn, sum_range_add, hz, zero_add]
      simp only [hs]
      exact ih (n-d) (by omega)

theorem pair_bound {p q : ℕ} (hp : 0 < p) (hq : 0 < q) (hc : p.Coprime q)
    {f g : ℕ → ℤ} (hf : ∑ a ∈ range p, f a = 0)
    (hf' : ∀ i, -1 ≤ f i ∧ f i ≤ 1) (hg' : ∀ i, -1 ≤ g i ∧ g i ≤ 1) (n : ℕ) :
    ∑ x ∈ range n, f (x%p) * g (x%q) ≤ (↑(p*q : ℕ) : ℤ) := by
  apply period_bound (by positivity) _ (crt_zero hp hq hc hf)
  · intro i
    simp [Nat.add_mod, Nat.mul_mod_right, Nat.mul_mod_left]
  · intro i
    have ha := hf' (i%p)
    have hb := hg' (i%q)
    nlinarith

theorem energy {Q : Finset ℕ} {B N : ℕ} {w : ℕ → ℕ → ℤ}
    (hd : ∀ q ∈ Q, ∀ x, -1 ≤ w q x ∧ w q x ≤ 1)
    (ho : ∀ q ∈ Q, ∀ p ∈ Q, q ≠ p →
      (∑ x ∈ range N, w q x * w p x) ≤ (B:ℤ)^2) :
    (∑ x ∈ range N, (∑ q ∈ Q, w q x)^2) ≤
      Q.card * ((N:ℤ) + Q.card * (B:ℤ)^2) := by
  calc
    _ = ∑ q ∈ Q, ∑ p ∈ Q, ∑ x ∈ range N, w q x * w p x := by
      simp only [sq,sum_mul,mul_sum]
      rw [sum_comm]
      apply sum_congr rfl
      intro q _
      rw [sum_comm]
      simp only [mul_comm]
    _ ≤ ∑ q ∈ Q, ∑ p ∈ Q, ((if q = p then (N:ℤ) else 0) + (B:ℤ)^2) := by
      apply sum_le_sum
      intro q hq
      apply sum_le_sum
      intro p hp
      by_cases he : q = p
      · subst p
        rw [if_pos rfl]
        have hh : (∑ x ∈ range N, w q x * w q x) ≤ ∑ _x ∈ range N, (1:ℤ) := by
          apply sum_le_sum
          intro x _
          have ht := hd q hq x
          nlinarith
        simpa using hh.trans (le_add_of_nonneg_right (sq_nonneg (B:ℤ)))
      · rw [if_neg he,zero_add]
        exact ho _ hq _ hp he
    _ = _ := by
      trans ∑ _q ∈ Q, ((N:ℤ)+Q.card*(B:ℤ)^2)
      · apply sum_congr rfl
        intro q hq
        simp [sum_add_distrib,hq]
      · simp

theorem cs_bound {S Q : Finset ℕ} {B N : ℕ} {w : ℕ → ℕ → ℤ}
    (hS : S ⊆ range N)
    (hl : ∀ q ∈ Q, (S.card:ℤ) ≤ 2*∑ x ∈ S, w q x)
    (he : (∑ x ∈ range N, (∑ q ∈ Q, w q x)^2) ≤
      Q.card * ((N:ℤ) + Q.card * (B:ℤ)^2)) :
    (Q.card*S.card)^2 ≤ 4*S.card*(Q.card*(N+Q.card*B^2)) := by
  let W := fun x => ∑ q ∈ Q, w q x
  have ht : (Q.card:ℤ)*S.card ≤ 2*∑ x ∈ S, W x := by
    have hh := sum_le_sum hl
    rw [sum_const, nsmul_eq_mul, ← mul_sum,sum_comm] at hh
    exact hh
  have hr : (∑ x ∈ S, W x)^2 ≤ (S.card:ℤ)* ∑ x ∈ S, W x ^ 2 := by
    simpa using sum_mul_sq_le_sq_mul_sq S (fun _ => (1:ℤ)) W
  have he' : (∑ x ∈ S, W x^2) ≤ Q.card * ((N:ℤ) + Q.card * (B:ℤ)^2) :=
    (sum_le_sum_of_subset_of_nonneg hS (fun _ _ _ => sq_nonneg _)).trans he
  have hh : ((Q.card:ℤ)*S.card)^2 ≤ 4*S.card*(Q.card*((N:ℤ)+Q.card*(B:ℤ)^2)) := by
    have ha := pow_le_pow_left₀ (by positivity) ht 2
    nlinarith only [ha,hr,mul_le_mul_of_nonneg_left he' (Int.natCast_nonneg S.card)]
  exact_mod_cast hh

theorem few_missing {S Q : Finset ℕ} {B N : ℕ}
    (hS : S ⊆ range N) (hB : 8 * B^2 ≤ S.card)
    (hq : ∀ q ∈ Q, q ≤ B ∧ ∃ r < q, misses S q r)
    (hc : (Q : Set ℕ).Pairwise Nat.Coprime) :
    Q.card * S.card ≤ 8*N := by
  have hx : ∀ q, ∃ r, q ∈ Q → r < q ∧ misses S q r := by
    intro q
    by_cases h : q ∈ Q
    · obtain ⟨r,hr,hm⟩ := (hq q h).2
      exact ⟨r,fun _ => ⟨hr,hm⟩⟩
    · exact ⟨0, by tauto⟩
  choose r hr using hx
  let w := fun q x => weight S q (r q) (x%q)
  have hd : ∀ q ∈ Q, ∀ x, -1 ≤ w q x ∧ w q x ≤ 1 :=
    fun _ _ _ => weight_bound ..
  have ho : ∀ q ∈ Q, ∀ p ∈ Q, q ≠ p →
      (∑ x ∈ range N, w q x * w p x) ≤ (B:ℤ)^2 := by
    intro q hq' p hp he
    have hrq := (hr q hq').1
    have hrp := (hr p hp).1
    refine (pair_bound (show 0 < q by omega) (show 0 < p by omega) (hc hq' hp he)
      (weight_zero S hrq) (weight_bound S q (r q)) (weight_bound S p (r p)) N).trans ?_
    rw [sq]
    exact_mod_cast Nat.mul_le_mul (hq q hq').1 (hq p hp).1
  have hl : ∀ q ∈ Q, (S.card:ℤ) ≤ 2*∑ x ∈ S, w q x := by
    intro q h
    obtain ⟨h₁,h₂⟩ := hr q h
    exact weight_large (by omega) h₂
  have hu := cs_bound hS hl (energy hd ho)
  rcases Nat.eq_zero_or_pos (Q.card*S.card) with h | h
  · omega
  have ht : Q.card*S.card ≤ 4*(N+Q.card*B^2) := by
    apply le_of_mul_le_mul_left _ h
    nlinarith only [hu]
  nlinarith only [ht,Nat.mul_le_mul_left Q.card hB]

def classSums (b u q r : ℕ) := (Ioc (2*b) (2*u)).filter fun n => n%q=r

theorem class_size {b u q r : ℕ} (_hq : 0 < q) (hu : q ≤ u) :
    q*(classSums b u q r).card ≤ 3*u := by
  have hh : (classSums b u q r).card ≤ (range (2*u/q+1)).card := by
    apply card_le_card_of_injOn (fun n : ℕ => n/q)
    · intro n hn
      have h₁ := (mem_Ioc.mp (mem_filter.mp hn).1).2
      exact mem_range.mpr (Nat.lt_succ_of_le (Nat.div_le_div_right h₁))
    · intro n hn m hm he
      have h₁ : n%q = r := (mem_filter.mp hn).2
      have h₂ : m%q = r := (mem_filter.mp hm).2
      change n/q=m/q at he
      exact (Nat.mod_add_div n q).symm.trans (by rw [he,h₁,← h₂,Nat.mod_add_div])
  rw [card_range] at hh
  refine (Nat.mul_le_mul_left _ hh).trans ?_
  rw [mul_add,mul_one]
  have := Nat.mul_div_le (2*u) q
  omega

theorem bucket_sum {b u q r t v : ℕ} (he : (t+v)%q = r) :
    (bucket (good b u) q t).card * (bucket (good b u) q v).card ≤
      ∑ n ∈ classSums b u q r, 2*a n := by
  let P := bucket (good b u) q t ×ˢ bucket (good b u) q v
  have h : Set.MapsTo (fun z : ℕ × ℕ => z.1 + z.2) ↑P ↑(classSums b u q r) := by
    rintro ⟨x,y⟩ hxy
    obtain ⟨hx,hy⟩ := mem_product.mp hxy
    obtain ⟨hx,hx'⟩ := mem_filter.mp hx
    obtain ⟨hy,hy'⟩ := mem_filter.mp hy
    have h₁ := mem_Ioc.mp (mem_filter.mp hx).1
    have h₂ := mem_Ioc.mp (mem_filter.mp hy).1
    change x+y ∈ classSums b u q r
    refine mem_filter.mpr ⟨mem_Ioc.mpr ⟨by omega, by omega⟩,?_⟩
    rw [Nat.add_mod,hx',hy',he]
  rw [← card_product,card_eq_sum_card_fiberwise h]
  apply sum_le_sum
  intro n hn
  refine le_trans ?_ (fiber_le b u n)
  apply card_le_card
  intro z hz
  obtain ⟨hz,he⟩ := mem_filter.mp hz
  obtain ⟨ha,hb⟩ := mem_product.mp hz
  exact mem_filter.mpr ⟨mem_product.mpr ⟨(mem_filter.mp ha).1,(mem_filter.mp hb).1⟩,he⟩

theorem missing_of_small {b u q r M : ℕ} (hr : r < q) (hu : q ≤ u)
    (hs : 96*M*q*u < (good b u).card^2) (hm : ∀ n ∈ classSums b u q r, a n ≤ M) :
    misses (good b u) q r := by
  intro t ht h₁ h₂
  let I := classSums b u q r
  have hc := class_size (b := b) (r := r) (by omega : 0 < q) hu
  have hsum : (∑ n ∈ I, 2*a n) ≤ I.card * (2*M) := by
    simpa using sum_le_card_nsmul I (fun n => 2*a n) (2*M)
      (fun n hn => Nat.mul_le_mul_left _ (hm n hn))
  apply hs.not_ge
  unfold popular at h₁ h₂
  calc
    _ ≤ (4*q*(bucket (good b u) q t).card) *
        (4*q*(bucket (good b u) q (back q r t)).card) := by rw [sq]; exact Nat.mul_le_mul h₁ h₂
    _ = 16*q^2*((bucket (good b u) q t).card *
        (bucket (good b u) q (back q r t)).card) := by ring
    _ ≤ 16*q^2*(I.card*(2*M)) :=
      Nat.mul_le_mul_left _ ((bucket_sum (back_add hr ht)).trans hsum)
    _ = (32*M*q)*(q*I.card) := by ring
    _ ≤ (32*M*q)*(3*u) := Nat.mul_le_mul_left _ hc
    _ = _ := by ring

theorem exceptional {b u B M : ℕ} {Q : Finset ℕ}
    (hB : 8*B^2 ≤ (good b u).card) (hu : B ≤ u)
    (hs : 96*M*B*u < (good b u).card^2) (hc : (Q : Set ℕ).Pairwise Nat.Coprime)
    (hQ : ∀ q ∈ Q, q ≤ B ∧ ∃ r < q, ∀ n ∈ classSums b u q r, a n ≤ M) :
    Q.card * (good b u).card ≤ 8*(u+1) := by
  apply few_missing (B := B) _ hB _ hc
  · intro x hx
    exact mem_range.mpr (Nat.lt_succ_of_le (mem_Ioc.mp (mem_filter.mp hx).1).2)
  · intro q hq
    obtain ⟨h, r, hr, hm⟩ := hQ q hq
    refine ⟨h,r,hr,missing_of_small hr (h.trans hu) ?_ hm⟩
    exact lt_of_le_of_lt (by gcongr) hs

theorem dyadic_exceptions {j b B M : ℕ} {Q : Finset ℕ} (hj : 16 ≤ j)
    (hb : 512*b = 2^(2*j))
    (hB : 128*(2*j)^2*B^2 ≤ 2^(2*j))
    (hM : 12288*(2*j)^4*M*B < 2^(2*j))
    (hc : (Q : Set ℕ).Pairwise Nat.Coprime)
    (hQ : ∀ q ∈ Q, q ≤ B ∧ ∃ r < q, ∀ n ∈ classSums b (256*b) q r, a n ≤ M) :
    Q.card ≤ 128*(2*j)^2 := by
  let D := 16*(2*j)^2
  let s := (good b (256*b)).card
  have hd : 0 < D := by unfold D; positivity
  have hs : 512*b ≤ D*s := dyadic_mass hj hb
  have hp : 0 < 512*b := by rw [hb]; positivity
  rw [← hb] at hB hM
  have h₁ : 8*B^2 ≤ s := by
    apply le_of_mul_le_mul_left _ hd
    unfold D
    apply le_trans _ hs
    linarith only [hB]
  have h₂ : B ≤ 256*b := by
    have hh : s ≤ 256*b := by
      have he : s ≤ (Ioc b (256*b)).card := card_filter_le ..
      rw [Nat.card_Ioc] at he
      omega
    exact (show B ≤ 8*B^2 by nlinarith).trans (h₁.trans hh)
  have h₃ : 96*M*B*(256*b) < s^2 := by
    apply lt_of_mul_lt_mul_left _ (Nat.zero_le (D^2))
    calc
      _ = (12288*(2*j)^4*M*B)*(512*b) := by unfold D; ring
      _ < (512*b)*(512*b) := Nat.mul_lt_mul_of_pos_right hM hp
      _ ≤ (D*s)*(D*s) := Nat.mul_le_mul hs hs
      _ = _ := by ring
  have he : Q.card * s ≤ 8*(256*b+1) := exceptional h₁ h₂ h₃ hc hQ
  apply le_of_mul_le_mul_right _ hp
  calc
    _ ≤ Q.card*(D*s) := Nat.mul_le_mul_left _ hs
    _ = D*(Q.card*s) := by ring
    _ ≤ D*(8*(512*b)) := Nat.mul_le_mul_left _ (by omega)
    _ = _ := by unfold D; ring
end A239428.Residues

namespace A239428.Sift
open OMA.S_oeis_a239428 A239428.Sharp A239428.Gaps
open Nat hiding log
open Finset
open Real (log)

noncomputable def euler (p : ℕ) : ℝ := (1-(p:ℝ)⁻¹)^2

theorem euler_pos {p : ℕ} (hp : p.Prime) : 0 < euler p := by
  have h : (1:ℝ) < p := by exact_mod_cast hp.one_lt
  exact pow_pos (sub_pos.mpr (inv_lt_one_of_one_lt₀ h)) _

theorem product_bound (Y : ℕ) (_hy : 1 ≤ Y) :
    log Y ^ 2 * ∏ p ∈ Y.primesLE, euler p ≤ 1 := by
  let A := Y.factorial
  have ha : 0 < A := factorial_pos _
  have h : log Y * A.totient ≤ A := calc
    _ ≤ (harmonic Y : ℝ) * A.totient := by
      have := log_le_harmonic_floor (Y:ℝ) (by positivity)
      rw [Nat.floor_natCast] at this
      exact mul_le_mul_of_nonneg_right this (by positivity)
    _ = ∑ i ∈ Icc 1 Y, (i:ℝ)⁻¹ * A.totient := by
      simp [harmonic_eq_sum_Icc,sum_mul]
    _ ≤ ∑ i ∈ Icc 1 Y, (↑(totient (A/i)) : ℝ) := by
      apply sum_le_sum
      intro i hi
      obtain ⟨hl,hu⟩ := mem_Icc.mp hi
      have hd : i ∣ A := dvd_factorial hl hu
      have hh := tot_mul_le i (A/i)
      rw [Nat.mul_div_cancel' hd] at hh
      rw [inv_mul_le_iff₀ (by positivity)]
      exact_mod_cast hh
    _ ≤ ∑ i ∈ A.divisors, (↑(totient (A/i)) : ℝ) := by
      apply sum_le_sum_of_subset_of_nonneg
      · intro i hi
        obtain ⟨hl,hu⟩ := mem_Icc.mp hi
        exact Nat.mem_divisors.mpr ⟨dvd_factorial hl hu,ha.ne'⟩
      · intros; positivity
    _ = A := by rw [← Nat.cast_sum, Nat.sum_div_divisors, sum_totient]
  have he : A.primeFactors = Y.primesLE := by
    ext p
    rw [mem_primeFactors,mem_primesLE]
    exact ⟨fun h => ⟨(h.1.dvd_factorial).mp h.2.1,h.1⟩,
      fun h => ⟨h.2,h.2.dvd_factorial.mpr h.1,ha.ne'⟩⟩
  have hp := Nat.totient_eq_mul_prod_factors A
  rw [he] at hp
  have hp' : (A.totient : ℝ) = A * ∏ p ∈ Y.primesLE, (1-(p:ℝ)⁻¹) := by
    simpa only [Rat.cast_natCast, Rat.cast_prod, Rat.cast_mul, Rat.cast_sub, Rat.cast_one, Rat.cast_inv] using congrArg (fun z : ℚ => (z:ℝ)) hp
  have hl := Real.log_natCast_nonneg Y
  have ht := pow_le_pow_left₀ (by positivity) h 2
  rw [hp',mul_pow,mul_pow] at ht
  unfold euler
  rw [Finset.prod_pow]
  apply le_of_mul_le_mul_left _ (show 0 < (A:ℝ)^2 by positivity)
  linarith only [ht]

theorem prime_log_bound (Y : ℕ) (hy : 1 ≤ Y) :
    (∑ p ∈ Y.primesLE, log p / p) ≤ 2*log Y := by
  apply le_of_mul_le_mul_left _ (show 0 < (Y:ℝ) by positivity)
  calc
    _ ≤ 2 * (∑ p ∈ Y.primesLE, (↑(Y/p) : ℝ) * log p) := by
      rw [mul_sum,mul_sum]
      apply sum_le_sum
      intro p hp
      obtain ⟨hl,hp⟩ := mem_primesLE.mp hp
      have hh := Nat.lt_mul_div_succ Y hp.pos
      have ht : 1 ≤ Y/p := Nat.div_pos hl hp.pos
      have hn : (Y:ℝ) ≤ 2 * ↑(Y/p) * p := by
        exact_mod_cast (show Y ≤ 2*(Y/p)*p by nlinarith [Nat.mul_le_mul_right p ht])
      have ha : (0:ℝ) < p := by exact_mod_cast hp.pos
      rw [← mul_div_assoc, div_le_iff₀ ha]
      nlinarith only [mul_le_mul_of_nonneg_right hn (Real.log_natCast_nonneg p)]
    _ ≤ 2 * L Y := by
      rw [L_expand le_rfl]
      gcongr
      apply le_trans (b := ∑ p ∈ Y.primesLE, (↑(Y/p) : ℝ) * ArithmeticFunction.vonMangoldt p)
      · apply sum_le_sum
        intro p hp
        rw [ArithmeticFunction.vonMangoldt_apply_prime (mem_primesLE.mp hp).2]
      · apply sum_le_sum_of_subset_of_nonneg
        · intro p hp
          exact mem_Ioc.mpr ⟨(mem_primesLE.mp hp).2.pos,(mem_primesLE.mp hp).1⟩
        · intro i _ _
          exact mul_nonneg (by positivity) ArithmeticFunction.vonMangoldt_nonneg
    _ ≤ _ := by
      have h : L Y ≤ ∑ _i ∈ range Y, log Y := by
        apply sum_le_sum
        intro i hi
        exact Real.log_le_log (by positivity) (by exact_mod_cast mem_range.mp hi)
      rw [sum_const,card_range,nsmul_eq_mul] at h
      linarith

noncomputable def v (T : Finset ℕ) (p : ℕ) : ℝ :=
  if p ∈ T then 1 else 2/((p:ℝ)-2)

def primes (K Y : ℕ) := Y.primesLE \ K.primesLE
theorem prime_info {K Y p : ℕ} :
    p ∈ primes K Y ↔ p.Prime ∧ K < p ∧ p ≤ Y := by
  simp only [primes, mem_sdiff, mem_primesLE]
  grind

theorem v_bounds (T : Finset ℕ) {p : ℕ} (hp : 5 ≤ p) :
    0 < v T p ∧ v T p ≤ 1 := by
  have h : (5:ℝ) ≤ p := by exact_mod_cast hp
  unfold v
  split
  · norm_num
  · exact ⟨div_pos (by norm_num) (by linarith),
      (div_le_one (by linarith : (0:ℝ) < p-2)).mpr (by linarith)⟩

theorem euler_local (T : Finset ℕ) {p : ℕ} (hp : 9 ≤ p) :
    (if p ∈ T then (3/2:ℝ) else 1) ≤ (1+v T p)*euler p := by
  have h : (9:ℝ) ≤ p := by exact_mod_cast hp
  have h' : (0:ℝ) < p-2 := by linarith
  unfold v euler
  split
  · field_simp
    nlinarith
  · field_simp
    nlinarith

theorem euler_full (K Y : ℕ) (T : Finset ℕ) (hk : 8 ≤ K) (hy : K ≤ Y)
    (ht : T ⊆ primes K Y) :
    (3/2:ℝ)^T.card * (∏ p ∈ K.primesLE, euler p) * log Y ^ 2 ≤
      ∏ p ∈ primes K Y, (1+v T p) := by
  have he : (3/2:ℝ)^T.card ≤
      (∏ p ∈ primes K Y, (1+v T p)) * ∏ p ∈ primes K Y, euler p := by
    rw [← prod_mul_distrib]
    calc
      _ = ∏ p ∈ primes K Y, (if p ∈ T then (3/2:ℝ) else 1) := by
        rw [← prod_filter,filter_mem_eq_inter,inter_eq_right.mpr ht,prod_const]
      _ ≤ _ := by
        apply prod_le_prod
        · intro p _
          split <;> norm_num
        · intro p hp
          exact euler_local T (by have := (prime_info.mp hp).2.1; omega)
  have hs : K.primesLE ⊆ Y.primesLE := fun p hp =>
    mem_primesLE.mpr ⟨(mem_primesLE.mp hp).1.trans hy,(mem_primesLE.mp hp).2⟩
  have h₁ : 0 ≤ ∏ p ∈ K.primesLE, euler p :=
    prod_nonneg fun p hp => (euler_pos (mem_primesLE.mp hp).2).le
  have h₂ : 0 ≤ ∏ p ∈ primes K Y, (1+v T p) := by
    apply prod_nonneg
    intro p hp
    have := (v_bounds T (by have := (prime_info.mp hp).2.1; omega : 5 ≤ p)).1
    linarith
  have h₃ := product_bound Y (by omega)
  rw [← prod_sdiff hs] at h₃
  unfold primes at he h₂ ⊢
  linarith only [mul_le_mul_of_nonneg_right he (mul_nonneg h₁ (sq_nonneg (log Y))),
    mul_le_mul_of_nonneg_left h₃ h₂]

def modulus (P : Finset ℕ) := ∏ p ∈ P, p
noncomputable def mass (T : ℕ → ℝ) (P : Finset ℕ) := ∏ p ∈ P, T p
def small (P : Finset ℕ) (Y : ℕ) := P.powerset.filter fun D => modulus D ≤ Y^10
noncomputable def total (T : ℕ → ℝ) (P : Finset ℕ) (Y : ℕ) := ∑ D ∈ small P Y, mass T D

theorem weighted_sum (T : ℕ → ℝ) (P : Finset ℕ) (hp : ∀ p ∈ P, 0 < T p ∧ 5 ≤ p) :
    (∑ D ∈ P.powerset, mass T D * log (modulus D)) =
      (∏ p ∈ P, (1+T p)) * ∑ p ∈ P, (T p / (1+T p)) * log p := by
  induction P using Finset.induction with
  | empty => simp [modulus,mass]
  | @insert a P ha ih =>
    have hv := (hp a (mem_insert_self ..)).1
    have hm := ih fun p h => hp _ (mem_insert_of_mem h)
    have ht : (∑ D ∈ P.powerset, mass T (insert a D) * log (modulus (insert a D))) =
        T a * (∑ D ∈ P.powerset, mass T D * log (modulus D)) +
        (T a * log a) * (∑ D ∈ P.powerset, mass T D) := by
      rw [mul_sum,mul_sum,← sum_add_distrib]
      apply sum_congr rfl
      intro D hD
      have hh : a ∉ D := fun h => ha (mem_powerset.mp hD h)
      have h₁ : 0 < modulus D := prod_pos fun p h =>
        lt_of_lt_of_le (by decide) (hp p (mem_insert_of_mem (mem_powerset.mp hD h))).2
      have h₂ := (hp a (mem_insert_self ..)).2
      unfold mass modulus
      unfold modulus at h₁
      rw [prod_insert hh,prod_insert hh,Nat.cast_mul,
        Real.log_mul (by positivity) (by positivity)]
      ring
    rw [sum_powerset_insert ha, ht, hm, prod_insert ha, sum_insert ha]
    have hs : (∑ D ∈ P.powerset, mass T D) = ∏ p ∈ P, (1+T p) :=
      (prod_one_add _).symm
    rw [hs]
    field_simp
    ring

theorem log_cost {K Y : ℕ} {T : Finset ℕ} (hk : 8 ≤ K) (_hy : K ≤ Y)
    (ht : T ⊆ primes K Y) (hm : modulus T ≤ Y) :
    (∑ p ∈ primes K Y, (v T p / (1+v T p)) * log p) ≤ 5*log Y := by
  have hl : 0 < modulus T := prod_pos fun p h => (prime_info.mp (ht h)).1.pos
  have hl' : ∑ p ∈ T, log p ≤ log Y := by
    have h := Real.log_le_log (show 0 < (modulus T:ℝ) by positivity)
      (show (modulus T:ℝ) ≤ Y by exact_mod_cast hm)
    unfold modulus at h
    rw [Nat.cast_prod, Real.log_prod (by
      intro p hp
      have := (prime_info.mp (ht hp)).1.pos
      positivity)] at h
    exact h
  calc
    _ ≤ ∑ p ∈ primes K Y, (2*(log p/p) + (if p ∈ T then log p else 0)) := by
      apply sum_le_sum
      intro p h
      have hn := (prime_info.mp h).2.1
      have hp : (8:ℝ) < p := by exact_mod_cast lt_of_le_of_lt hk hn
      have hh := Real.log_natCast_nonneg p
      have h' : (0:ℝ) < p-2 := by linarith
      unfold v
      split
      · have : 0 ≤ log p / p := by positivity
        linarith
      · apply le_of_eq
        field_simp
        ring
    _ ≤ _ := by
      rw [sum_add_distrib,← mul_sum,← sum_filter,filter_mem_eq_inter,inter_eq_right.mpr ht]
      have hs : ∑ p ∈ primes K Y, log p/p ≤ 2*log Y :=
        le_trans (sum_le_sum_of_subset_of_nonneg (sdiff_subset (s := Y.primesLE) (t := K.primesLE))
          (fun p _ _ => div_nonneg (Real.log_natCast_nonneg _) (by positivity)))
          (prime_log_bound Y (by omega))
      linarith

theorem retained {K Y : ℕ} {T : Finset ℕ} (hk : 8 ≤ K) (hy : K ≤ Y)
    (ht : T ⊆ primes K Y) (hm : modulus T ≤ Y) :
    (3/2:ℝ)^T.card * (∏ p ∈ K.primesLE, euler p) * log Y ^ 2 ≤
       2 * total (v T) (primes K Y) Y := by
  let P := primes K Y
  let F := ∏ p ∈ P, (1+v T p)
  have hp : ∀ p ∈ P, 5 ≤ p := by
    intro p h
    have := (prime_info.mp h).2.1
    omega
  have hF : 0 ≤ F := by
    apply prod_nonneg
    intro p h
    have := (v_bounds T (hp p h)).1
    linarith
  have hl : 0 < log Y := Real.log_pos (by exact_mod_cast (show 1 < Y by omega))
  have hv : 10 * log Y * F ≤
      (∑ D ∈ P.powerset, mass (v T) D * log (modulus D)) +
        10 * log Y * total (v T) P Y := by
    have hh : F = ∑ D ∈ P.powerset, mass (v T) D := prod_one_add _
    rw [hh,total,small,sum_filter,mul_sum,mul_sum,← sum_add_distrib]
    apply sum_le_sum
    intro D hd
    have hn : 0 ≤ mass (v T) D := prod_nonneg fun p h =>
      (v_bounds T (hp p (mem_powerset.mp hd h))).1.le
    split
    · exact le_add_of_nonneg_left (mul_nonneg hn (Real.log_natCast_nonneg _))
    · rename_i h
      have hY : 0 < Y := by omega
      have hb := Real.log_le_log (show 0 < (↑(Y^10 : ℕ):ℝ) by positivity)
        (show (↑(Y^10 : ℕ):ℝ) ≤ modulus D by exact_mod_cast (le_of_not_ge h))
      rw [Nat.cast_pow,Real.log_pow] at hb
      norm_num at hb
      linarith only [mul_le_mul_of_nonneg_left hb hn]
  rw [weighted_sum (v T) P (fun p h => ⟨(v_bounds T (hp p h)).1,hp p h⟩)] at hv
  have hh := mul_le_mul_of_nonneg_left (log_cost hk hy ht hm) hF
  refine (euler_full K Y T hk hy ht).trans ?_
  apply le_of_mul_le_mul_left _ hl
  unfold F P at *
  linarith only [hv,hh]
end A239428.Sift

namespace A239428.Sift
open Nat Finset

theorem modulus_pos {U : Finset ℕ} (h : ∀ p ∈ U, p.Prime) :
    0 < modulus U := prod_pos fun p hp => (h p hp).pos

noncomputable def tensor (w : ℕ → ℕ → ℝ) (D : Finset ℕ) (x : ℕ) :=
  ∏ p ∈ D, w p (x%p)

theorem tensor_mod (w : ℕ → ℕ → ℝ) {D U : Finset ℕ} (hs : D ⊆ U) (x : ℕ) :
    tensor w D (x % modulus U) = tensor w D x := by
  apply prod_congr rfl
  intro p hp
  rw [Nat.mod_mod_of_dvd _ (show p ∣ modulus U from dvd_prod_of_mem (fun i => i) (hs hp))]

theorem tensor_total (w : ℕ → ℕ → ℝ) {D : Finset ℕ} (hd : ∀ p ∈ D, p.Prime) :
    ∑ x ∈ range (modulus D), tensor w D x = ∏ p ∈ D, ∑ i ∈ range p, w p i := by
  induction D using Finset.induction with
  | empty => simp [modulus,tensor]
  | @insert p D hp ih =>
    have hh : ∀ q ∈ D, q.Prime := fun q h => hd q (mem_insert_of_mem h)
    have h₁ := hd p (mem_insert_self ..)
    have h₂ := modulus_pos hh
    have hc : p.Coprime (modulus D) := by
      apply coprime_prod_right_iff.mpr
      intro q hq
      exact (coprime_primes h₁ (hh q hq)).mpr (by rintro rfl; contradiction)
    rw [show modulus (insert p D) = p*modulus D from prod_insert hp, prod_insert hp,← ih hh]
    let d := modulus D
    have he : (∑ z ∈ range p ×ˢ range d, w p z.1 * tensor w D z.2) =
        (∑ i ∈ range p, w p i) * ∑ x ∈ range d, tensor w D x := by
      rw [sum_product]
      simp only [← mul_sum, ← sum_mul]
    rw [← he]
    apply sum_bij (fun x _ => (x%p,x%d))
    · exact fun x _ => mem_product.mpr ⟨mem_range.mpr (Nat.mod_lt _ h₁.pos),
        mem_range.mpr (Nat.mod_lt _ h₂)⟩
    · intro x hx y hy he
      have hh' : x ≡ y [MOD p*d] := (modEq_and_modEq_iff_modEq_mul hc).mp
        ⟨congrArg Prod.fst he,congrArg Prod.snd he⟩
      exact hh'.eq_of_lt_of_lt (mem_range.mp hx) (mem_range.mp hy)
    · rintro ⟨a,b⟩ hab
      obtain ⟨ha,hb⟩ := mem_product.mp hab
      let z := Nat.chineseRemainder hc a b
      have ha' : z.val%p=a%p := z.property.1
      have hb' : z.val%d=b%d := z.property.2
      refine ⟨z.val%(p*d),mem_range.mpr (Nat.mod_lt _ (Nat.mul_pos h₁.pos h₂)),?_⟩
      simp only [mod_mod_of_dvd _ (dvd_mul_right p d),mod_mod_of_dvd _ (dvd_mul_left d p),
        ha',hb',Nat.mod_eq_of_lt (mem_range.mp ha),Nat.mod_eq_of_lt (mem_range.mp hb)]
    · intro x _
      change tensor w (insert p D) x = w p (x%p) * tensor w D (x%modulus D)
      rw [tensor_mod w (Subset.refl D),tensor,prod_insert hp]
      rfl

theorem partial_period {d : ℕ} (hd : 0 < d) (f : ℕ → ℝ) (a : ℝ) (ha : 0 ≤ a)
    (hz : ∑ i ∈ range d, f i ≤ d*a) (hs : ∀ i, f (d+i) = f i) (hf : ∀ i, f i ≤ 1) :
    ∀ n : ℕ, ∑ i ∈ range n, f i ≤ n*a+d := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    rcases lt_or_ge n d with hn | hn
    · have h := sum_le_card_nsmul (range n) f 1 (fun i _ => hf i)
      rw [card_range,nsmul_eq_mul,mul_one] at h
      exact h.trans ((show (n:ℝ) ≤ d by exact_mod_cast hn.le).trans
        (le_add_of_nonneg_left (by positivity)))
    · rw [← Nat.add_sub_of_le hn,sum_range_add]
      simp only [hs,Nat.cast_add]
      linarith only [hz,ih (n-d) (by omega)]

structure Tests (T : ℕ → ℝ) (P : Finset ℕ) (w : ℕ → ℕ → ℝ) : Prop where
  prime : ∀ p ∈ P, p.Prime
  pos : ∀ p ∈ P, 0 < T p
  bound : ∀ p ∈ P, ∀ i < p, |w p i| ≤ 1
  zero : ∀ p ∈ P, ∑ i ∈ range p, w p i = 0
  diag : ∀ p ∈ P, ∑ i ∈ range p, w p i ^ 2 ≤ p * T p

variable {T : ℕ → ℝ} {P : Finset ℕ} {w : ℕ → ℕ → ℝ}

theorem diag_mean (h : Tests T P w) {D : Finset ℕ} (hd : D ⊆ P) :
    ∑ x ∈ range (modulus D), tensor w D x * tensor w D x ≤ modulus D * mass T D := by
  have he : ∀ x, tensor w D x * tensor w D x = tensor (fun p i => w p i ^ 2) D x := by
    intro x
    simp only [tensor,sq,prod_mul_distrib]
  simp_rw [he]
  rw [tensor_total _ (fun p hp => h.prime p (hd hp)),mass,modulus,Nat.cast_prod,← prod_mul_distrib]
  exact prod_le_prod (fun _ _ => sum_nonneg (fun _ _ => sq_nonneg _))
    (fun p hp => h.diag p (hd hp))

theorem restrict_eq (w : ℕ → ℕ → ℝ) {D U : Finset ℕ} (hd : D ⊆ U) (x : ℕ) :
    (∏ p ∈ U, if p ∈ D then w p (x%p) else 1) = tensor w D x := by
  rw [← prod_filter,filter_mem_eq_inter,inter_eq_right.mpr hd]
  rfl

theorem off_mean (h : Tests T P w) {D E : Finset ℕ} (hd : D ⊆ P) (he : E ⊆ P)
    (hne : D ≠ E) :
    ∑ x ∈ range (modulus (D ∪ E)), tensor w D x * tensor w E x = 0 := by
  let W := fun p i => (if p ∈ D then w p i else 1) * (if p ∈ E then w p i else 1)
  have hh : ∀ x, tensor w D x * tensor w E x = tensor W (D ∪ E) x := by
    intro x
    unfold tensor W
    rw [prod_mul_distrib, restrict_eq w subset_union_left,restrict_eq w subset_union_right]
    rfl
  simp_rw [hh]
  rw [tensor_total _ (fun p hp => h.prime p (union_subset hd he hp))]
  obtain ⟨p,hp⟩ : ∃ p, ¬(p ∈ D ↔ p ∈ E) := by
    by_contra! hn
    exact hne (Finset.ext hn)
  by_cases hp' : p ∈ D
  · have hn : p ∉ E := by tauto
    exact prod_eq_zero (mem_union_left _ hp') (by simpa [W,hp',hn] using h.zero p (hd hp'))
  · have hn : p ∈ E := by tauto
    exact prod_eq_zero (mem_union_right _ hn) (by simpa [W,hp',hn] using h.zero p (he hn))

theorem tensor_le (h : Tests T P w) {D : Finset ℕ} (hd : D ⊆ P) (x : ℕ) :
    |tensor w D x| ≤ 1 := by
  rw [tensor,Finset.abs_prod]
  exact prod_le_one (fun _ _ => abs_nonneg _) fun p hp =>
    h.bound p (hd hp) _ (Nat.mod_lt _ (h.prime p (hd hp)).pos)

theorem gram (h : Tests T P w) {D E : Finset ℕ} {Y : ℕ}
    (hd : D ∈ small P Y) (he : E ∈ small P Y) (X : ℕ) :
    (∑ x ∈ range X, tensor w D x * tensor w E x) ≤
      (if D = E then X * mass T D else 0) + (Y:ℝ)^20 := by
  have hd' := mem_powerset.mp (mem_filter.mp hd).1
  have he' := mem_powerset.mp (mem_filter.mp he).1
  let U := D ∪ E
  let d := modulus U
  let a := if D = E then mass T D else 0
  have hu : U ⊆ P := union_subset hd' he'
  have hpos := modulus_pos (U := U) (fun p hp => h.prime p (hu hp))
  have ha : 0 ≤ a := by
    unfold a
    split
    · exact prod_nonneg fun p hp => (h.pos p (hd' hp)).le
    · exact le_rfl
  have hm : (∑ x ∈ range d, tensor w D x * tensor w E x) ≤ d*a := by
    unfold a d U
    split
    · rename_i hh
      subst E
      rw [union_idempotent]
      exact diag_mean h hd'
    · rename_i hh
      rw [off_mean h hd' he' hh,mul_zero]
  have ht : ∀ x, tensor w D (d+x) * tensor w E (d+x) = tensor w D x * tensor w E x := by
    intro x
    have aux (A : Finset ℕ) (hA : A ⊆ U) : tensor w A (d+x) = tensor w A x := by
      rw [← tensor_mod w hA (d+x),show (d+x)%modulus U = x%modulus U from Nat.add_mod_left ..,
        tensor_mod w hA]
    rw [aux D subset_union_left,aux E subset_union_right]
  have hx : ∀ x, tensor w D x * tensor w E x ≤ 1 := by
    intro x
    refine (le_abs_self _).trans ?_
    rw [abs_mul]
    exact mul_le_one₀ (tensor_le h hd' _) (abs_nonneg _) (tensor_le h he' _)
  have hb : d ≤ Y^20 := by
    have hh : d * modulus (D ∩ E) = modulus D * modulus E := prod_union_inter ..
    have hp := modulus_pos (U := D ∩ E) (fun p hp => h.prime p (hd' (mem_inter.mp hp).1))
    have hm := Nat.le_mul_of_pos_right d hp
    rw [hh] at hm
    rw [show 20 = 10+10 by rfl,pow_add]
    exact hm.trans (Nat.mul_le_mul (mem_filter.mp hd).2 (mem_filter.mp he).2)
  have hh := partial_period hpos _ a ha hm ht hx X
  rw [show (X:ℝ)*a=(if D = E then X * mass T D else 0) by unfold a; split <;> simp] at hh
  exact hh.trans (add_le_add le_rfl (by exact_mod_cast hb))

theorem small_size {Y : ℕ} (hp : ∀ p ∈ P, p.Prime) : (small P Y).card ≤ Y^10 := by
  rw [← show (Ioc 0 (Y^10)).card = Y^10 by simp]
  apply card_le_card_of_injOn modulus
  · intro D hd
    have hd' := mem_powerset.mp (mem_filter.mp hd).1
    exact mem_Ioc.mpr ⟨modulus_pos (fun p h => hp p (hd' h)),(mem_filter.mp hd).2⟩
  · intro D hd E he hh
    have h₁ := mem_powerset.mp (mem_filter.mp hd).1
    have h₂ := mem_powerset.mp (mem_filter.mp he).1
    have hh' := congrArg Nat.primeFactors hh
    unfold modulus at hh'
    rwa [primeFactors_prod (fun p h => hp p (h₁ h)),primeFactors_prod (fun p h => hp p (h₂ h))] at hh'

theorem second_moment (h : Tests T P w) (Y X : ℕ) :
    (∑ x ∈ range X, (∑ D ∈ small P Y, tensor w D x)^2) ≤
      X*total T P Y + (Y:ℝ)^40 := by
  let A := small P Y
  calc
    _ = ∑ D ∈ A, ∑ E ∈ A, ∑ x ∈ range X, tensor w D x * tensor w E x := by
      simp only [sq,sum_mul,mul_sum]
      rw [sum_comm]
      apply sum_congr rfl
      intro q _
      rw [sum_comm]
      simp only [mul_comm]
      rfl
    _ ≤ ∑ D ∈ A, ∑ E ∈ A, ((if D = E then X * mass T D else 0) + (Y:ℝ)^20) :=
      sum_le_sum fun _ hd => sum_le_sum fun _ he => gram h hd he X
    _ = X*total T P Y + (A.card:ℝ)^2 * (Y:ℝ)^20 := by
      trans ∑ D ∈ A, (X*mass T D + A.card*(Y:ℝ)^20)
      · apply sum_congr rfl
        intro D hd
        simp [sum_add_distrib,hd]
      · rw [sum_add_distrib,← mul_sum,sum_const,nsmul_eq_mul,total]
        unfold A
        ring
    _ ≤ _ := by
      have ht : (A.card:ℝ) ≤ (Y:ℝ)^10 := by exact_mod_cast small_size h.prime
      apply _root_.add_le_add le_rfl
      calc
        _ ≤ ((Y:ℝ)^10)^2 * (Y:ℝ)^20 := by gcongr
        _ = _ := by ring

theorem sieve_bound (h : Tests T P w) {Y X : ℕ} (hy : 1 ≤ Y) (hx : Y^40 ≤ X)
    {A : Finset ℕ} (ha : A ⊆ range X)
    (hs : ∀ x ∈ A, ∀ p ∈ P, w p (x%p) = T p) :
    (A.card:ℝ)*total T P Y ≤ 2*X := by
  let G := total T P Y
  have hg : 1 ≤ G := by
    have hh : ∅ ∈ small P Y := mem_filter.mpr ⟨mem_powerset.mpr (empty_subset _), by rw [modulus,prod_empty]; exact Nat.one_le_pow 10 Y (by omega)⟩
    have h' := single_le_sum (f := mass T) (s := small P Y)
      (fun D hd => prod_nonneg (fun p hp =>
        (h.pos p (mem_powerset.mp (mem_filter.mp hd).1 hp)).le)) hh
    simpa [G,total,mass] using h'
  have ht : (A.card:ℝ)*G^2 ≤ X*G + (Y:ℝ)^40 := calc
    _ = ∑ _x ∈ A, G^2 := by simp
    _ = ∑ x ∈ A, (∑ D ∈ small P Y, tensor w D x)^2 := by
      apply sum_congr rfl
      intro x hx
      have hm : ∀ D ∈ small P Y, tensor w D x = mass T D := by
        intro D hd
        exact prod_congr rfl fun p hp => hs x hx p (mem_powerset.mp (mem_filter.mp hd).1 hp)
      exact congrArg (fun x : ℝ => x^2) (sum_congr rfl hm).symm
    _ ≤ _ := (sum_le_sum_of_subset_of_nonneg ha (fun x _ _ => sq_nonneg _)).trans
      (second_moment h Y X)
  have he : (Y:ℝ)^40 ≤ X := by exact_mod_cast hx
  change A.card*G ≤ 2*(X:ℝ)
  apply le_of_mul_le_mul_left _ (by linarith : 0 < G)
  nlinarith [Nat.cast_nonneg (α := ℝ) X]
end A239428.Sift

namespace A239428.Sift
open Nat hiding log
open Finset Real

def support (A : Finset ℕ) (p : ℕ) := A.image (· % p)
noncomputable def cost (T : ℕ → ℝ) (A : Finset ℕ) (p : ℕ) : ℝ :=
  T p * (support A p).card / ((p:ℝ) - (support A p).card)
noncomputable def test (T : ℕ → ℝ) (A : Finset ℕ) (p i : ℕ) : ℝ :=
  if i ∈ support A p then T p else -cost T A p


theorem cost_aux {T : ℕ → ℝ} {A : Finset ℕ} {p : ℕ} (hv : 0 < T p)
    (hlt : (support A p).card < p)
    (hh : T p * (support A p).card ≤ (p:ℝ) - (support A p).card) :
    (support A p).card < p ∧ 0 ≤ cost T A p ∧ cost T A p ≤ 1 := by
  have he : 0 < (p:ℝ) - (support A p).card := sub_pos.mpr (by exact_mod_cast hlt)
  unfold cost
  exact ⟨hlt,by positivity, (div_le_one he).mpr hh⟩

theorem test_zero {T : ℕ → ℝ} {A : Finset ℕ} {p : ℕ} (hp : (support A p).card < p) :
    (∑ i ∈ range p, test T A p i) = 0 := by
  have hs : support A p ⊆ range p := by
    intro x hx
    obtain ⟨i,_,rfl⟩ := mem_image.mp hx
    exact mem_range.mpr (Nat.mod_lt _ (by omega))
  have hh : ∀ i, test T A p i =
      (if i ∈ support A p then T p + cost T A p else 0) - cost T A p := by
    intro i
    unfold test
    split <;> ring
  simp_rw [hh]
  rw [sum_sub_distrib, ← sum_filter, filter_mem_eq_inter, inter_eq_right.mpr hs,
    sum_const,sum_const,nsmul_eq_mul,nsmul_eq_mul,card_range]
  have hn : (0:ℝ) < p - ((support A p).card:ℝ) := sub_pos.mpr (by exact_mod_cast hp)
  unfold cost
  field_simp
  ring


theorem admissible_aux {T : ℕ → ℝ} {A P : Finset ℕ}
    (hp : ∀ p ∈ P, p.Prime) (hv : ∀ p ∈ P, 0 < T p ∧ T p ≤ 1)
    (ha : ∀ p ∈ P, (support A p).card < p ∧ 0 ≤ cost T A p ∧ cost T A p ≤ 1) :
    Tests T P (test T A) := by
  have hb (p) (h : p ∈ P) (i : ℕ) :
      -1 ≤ test T A p i ∧ test T A p i ≤ T p := by
    obtain ⟨_,hl,hu⟩ := ha p h
    have hv := (hv p h).1
    unfold test
    split <;> constructor <;> linarith
  have hz (p) (h : p ∈ P) := test_zero (T := T) (ha p h).1
  refine ⟨hp,fun p h => (hv p h).1,?_,hz,?_⟩
  · intro p h i _
    exact abs_le.mpr ⟨(hb p h i).1,(hb p h i).2.trans (hv p h).2⟩
  · intro p h
    calc
      _ ≤ ∑ i ∈ range p, ((T p-1)*test T A p i + T p) := by
        apply sum_le_sum
        intro i _
        obtain ⟨hl,hu⟩ := hb p h i
        nlinarith
      _ = _ := by rw [sum_add_distrib,← mul_sum,hz p h,sum_const,card_range,nsmul_eq_mul]; ring

theorem cost_bounds {T A : Finset ℕ} {p : ℕ} (hp : 5 ≤ p)
    (hh : if p ∈ T then 2*(support A p).card ≤ p else (support A p).card + 2 ≤ p) :
    (support A p).card < p ∧ 0 ≤ cost (v T) A p ∧ cost (v T) A p ≤ 1 := by
  have hlt : (support A p).card < p := by split at hh <;> omega
  have he : 0 < (p:ℝ) - (support A p).card := sub_pos.mpr (by exact_mod_cast hlt)
  have hv := (v_bounds T hp).1
  unfold cost
  refine ⟨hlt,by positivity, (div_le_one he).mpr ?_⟩
  unfold v
  split <;> rename_i h
  · rw [if_pos h] at hh
    have h' : (2:ℝ)*(support A p).card ≤ p := by exact_mod_cast hh
    linarith
  · rw [if_neg h] at hh
    have h' : ((support A p).card:ℝ)+2 ≤ p := by exact_mod_cast hh
    have hh₅ : (5:ℝ) ≤ p := by exact_mod_cast hp
    rw [div_mul_eq_mul_div,div_le_iff₀ (by linarith : (0:ℝ) < p-2)]
    nlinarith [Nat.cast_nonneg (α := ℝ) p]

theorem admissible {T A : Finset ℕ} {K Y : ℕ} (hk : 8 ≤ K)
    (ha : ∀ p ∈ primes K Y,
      if p ∈ T then 2*(support A p).card ≤ p else (support A p).card + 2 ≤ p) :
    Tests (v T) (primes K Y) (test (v T) A) := by
  have hp : ∀ p ∈ primes K Y, 5 ≤ p := by
    intro p h
    have := (prime_info.mp h).2.1
    omega
  exact admissible_aux (fun _ h => (prime_info.mp h).1) (fun p h => v_bounds T (hp p h))
    (fun p h => cost_bounds (hp p h) (ha p h))

noncomputable def gain (K : ℕ) (T : Finset ℕ) :=
  (3/2:ℝ)^T.card * ∏ p ∈ K.primesLE, euler p

theorem bound {T A : Finset ℕ} {K Y X : ℕ} (hk : 8 ≤ K) (hy : K ≤ Y)
    (ht : T ⊆ primes K Y) (hm : modulus T ≤ Y) (hx : Y^40 ≤ X)
    (hs : A ⊆ range X)
    (ha : ∀ p ∈ primes K Y,
      if p ∈ T then 2*(support A p).card ≤ p else (support A p).card + 2 ≤ p) :
    A.card * (gain K T * log Y ^ 2) ≤ 4*X := by
  have hb := sieve_bound (admissible hk ha) (by omega : 1 ≤ Y) hx hs (by
    intro x h p _
    exact if_pos (mem_image.mpr ⟨x,h,rfl⟩))
  unfold gain
  linarith only [hb,mul_le_mul_of_nonneg_left (retained hk hy ht hm)
    (Nat.cast_nonneg (α := ℝ) A.card)]
end A239428.Sift

namespace A239428.Sift
open OMA.S_oeis_a239428 A239428.Edge A239428.Short A239428.Residues
open Nat hiding log
open Finset Filter
open Real (log)

theorem no_root {p x : ℕ} (hp : p.Prime) (h₁ : 2 < p) (h₂ : p < x)
    (hx : (2*x-1).Prime) : x%p ≠ (p+1)/2 := by
  intro he
  have ho := hp.eq_two_or_odd
  have ht := Nat.mod_add_div x p
  apply not_prime_of_dvd_of_lt _ hp.two_le (show p < 2*x-1 by omega) hx
  exact ⟨2*(x/p)+1,by rw [mul_add,mul_one,mul_left_comm]; omega⟩

theorem support_two {A : Finset ℕ} {p a b : ℕ}
    (ha : a < p) (hb : b < p) (hne : a ≠ b)
    (h : ∀ x ∈ A, x%p ≠ a ∧ x%p ≠ b) :
    (support A p).card + 2 ≤ p := by
  have he : a ∉ support A p ∧ b ∉ support A p := by
    constructor
    · intro hh
      obtain ⟨x,hx,rfl⟩ := mem_image.mp hh
      exact (h x hx).1 rfl
    · intro hh
      obtain ⟨x,hx,rfl⟩ := mem_image.mp hh
      exact (h x hx).2 rfl
  have hh : insert a (insert b (support A p)) ⊆ range p := by
    intro i hi
    simp only [mem_insert,support,mem_image] at hi
    rcases hi with rfl|rfl|⟨x,_,rfl⟩
    · exact mem_range.mpr ha
    · exact mem_range.mpr hb
    · exact mem_range.mpr (Nat.mod_lt _ (by omega))
  have ht := card_le_card hh
  rw [card_insert_of_notMem (by simp [hne,he.1]),card_insert_of_notMem he.2,card_range] at ht
  exact ht

def gateAt (j : ℕ) (b : Bool) (x : ℕ) : Prop :=
  if b then (2*(x+j)-1).Prime else (x+j).Prime

instance (j : ℕ) (b : Bool) (x : ℕ) : Decidable (gateAt j b x) := by
  unfold gateAt
  infer_instance

theorem two_roots {A : Finset ℕ} {j p : ℕ} {b : Bool}
    (hp : p.Prime) (hj : 0 < j) (hl : 2*j+5 < p)
    (ha : ∀ x ∈ A, p < x ∧ (2*x-1).Prime ∧ gateAt j b x) :
    (support A p).card + 2 ≤ p := by
  cases b
  · apply support_two (a := (p+1)/2) (b := p-j) (by omega) (by omega) (by omega)
    intro x hx
    obtain ⟨ht,h₁,h₂⟩ := ha x hx
    refine ⟨no_root hp (by omega) ht h₁,?_⟩
    intro he
    have hd : p ∣ x+j := by
      rw [Nat.dvd_iff_mod_eq_zero,Nat.add_mod,he,Nat.mod_eq_of_lt (by omega : j < p),
        Nat.sub_add_cancel (by omega),Nat.mod_self]
    exact not_prime_of_dvd_of_lt hd hp.two_le (by omega) h₂
  · apply support_two (a := (p+1)/2) (b := (p+1)/2-j) (by omega) (by omega) (by omega)
    intro x hx
    obtain ⟨ht,h₁,h₂⟩ := ha x hx
    refine ⟨no_root hp (by omega) ht h₁,?_⟩
    intro he
    apply no_root hp (by omega) (by omega : p < x+j) h₂
    rw [Nat.add_mod,he,Nat.mod_eq_of_lt (by omega : j < p),Nat.sub_add_cancel (by omega),
      Nat.mod_eq_of_lt (by omega)]

def enters (N : ℕ) := (good N (2*N)).filter fun x => intervalCount (x-1)+1 = intervalCount x

theorem enter_bound (N : ℕ) :
    primeCounting (intervalCount (2*N)) ≤ primeCounting (intervalCount N) + (enters N).card := by
  rw [← primesLE_card_eq_primeCounting,← primesLE_card_eq_primeCounting]
  apply le_trans (b := ((intervalCount N).primesLE ∪ (enters N).image intervalCount).card)
  · apply card_le_card
    intro p hp
    obtain ⟨hle,hp⟩ := mem_primesLE.mp hp
    rcases le_or_gt p (intervalCount N) with h | h
    · exact mem_union_left _ (mem_primesLE.mpr ⟨h,hp⟩)
    obtain ⟨x,hx,h₁,h₂⟩ := first_in_level (by omega : N ≤ 2*N) h hle
    exact mem_union_right _ (mem_image.mpr ⟨x,mem_filter.mpr
      ⟨mem_filter.mpr ⟨hx,h₁.symm ▸ hp⟩,h₂.trans h₁.symm⟩,h₁⟩)
  · exact (card_union_le ..).trans (Nat.add_le_add_left card_image_le _)

theorem enter_many : ∀ᶠ N : ℕ in atTop, (N:ℝ)/2 ≤ (enters N).card * log N ^ 2 := by
  filter_upwards [level_difference (show 0 < 1 by decide)] with N hh
  simp only [one_mul,show 1+1=2 by rfl] at hh
  have ht : (primeCounting (intervalCount (2*N)) : ℝ) ≤ primeCounting (intervalCount N) +
      ((enters N).card : ℝ) := by exact_mod_cast enter_bound N
  linarith only [hh,mul_le_mul_of_nonneg_right ht (sq_nonneg (log N))]

theorem enter_info {N x : ℕ} (_hN : 1 ≤ N) (hx : x ∈ enters N) :
    N < x ∧ x ≤ 2*N ∧ (intervalCount x).Prime ∧ (2*x-1).Prime := by
  obtain ⟨hx,he⟩ := mem_filter.mp hx
  obtain ⟨hx,hp⟩ := mem_filter.mp hx
  obtain ⟨hl,hu⟩ := mem_Ioc.mp hx
  have h := step_eq (x-1) (by omega)
  rw [Nat.sub_add_cancel (by omega), show 2*(x-1)+1 = 2*x-1 by omega] at h
  refine ⟨hl,hu,hp,?_⟩
  split_ifs at h <;> omega
end A239428.Sift

namespace A239428.Sift
open OMA.S_oeis_a239428 A239428.Edge A239428.Short A239428.Residues
open Nat hiding log
open Finset Filter
open Real (log)

def Bad (q : ℕ) := ∃ r < q, ∃ M : ℕ, ∀ n : ℕ, n%q=r → a n ≤ M

def rich (N L q : ℕ) :=
  (range q).filter fun r => L ≤ (bucket (good N (3*N)) q r).card

theorem thin_cost {q N L : ℕ} (hq : 0 < q) :
    ((good N (3*N)).filter (fun x => x%q ∉ rich N L q)).card ≤ q*L := by
  let R := range q \ rich N L q
  have he : ((good N (3*N)).filter (fun x => x%q ∉ rich N L q)).card =
      ∑ r ∈ R, (bucket (good N (3*N)) q r).card := by
    unfold bucket
    rw [sum_card_fiberwise_eq_card_filter]
    congr 1
    exact filter_congr (fun x _ => by simp [R,Nat.mod_lt x hq])
  rw [he]
  have hl : ∀ r ∈ R, (bucket (good N (3*N)) q r).card ≤ L := by
    intro r hr
    obtain ⟨hr,h'⟩ := mem_sdiff.mp hr
    exact (lt_of_not_ge (fun h => h' (mem_filter.mpr ⟨hr,h⟩))).le
  have hh := sum_le_card_nsmul R (fun r => (bucket (good N (3*N)) q r).card) L hl
  rw [smul_eq_mul] at hh
  exact hh.trans (Nat.mul_le_mul_right _ ((card_le_card sdiff_subset).trans_eq (card_range q)))

theorem half_rich {r q M N L : ℕ} (hr : r < q) (hm : ∀ n : ℕ, n%q=r → a n ≤ M)
    (hs : 12*N*M < L^2) : 2*(rich N L q).card ≤ q := by
  let R := rich N L q
  have h₁ : R ⊆ range q := filter_subset ..
  have h₂ : R.image (back q r) ⊆ range q := by
    intro z hz
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hz
    exact mem_range.mpr (Nat.mod_lt _ (by omega))
  have hinj : Set.InjOn (back q r) R := by
    intro x hx y hy he
    have hh := congrArg (back q r) he
    rwa [back_back hr (mem_range.mp (h₁ hx)),back_back hr (mem_range.mp (h₁ hy))] at hh
  have hd : Disjoint R (R.image (back q r)) := by
    rw [disjoint_left]
    intro y hy hh
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hh
    have hh := bucket_sum (b := N) (u := 3*N) (back_add hr (mem_range.mp (h₁ hx)))
    apply hs.not_ge
    calc
      _ ≤ _ := (show L^2 ≤ (bucket (good N (3*N)) q x).card *
          (bucket (good N (3*N)) q (back q r x)).card by
        rw [sq]; exact Nat.mul_le_mul (mem_filter.mp hx).2 (mem_filter.mp hy).2)
      _ ≤ _ := hh
      _ ≤ ∑ _i ∈ classSums N (3*N) q r, 2*M := by
        apply sum_le_sum
        exact fun n hn => Nat.mul_le_mul_left _ (hm n (mem_filter.mp hn).2)
      _ ≤ _ := by
        rw [sum_const,smul_eq_mul]
        have ht : (classSums N (3*N) q r).card ≤ 6*N := by
          apply (card_filter_le ..).trans
          rw [Nat.card_Ioc]
          omega
        nlinarith
  have hc := card_le_card (union_subset h₁ h₂)
  rw [card_union_of_disjoint hd,Finset.card_image_of_injOn hinj,card_range,← two_mul] at hc
  exact hc

theorem bad_half {q : ℕ} (h : Bad q) :
    ∀ᶠ Y : ℕ in atTop, 2*(rich (Y^50) (Y^30) q).card ≤ q := by
  obtain ⟨r,hr,M,hM⟩ := h
  filter_upwards [eventually_gt_atTop (12*M)] with Y hY
  apply half_rich hr hM
  have h₀ : 0 < Y := by omega
  have ht : 12*M < Y^10 := hY.trans_le (Nat.le_self_pow (by decide) Y)
  calc
    _ = Y^50*(12*M) := by ring
    _ < Y^50*Y^10 := Nat.mul_lt_mul_of_pos_left ht (by positivity)
    _ = _ := by ring

def removed (N L : ℕ) (U : Finset ℕ) :=
  U.biUnion fun q => (good N (3*N)).filter (fun x => x%q ∉ rich N L q)

def clean (N L q : ℕ) (U : Finset ℕ) :=
  (enters N).filter fun x => ∀ j ∈ range (q+1), x+j ∉ removed N L U

theorem removed_bound {U : Finset ℕ} (N L : ℕ) (hu : ∀ q ∈ U, 0 < q) :
    (removed N L U).card ≤ (∑ q ∈ U, q)*L := by
  rw [sum_mul]
  exact card_biUnion_le.trans (sum_le_sum fun q h => thin_cost (hu q h))

theorem clean_bound {U : Finset ℕ} (N L q : ℕ) (hu : ∀ p ∈ U, 0 < p) :
    (enters N).card ≤ (clean N L q U).card + (q+1)*(∑ p ∈ U, p)*L := by
  let D := (range (q+1)).biUnion fun j => (removed N L U).image (· - j)
  have hs : enters N ⊆ clean N L q U ∪ D := by
    intro x hx
    by_cases hh : ∀ j ∈ range (q+1), x+j ∉ removed N L U
    · exact mem_union_left _ (mem_filter.mpr ⟨hx,hh⟩)
    push Not at hh
    obtain ⟨i,hi,he⟩ := hh
    exact mem_union_right _ (mem_biUnion.mpr ⟨i,hi,mem_image.mpr ⟨x+i,he,by omega⟩⟩)
  apply ((card_le_card hs).trans (card_union_le ..)).trans
  apply Nat.add_le_add_left
  apply card_biUnion_le.trans
  apply le_trans (b := ∑ _i ∈ range (q+1), (∑ p ∈ U, p)*L)
  · apply sum_le_sum
    intro i _
    exact card_image_le.trans (removed_bound N L hu)
  · rw [sum_const,smul_eq_mul,card_range,mul_assoc]

theorem in_rich {N L q p x j : ℕ} {U : Finset ℕ} (hx : x ∈ clean N L q U)
    (hp : p ∈ U) (hj : j ≤ q) (hg : x+j ∈ good N (3*N)) :
    (x+j)%p ∈ rich N L p := by
  by_contra hn
  exact (mem_filter.mp hx).2 j (mem_range.mpr (by omega))
    (mem_biUnion.mpr ⟨p,hp,mem_filter.mpr ⟨hg,hn⟩⟩)

theorem gate_exists {N L q x : ℕ} {U : Finset ℕ}
    (hN : q ≤ N) (hq : q ∈ U) (hq' : 0 < q)
    (hr : 2*(rich N L q).card ≤ q) (hx : x ∈ clean N L q U) :
    ∃ j ∈ Icc 1 q, ∃ b : Bool, gateAt j b x := by
  obtain ⟨hl,hu,hp,_⟩ := enter_info (by omega) (mem_filter.mp hx).1
  by_contra! h
  have he : ∀ j ≤ q, intervalCount (x+j) = intervalCount x := by
    intro j hj
    induction j with
    | zero => rfl
    | succ j ih =>
      have ha : ¬ (x+(j+1)).Prime := h _ (mem_Icc.mpr ⟨by omega,hj⟩) false
      have hb : ¬ (2*(x+(j+1))-1).Prime := h _ (mem_Icc.mpr ⟨by omega,hj⟩) true
      have hh := step_eq (x+j) (by omega)
      rw [show 2*(x+j)+1=2*(x+(j+1))-1 by omega,add_assoc,if_neg ha,if_neg hb] at hh
      exact hh.trans (ih (by omega))
  have hc : (range q).card ≤ (rich N L q).card := by
    apply card_le_card_of_injOn (fun j => (x+j)%q)
    · intro j hj
      have hh := mem_range.mp hj
      apply in_rich hx hq hh.le
      exact mem_filter.mpr ⟨mem_Ioc.mpr ⟨by omega,by omega⟩,(he _ hh.le).symm ▸ hp⟩
    · intro i hi j hj he
      exact (Nat.ModEq.add_left_cancel' x (show x+i ≡ x+j [MOD q] from he)).eq_of_lt_of_lt
        (mem_range.mp hi) (mem_range.mp hj)
  rw [card_range] at hc
  omega
end A239428.Sift

namespace A239428.Sift
open OMA.S_oeis_a239428 A239428.Edge A239428.Short A239428.Residues
open Nat hiding log
open Finset Filter
open Real (log)

def piece (N L q : ℕ) (U : Finset ℕ) (z : ℕ × Bool) :=
  (clean N L q U).filter (gateAt z.1 z.2)

theorem piece_bound {Y K N L q : ℕ} {T U : Finset ℕ} {z : ℕ × Bool}
    (hq : 0 < q) (hk : K = 2*q+8) (hy : K ≤ Y)
    (ht : T ⊆ primes K Y) (hm : modulus T ≤ Y) (hn : Y^40 ≤ N)
    (hu : T ⊆ U) (hhalf : ∀ p ∈ U, 2*(rich N L p).card ≤ p)
    (hz : z ∈ Icc 1 q ×ˢ (univ : Finset Bool)) :
    (piece N L q U z).card * (gain K T * log Y ^ 2) ≤ 12*N := by
  have h₁ : Y ≤ N := (Nat.le_self_pow (by decide : 40 ≠ 0) Y).trans hn
  have hz' := mem_Icc.mp (mem_product.mp hz).1
  have hs : piece N L q U z ⊆ range (3*N) := by
    intro x hx
    have hx' := enter_info (by omega : 1 ≤ N) (mem_filter.mp (mem_filter.mp hx).1).1
    exact mem_range.mpr (by omega)
  have ha : ∀ p ∈ primes K Y, if p ∈ T then 2*(support (piece N L q U z) p).card ≤ p
      else (support (piece N L q U z) p).card + 2 ≤ p := by
    intro p hp
    obtain ⟨hpr,hpl,hpu⟩ := prime_info.mp hp
    split
    · rename_i h
      apply le_trans _ (hhalf p (hu h))
      apply Nat.mul_le_mul_left
      apply card_le_card
      intro r hr
      obtain ⟨x,hx,rfl⟩ := mem_image.mp hr
      have hh : x ∈ clean N L q U := (mem_filter.mp hx).1
      obtain ⟨hl,hr,hg,_⟩ := enter_info (by omega) (mem_filter.mp hh).1
      exact in_rich hh (hu h) (Nat.zero_le q) (mem_filter.mpr ⟨mem_Ioc.mpr
        ⟨by omega,by omega⟩,hg⟩)
    · apply two_roots (j := z.1) (b := z.2) hpr (by omega) (by omega)
      intro x hx
      obtain ⟨hh,hg⟩ := mem_filter.mp hx
      obtain ⟨hl,hr,hg',hp'⟩ := enter_info (by omega) (mem_filter.mp hh).1
      exact ⟨by omega,hp',hg⟩
  have hh := bound (by omega : 8 ≤ K) hy ht hm (by omega : Y^40 ≤ 3*N) hs ha
  push_cast at hh
  linarith

theorem clean_upper {Y K N L q : ℕ} {T U : Finset ℕ}
    (hq : 0 < q) (hk : K = 2*q+8) (hy : K ≤ Y)
    (ht : T ⊆ primes K Y) (hm : modulus T ≤ Y) (hn : Y^40 ≤ N)
    (hu : T ⊆ U) (hqu : q ∈ U) (hhalf : ∀ p ∈ U, 2*(rich N L p).card ≤ p) :
    (clean N L q U).card * (gain K T * log Y ^ 2) ≤ 24*q*N := by
  let J := Icc 1 q ×ˢ (univ : Finset Bool)
  have h₁ : Y ≤ N := (Nat.le_self_pow (by decide : 40 ≠ 0) Y).trans hn
  have hs : clean N L q U ⊆ J.biUnion (piece N L q U) := by
    intro x hx
    obtain ⟨j,hj,b,hb⟩ := gate_exists (by omega) hqu hq (hhalf q hqu) hx
    exact mem_biUnion.mpr ⟨(j,b),mem_product.mpr ⟨hj,mem_univ _⟩,mem_filter.mpr ⟨hx,hb⟩⟩
  have hc : (clean N L q U).card ≤ ∑ z ∈ J, (piece N L q U z).card :=
    (card_le_card hs).trans card_biUnion_le
  have hg : 0 ≤ gain K T := mul_nonneg (by positivity)
    (prod_nonneg fun p hp => (euler_pos (mem_primesLE.mp hp).2).le)
  calc
    _ ≤ (∑ z ∈ J, ((piece N L q U z).card:ℝ)) * (gain K T * log Y ^ 2) :=
      mul_le_mul_of_nonneg_right (by exact_mod_cast hc) (by positivity)
    _ ≤ ∑ _z ∈ J, (12:ℝ)*N := by
      rw [sum_mul]
      exact sum_le_sum fun z hz => piece_bound hq hk hy ht hm hn hu hhalf hz
    _ = _ := by
      have hj : J.card = q*2 := by simp [J, Nat.card_Icc]
      rw [sum_const,nsmul_eq_mul,hj]
      push_cast
      ring
end A239428.Sift

namespace A239428.Sift
open OMA.S_oeis_a239428 A239428.Edge A239428.Short A239428.Residues
open Nat hiding log
open Finset Filter
open Real (log)

theorem clean_lower (q : ℕ) {U : Finset ℕ} (hu : ∀ p ∈ U, 0 < p) :
    ∀ᶠ Y : ℕ in atTop, (Y:ℝ)^50 ≤
      10000 * (clean (Y^50) (Y^30) q U).card * log Y ^ 2 := by
  let R := (q+1)*(∑ p ∈ U, p)
  have he := (tendsto_pow_atTop (by decide : 50 ≠ 0)).eventually enter_many
  filter_upwards [he, eventually_ge_atTop (10000*R), eventually_gt_atTop 1] with Y hy hr hY
  rw [Nat.cast_pow, Real.log_pow] at hy
  norm_num at hy
  have hb : ((enters (Y^50)).card:ℝ) ≤ (clean (Y^50) (Y^30) q U).card +
      (R:ℝ)*Y^30 := by exact_mod_cast clean_bound (Y^50) (Y^30) q hu
  have hs : (10000:ℝ)*R ≤ (Y:ℝ)^18 := by
    exact_mod_cast hr.trans (Nat.le_self_pow (by decide : 18 ≠ 0) Y)
  have hl : log Y ^ 2 ≤ (Y:ℝ)^2 :=
    pow_le_pow_left₀ (Real.log_natCast_nonneg Y) (Real.log_le_self (by positivity)) _
  have hd : (10000:ℝ)*R*Y^30 * log Y ^ 2 ≤ (Y:ℝ)^50 := calc
    _ ≤ ((Y:ℝ)^18 * Y^30) * Y^2 := by gcongr
    _ = _ := by ring
  linarith only [hd,hy,mul_le_mul_of_nonneg_right hb (sq_nonneg (log Y))]

theorem gain_cap {q K : ℕ} {T : Finset ℕ} (hq : 0 < q) (hq' : Bad q)
    (hk : K = 2*q+8) (ht : ∀ p ∈ T, p.Prime ∧ K < p ∧ Bad p) :
    gain K T ≤ 240000*q := by
  let U := insert q T
  have hu : ∀ p ∈ U, 0 < p ∧ Bad p := by
    intro p hp
    rcases mem_insert.mp hp with rfl|hp
    · exact ⟨hq,hq'⟩
    · exact ⟨(ht _ hp).1.pos,(ht _ hp).2.2⟩
  have hh : ∀ᶠ Y : ℕ in atTop, ∀ p ∈ U, 2*(rich (Y^50) (Y^30) p).card ≤ p :=
    (eventually_all_finset U).mpr (fun p hp => bad_half (hu p hp).2)
  have hp : ∀ᶠ Y : ℕ in atTop, ∀ p ∈ T, p ≤ Y :=
    (eventually_all_finset T).mpr (fun p _ => eventually_ge_atTop p)
  obtain ⟨Y,⟨⟨⟨⟨h₁,h₂⟩,h₃⟩,h₄⟩,h₅⟩⟩ := ((((hh.and hp).and
    (eventually_ge_atTop K)).and (eventually_ge_atTop (modulus T))).and
    (clean_lower q (fun p h => (hu p h).1))).exists
  have hsn : T ⊆ primes K Y :=
    fun p h => prime_info.mpr ⟨(ht _ h).1,(ht _ h).2.1,h₂ p h⟩
  have hY : 0 < Y := by omega
  have hc := clean_upper hq hk h₃ hsn h₄
    (Nat.pow_le_pow_right hY (by decide : 40 ≤ 50)) (subset_insert ..)
    (show q ∈ U by simp [U]) h₁
  rw [Nat.cast_pow] at hc
  have hg : 0 ≤ gain K T := mul_nonneg (by positivity)
    (prod_nonneg fun p hp => (euler_pos (mem_primesLE.mp hp).2).le)
  apply le_of_mul_le_mul_left _ (by positivity : (0:ℝ) < (Y:ℝ)^50)
  linarith only [hc,mul_le_mul_of_nonneg_right h₅ hg]

theorem finite_bad_primes : {q : ℕ | q.Prime ∧ Bad q}.Finite := by
  by_contra h
  have hi : {q : ℕ | q.Prime ∧ Bad q}.Infinite := h
  obtain ⟨q,hq⟩ := hi.nonempty
  let K := 2*q+8
  have he : 0 < ∏ p ∈ K.primesLE, euler p :=
    prod_pos (fun p hp => euler_pos (mem_primesLE.mp hp).2)
  obtain ⟨k,hk⟩ := pow_unbounded_of_one_lt (240000*q / (∏ p ∈ K.primesLE, euler p))
    (show (1:ℝ) < 3/2 by norm_num)
  obtain ⟨T,hT,ht⟩ := (hi.sdiff (Set.finite_Iic K)).exists_subset_card_eq k
  have hu : ∀ p ∈ T, p.Prime ∧ K < p ∧ Bad p := by
    intro p hp
    obtain ⟨⟨ha,hb⟩,hc⟩ := hT hp
    exact ⟨ha,lt_of_not_ge hc,hb⟩
  have hh := gain_cap hq.1.pos hq.2 rfl hu
  change (3/2:ℝ)^T.card * (∏ p ∈ K.primesLE, euler p) ≤ 240000*q at hh
  rw [ht] at hh
  exact ((div_lt_iff₀ he).mp hk).not_ge hh

theorem prime_progressions :
    ∀ᶠ q : ℕ in atTop, q.Prime → ∀ r < q, ∀ M : ℕ, ∃ n, n%q=r ∧ M < a n := by
  obtain ⟨B,hB⟩ := finite_bad_primes.bddAbove
  filter_upwards [eventually_gt_atTop B] with q hq
  intro hp r hr M
  by_contra! hh
  exact hq.not_ge (hB (show q ∈ {q : ℕ | q.Prime ∧ Bad q} from ⟨hp,r,hr,M,hh⟩))
end A239428.Sift

namespace A239428.Sift
open Nat hiding log
open Finset Filter
open Real (log)

noncomputable def v4 (p : ℕ) : ℝ := 4/((p:ℝ)-4)

theorem v4_bounds {p : ℕ} (hp : 9 ≤ p) :
    0 < v4 p ∧ v4 p ≤ 1 := by
  have h : (9:ℝ) ≤ p := by exact_mod_cast hp
  unfold v4
  exact ⟨div_pos (by norm_num) (by linarith),
    (div_le_one (by linarith : (0:ℝ) < p-4)).mpr (by linarith)⟩

theorem euler4 {p : ℕ} (hp : 9 ≤ p) : 1 ≤ (1+v4 p)*euler p^2 := by
  have h : (9:ℝ) ≤ p := by exact_mod_cast hp
  have h' : (0:ℝ) < p-4 := by linarith
  unfold v4 euler
  field_simp
  linarith only [mul_nonneg (show (0:ℝ) ≤ p by positivity) (add_nonneg (sq_nonneg (2*(p:ℝ)-1)) (show 0 ≤ 2*(p:ℝ)^2 by positivity))]

theorem euler_drop {B : Finset ℕ} (hp : ∀ p ∈ B, p.Prime) :
    1 - ∑ p ∈ B, 4/(p:ℝ) ≤ ∏ p ∈ B, euler p^2 := by
  induction B using Finset.induction with
  | empty => simp
  | @insert a B ha ih =>
    have ht : ∀ p ∈ B, p.Prime := fun p h => hp _ (mem_insert_of_mem h)
    have he : (∏ p ∈ B, euler p^2) ≤ 1 := by
      apply prod_le_one (fun _ _ => sq_nonneg _)
      intro p h
      have hh : (1:ℝ) ≤ p := by exact_mod_cast (ht p h).one_lt.le
      unfold euler
      exact pow_le_one₀ (sq_nonneg _) (pow_le_one₀ (sub_nonneg.mpr (inv_le_one_of_one_le₀ hh))
        (sub_le_self _ (by positivity)))
    have h₁ := (hp a (mem_insert_self ..)).one_lt
    have h₂ : (0:ℝ) < a := by positivity
    have h₃ : 1-4/(a:ℝ) ≤ euler a^2 := by
      unfold euler
      field_simp
      nlinarith [sq_nonneg (2*(a:ℝ)-1),sq_nonneg (a:ℝ)]
    rw [prod_insert ha,sum_insert ha]
    nlinarith only [ih ht,mul_le_mul_of_nonneg_left he (show (0:ℝ) ≤ 4/a by positivity),
      mul_le_mul_of_nonneg_right h₃ (prod_nonneg (s := B) (fun p _ => sq_nonneg (euler p)))]

noncomputable def factor (K : ℕ) := ∏ p ∈ K.primesLE, euler p
theorem factor_pos (K : ℕ) : 0 < factor K :=
  prod_pos fun _ h => euler_pos (mem_primesLE.mp h).2

theorem euler_good {K Y : ℕ} {P : Finset ℕ} (hk : 8 ≤ K) (hy : K ≤ Y)
    (hs : P ⊆ primes K Y) (hb : (∑ p ∈ primes K Y \ P, 4/(p:ℝ)) ≤ 1/2) :
    (factor K)^2 * log Y ^ 4 ≤ 2 * ∏ p ∈ P, (1+v4 p) := by
  have hp (p) (h : p ∈ P) : 9 ≤ p := by
    have := (prime_info.mp (hs h)).2.1
    omega
  have h₀ : 0 ≤ ∏ p ∈ P, (1+v4 p) := prod_nonneg fun p h =>
    add_nonneg zero_le_one (v4_bounds (hp p h)).1.le
  have h₁ : 1 ≤ (∏ p ∈ P, (1+v4 p)) * ∏ p ∈ P, euler p^2 := by
    rw [← prod_mul_distrib]
    exact one_le_prod fun p h => euler4 (hp p h)
  have h₂ : (1/2:ℝ) ≤ ∏ p ∈ primes K Y \ P, euler p^2 := by
    refine le_trans ?_ (euler_drop (fun p h => (prime_info.mp (mem_sdiff.mp h).1).1))
    linarith
  have h₃ := mul_le_mul h₂ h₁ zero_le_one (prod_nonneg fun p _ => sq_nonneg (euler p))
  rw [← mul_assoc, mul_right_comm, prod_sdiff hs] at h₃
  have ht : K.primesLE ⊆ Y.primesLE := fun p h =>
    mem_primesLE.mpr ⟨(mem_primesLE.mp h).1.trans hy,(mem_primesLE.mp h).2⟩
  have he := product_bound Y (by omega)
  have hf := factor_pos K
  have hv : 0 ≤ ∏ p ∈ Y.primesLE, euler p :=
    prod_nonneg fun p h => (euler_pos (mem_primesLE.mp h).2).le
  have h₄ := pow_le_pow_left₀ (mul_nonneg (sq_nonneg (log Y)) hv) he 2
  rw [← prod_sdiff ht,mul_pow,mul_pow] at h₄
  rw [prod_pow] at h₃
  unfold primes at h₃
  unfold factor at *
  linarith only [mul_le_mul_of_nonneg_left h₄ h₀,
    mul_le_mul_of_nonneg_right h₃ (mul_nonneg (sq_nonneg (∏ p ∈ K.primesLE, euler p))
      (show 0 ≤ log Y ^ 4 by positivity))]

theorem retained4 {K Y : ℕ} {P : Finset ℕ} (hk : 8 ≤ K) (hy : K ≤ Y)
    (hs : P ⊆ primes K Y) (hb : (∑ p ∈ primes K Y \ P, 4/(p:ℝ)) ≤ 1/2) :
    (factor K)^2 * log Y ^ 4 ≤ 4 * total v4 P (Y^2) := by
  let F := ∏ p ∈ P, (1+v4 p)
  have hp (p) (h : p ∈ P) : 9 ≤ p := by
    have := (prime_info.mp (hs h)).2.1
    omega
  have hF : 0 ≤ F := prod_nonneg fun p h => add_nonneg zero_le_one (v4_bounds (hp p h)).1.le
  have hl : 0 < log Y := Real.log_pos (by exact_mod_cast (show 1 < Y by omega))
  have hv : 20 * log Y * F ≤
      (∑ D ∈ P.powerset, mass v4 D * log (modulus D)) +
        20 * log Y * total v4 P (Y^2) := by
    have hh : F = ∑ D ∈ P.powerset, mass v4 D := prod_one_add _
    rw [hh,total,small,sum_filter,mul_sum,mul_sum,← sum_add_distrib]
    apply sum_le_sum
    intro D hd
    have hn : 0 ≤ mass v4 D := prod_nonneg fun p h =>
      (v4_bounds (hp p (mem_powerset.mp hd h))).1.le
    split
    · exact le_add_of_nonneg_left (mul_nonneg hn (Real.log_natCast_nonneg _))
    · rename_i h
      have hY : 0 < Y := by omega
      have hb := Real.log_le_log (show 0 < (↑((Y^2)^10 : ℕ):ℝ) by positivity)
        (show (↑((Y^2)^10 : ℕ):ℝ) ≤ modulus D by exact_mod_cast (le_of_not_ge h))
      rw [Nat.cast_pow,Nat.cast_pow,Real.log_pow,Real.log_pow] at hb
      norm_num at hb
      linarith only [mul_le_mul_of_nonneg_left hb hn]
  rw [weighted_sum v4 P (fun p h => ⟨(v4_bounds (hp p h)).1,by have := hp p h;omega⟩)] at hv
  have hc : (∑ p ∈ P, (v4 p / (1+v4 p)) * log p) ≤ 10*log Y := by
    calc
      _ = ∑ p ∈ P, 4*(log p/p) := by
        apply sum_congr rfl
        intro p h
        have ha : (9:ℝ) ≤ p := by exact_mod_cast hp p h
        have h' : (0:ℝ) < p-4 := by linarith
        unfold v4
        field_simp
        ring
      _ ≤ _ := by
        rw [← mul_sum]
        have ht : ∑ p ∈ P, log p/p ≤ 2*log Y :=
          le_trans (sum_le_sum_of_subset_of_nonneg (hs.trans sdiff_subset)
            (fun p _ _ => div_nonneg (Real.log_natCast_nonneg _) (by positivity)))
            (prime_log_bound Y (by omega))
        linarith
  refine (euler_good hk hy hs hb).trans ?_
  apply le_of_mul_le_mul_left _ hl
  have hh := mul_le_mul_of_nonneg_left hc hF
  unfold F at *
  linarith only [hv,hh]

theorem sieve4 {K Y X : ℕ} {P A : Finset ℕ} (hk : 8 ≤ K) (hy : K ≤ Y)
    (hs : P ⊆ primes K Y) (hb : (∑ p ∈ primes K Y \ P, 4/(p:ℝ)) ≤ 1/2)
    (hx : Y^80 ≤ X) (hA : A ⊆ range X)
    (ha : ∀ p ∈ P, (support A p).card + 4 ≤ p) :
    A.card * ((factor K)^2 * log Y ^ 4) ≤ 8*X := by
  have hp (p) (h : p ∈ P) : 9 ≤ p := by
    have := (prime_info.mp (hs h)).2.1
    omega
  have ht : Tests v4 P (test v4 A) := by
    apply admissible_aux (fun _ h => (prime_info.mp (hs h)).1) (fun _ h => v4_bounds (hp _ h))
    intro p h
    apply cost_aux (v4_bounds (hp p h)).1 (by have := ha p h;omega)
    have hl : (9:ℝ) ≤ p := by exact_mod_cast hp p h
    have hu : ((support A p).card:ℝ)+4 ≤ p := by exact_mod_cast ha p h
    rw [v4, div_mul_eq_mul_div,div_le_iff₀ (by linarith : (0:ℝ) < p-4)]
    nlinarith
  have hd := sieve_bound ht (Y := Y^2) (Nat.one_le_pow 2 Y (by omega))
    (by rwa [← pow_mul]) hA (by intro x h p _;exact if_pos (mem_image.mpr ⟨x,h,rfl⟩))
  linarith only [hd,mul_le_mul_of_nonneg_left (retained4 hk hy hs hb)
    (Nat.cast_nonneg (α := ℝ) A.card)]
end A239428.Sift

namespace A239428.Sift
open OMA.S_oeis_a239428 A239428.Residues
open Nat hiding log
open Finset Filter
open Real (log)

theorem support_sub {A B : Finset ℕ} (h : A ⊆ B) (p : ℕ) :
    support A p ⊆ support B p := image_mono _ h

theorem divide_support {A D : Finset ℕ} {p r q : ℕ} (hc : q.Coprime p)
    (h : ∀ x ∈ D, r+p*x ∈ A) : (support D q).card ≤ (support A q).card := by
  apply card_le_card_of_injOn (fun y => (r+p*y)%q)
  · intro y hy
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hy
    refine mem_image.mpr ⟨r+p*x,h x hx,?_⟩
    dsimp
    rw [Nat.add_mod r (p*(x%q)),Nat.mul_mod_mod,Nat.add_mod r (p*x)]
  · intro x hx y hy he
    have ht := Nat.ModEq.cancel_left_of_coprime hc
      (Nat.ModEq.add_left_cancel' r (show r+p*x ≡ r+p*y [MOD q] from he))
    obtain ⟨i,_,rfl⟩ := mem_image.mp hx
    obtain ⟨j,_,rfl⟩ := mem_image.mp hy
    exact Nat.mod_mod i q ▸ (show (i%q)%q = (j%q)%q from ht).trans (Nat.mod_mod j q)

theorem sieve2 {Y K X : ℕ} {D : Finset ℕ} (hk : 8 ≤ K) (hy : K ≤ Y)
    (hx : Y^40 ≤ X) (hd : D ⊆ range X)
    (hs : ∀ q ∈ primes K Y, (support D q).card+2 ≤ q) :
    D.card*(factor K*log Y^2) ≤ 4*X := by
  simpa [gain,factor] using bound hk hy (empty_subset (primes K Y))
    (by simp [modulus];omega) hx hd (by simpa using hs)

theorem two_parts {Y K X p : ℕ} {D : Finset ℕ} (hk : 8 ≤ K) (hy : K ≤ Y)
    (hx : Y^40 ≤ X) (hp : p ∈ primes K Y) (hd : D ⊆ range X)
    (hs : ∀ q ∈ primes K Y, q ≠ p → (support D q).card+2 ≤ q) :
    D.card*(factor K*log Y^2) ≤ 8*X := by
  let C := D.filter fun x => x%p < 2
  let B := D.filter fun x => ¬ x%p < 2
  have h₁ : C ⊆ D := filter_subset ..
  have h₂ : B ⊆ D := filter_subset ..
  have ht : ∀ S ⊆ D, (support S p).card+2 ≤ p →
      S.card*(factor K*log Y^2) ≤ 4*X := by
    intro S hS h'
    apply sieve2 hk hy hx (hS.trans hd)
    intro q hq
    rcases eq_or_ne q p with rfl | h
    · exact h'
    · exact le_trans (Nat.add_le_add_right (card_le_card (support_sub hS q)) _) (hs q hq h)
  have hl := (prime_info.mp hp).2.1
  have hc := ht C h₁ (by
    have hh : support C p ⊆ range 2 := by
      intro z hz
      obtain ⟨x,hx,rfl⟩ := mem_image.mp hz
      exact mem_range.mpr (mem_filter.mp hx).2
    have := card_le_card hh
    rw [card_range] at this
    omega)
  have hb := ht B h₂ (support_two (a := 0) (b := 1) (by omega) (by omega) (by omega)
    (by intro x hx; have h : ¬ x%p < 2 := (mem_filter.mp hx).2; omega))
  have he : C.card+B.card = D.card := card_filter_add_card_filter_not ..
  rw [← he,Nat.cast_add]
  linarith

theorem spread {Y K N p : ℕ} {A : Finset ℕ} (hk : 8 ≤ K) (hy : K ≤ Y)
    (hn : Y^80 ≤ N) (hp : p ∈ primes K Y) (ha : A ⊆ range (3*N))
    (hs : ∀ q ∈ primes K Y, (support A q).card+2 ≤ q) (r : ℕ) :
    (bucket A p r).card*(factor K*log Y^2) ≤ 32*(N:ℝ)/p := by
  let D := (bucket A p r).image (· / p)
  obtain ⟨hpr,hpl,hpu⟩ := prime_info.mp hp
  have hY : 0 < Y := by omega
  have hpn : p ≤ N := hpu.trans ((Nat.le_self_pow (by decide : 80 ≠ 0) Y).trans hn)
  have he : ∀ x ∈ D, r+p*x ∈ A := by
    intro x hx
    obtain ⟨z,hz,rfl⟩ := mem_image.mp hx
    obtain ⟨hz,h'⟩ := mem_filter.mp hz
    rw [← h',Nat.mod_add_div]
    exact hz
  have hcard : D.card = (bucket A p r).card := by
    apply Finset.card_image_of_injOn
    intro x hx y hy hh
    have h₁ : x%p = r := (mem_filter.mp hx).2
    have h₂ : y%p = r := (mem_filter.mp hy).2
    change x/p=y/p at hh
    exact (Nat.mod_add_div x p).symm.trans (by rw [hh,h₁,← h₂,Nat.mod_add_div])
  have hd : D ⊆ range (3*N/p+1) := by
    intro x hx
    obtain ⟨z,hz,rfl⟩ := mem_image.mp hx
    exact mem_range.mpr (Nat.lt_succ_of_le (Nat.div_le_div_right
      (mem_range.mp (ha (mem_filter.mp hz).1)).le))
  have hx : Y^40 ≤ 3*N/p+1 := by
    apply le_trans _ (Nat.le_succ _)
    rw [Nat.le_div_iff_mul_le hpr.pos]
    exact (Nat.mul_le_mul_left _ hpu).trans ((show Y^40*Y ≤ Y^80 by
      rw [← pow_succ]; exact Nat.pow_le_pow_right hY (by decide)).trans (by omega))
  have hh := two_parts hk hy hx hp hd (by
    intro q hq he'
    have hc := (coprime_primes (prime_info.mp hq).1 hpr).mpr he'
    exact (Nat.add_le_add_right (divide_support hc he) 2).trans (hs q hq))
  rw [← hcard]
  apply hh.trans
  rw [le_div_iff₀ (by exact_mod_cast hpr.pos : (0:ℝ) < p)]
  exact_mod_cast (show 8*(3*N/p+1)*p ≤ 32*N by
    linarith only [hpn,Nat.div_mul_le_self (3*N) p])
end A239428.Sift

namespace A239428.Sift
open OMA.S_oeis_a239428 A239428.Residues
open Nat hiding log
open Finset Filter
open Real (log)

def collide (R : ℕ → Finset ℕ) (p : ℕ) :=
  (R p ×ˢ R p).image (fun z => (z.1+z.2)%p)

def lefts (A : Finset ℕ) (n : ℕ) :=
  A.filter fun x => x ≤ n ∧ n-x ∈ A

def Avoid (A : Finset ℕ) (R : ℕ → Finset ℕ) (p : ℕ) : Prop :=
  (R p).card = 2 ∧ R p ⊆ range p \ support A p

theorem choose_avoid {A P : Finset ℕ} (h : ∀ p ∈ P, (support A p).card+2 ≤ p) :
    ∃ R, ∀ p ∈ P, Avoid A R p := by
  have hh : ∀ p, ∃ D : Finset ℕ, p ∈ P → D.card=2 ∧ D ⊆ range p \ support A p := by
    intro p
    by_cases hp : p ∈ P
    · have hs : support A p ⊆ range p := by
        intro x hx
        obtain ⟨x,_,rfl⟩ := mem_image.mp hx
        exact mem_range.mpr (Nat.mod_lt _ (by have := h p hp; omega))
      obtain ⟨s,hs',he⟩ := Finset.exists_subset_card_eq
        (show 2 ≤ (range p \ support A p).card by
          rw [card_sdiff_of_subset hs,card_range]; have := h p hp;omega)
      exact ⟨s,fun _ => ⟨he,hs'⟩⟩
    · exact ⟨∅,by tauto⟩
  choose R hR using hh
  exact ⟨R,hR⟩

theorem four_roots {A : Finset ℕ} {R : ℕ → Finset ℕ} {p n : ℕ}
    (hp : 0 < p) (ha : Avoid A R p) (hn : n%p ∉ collide R p) :
    (support (lefts A n) p).card+4 ≤ p := by
  let r := n%p
  have hr := Nat.mod_lt n hp
  let D := (R p).image (back p r)
  have h₁ : R p ⊆ range p := ha.2.trans sdiff_subset
  have h₂ : D ⊆ range p := by
    intro z hz
    obtain ⟨x,_,rfl⟩ := mem_image.mp hz
    exact mem_range.mpr (Nat.mod_lt _ hp)
  have he : D.card=2 := by
    refine (Finset.card_image_of_injOn ?_).trans ha.1
    intro x hx y hy he
    have hh := congrArg (back p r) he
    rwa [back_back hr (mem_range.mp (h₁ hx)),back_back hr (mem_range.mp (h₁ hy))] at hh
  have hd : Disjoint (R p) D := by
    rw [disjoint_left]
    intro y hy h
    obtain ⟨x,hx,rfl⟩ := mem_image.mp h
    exact hn (mem_image.mpr ⟨(x,back p r x),mem_product.mpr ⟨hx,hy⟩,
      back_add hr (mem_range.mp (h₁ hx))⟩)
  have hf : support (lefts A n) p ⊆ range p \ (R p ∪ D) := by
    intro a hh
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hh
    obtain ⟨hx,hxl,hy⟩ := mem_filter.mp hx
    refine mem_sdiff.mpr ⟨mem_range.mpr (Nat.mod_lt _ hp),?_⟩
    rw [mem_union]
    rintro (h|h)
    · exact (mem_sdiff.mp (ha.2 h)).2 (mem_image.mpr ⟨x,hx,rfl⟩)
    obtain ⟨z,hz,h⟩ := mem_image.mp h
    have hh : z+x%p ≡ n-x+x%p [MOD p] := by
      unfold Nat.ModEq
      rw [Nat.add_mod_mod (n-x),Nat.sub_add_cancel hxl,← h]
      exact back_add hr (mem_range.mp (h₁ hz))
    have he' := Nat.ModEq.add_right_cancel' _ hh
    exact (mem_sdiff.mp (ha.2 hz)).2 (mem_image.mpr ⟨n-x,hy,
      (show (n-x)%p = z%p from he'.symm).trans (Nat.mod_eq_of_lt (mem_range.mp (h₁ hz)))⟩)
  have hu := union_subset h₁ h₂
  have hx := card_le_card hf
  have hh := card_le_card hu
  rw [card_sdiff_of_subset hu,card_range,card_union_of_disjoint hd,ha.1,he] at hx
  rw [card_range,card_union_of_disjoint hd,ha.1,he] at hh
  omega

theorem collide_fiber {A : Finset ℕ} {p : ℕ} (hp : 0 < p) (x r : ℕ) (hr : r < p) :
    (A.filter (fun y => (x+y)%p=r)) ⊆ bucket A p (back p r (x%p)) := by
  intro y hy
  obtain ⟨hy,he⟩ := mem_filter.mp hy
  have ht : x%p+y ≡ x%p + back p r (x%p) [MOD p] := by
    unfold Nat.ModEq
    rw [Nat.mod_add_mod x p y,he,back_add hr (Nat.mod_lt _ hp)]
  exact mem_filter.mpr ⟨hy,(Nat.ModEq.add_left_cancel' _ ht).trans
    (Nat.mod_eq_of_lt (Nat.mod_lt _ hp))⟩

theorem collision_count {Y K N p : ℕ} {A : Finset ℕ} {R : ℕ → Finset ℕ}
    (hk : 8 ≤ K) (hy : K ≤ Y) (hn : Y^80 ≤ N)
    (hp : p ∈ primes K Y) (ha : A ⊆ range (3*N))
    (hs : ∀ q ∈ primes K Y, (support A q).card+2 ≤ q)
    (hr : Avoid A R p) (x : ℕ) :
    ((A.filter (fun y => (x+y)%p ∈ collide R p)).card : ℝ) * (factor K*log Y^2) ≤
      128*(N:ℝ)/p := by
  let B := fun r => bucket A p (back p r (x%p))
  have ht := (prime_info.mp hp).1.pos
  have hh : A.filter (fun y => (x+y)%p ∈ collide R p) ⊆ (collide R p).biUnion B := by
    intro y h
    obtain ⟨h,h'⟩ := mem_filter.mp h
    exact mem_biUnion.mpr ⟨_,h',collide_fiber ht x _ (Nat.mod_lt _ ht) (mem_filter.mpr ⟨h,rfl⟩)⟩
  have hf := factor_pos K
  have he : (collide R p).card ≤ 4 := card_image_le.trans (by rw [card_product,hr.1])
  have hc : (A.filter (fun y => (x+y)%p ∈ collide R p)).card ≤
      ∑ r ∈ collide R p, (B r).card := (card_le_card hh).trans card_biUnion_le
  calc
    _ ≤ (∑ r ∈ collide R p, ((B r).card:ℝ))*(factor K*log Y^2) :=
      mul_le_mul_of_nonneg_right (by exact_mod_cast hc) (by positivity)
    _ ≤ ∑ _r ∈ collide R p, 32*(N:ℝ)/p := by
      rw [sum_mul]
      exact sum_le_sum fun r _ => spread hk hy hn hp ha hs _
    _ ≤ _ := by
      rw [sum_const,nsmul_eq_mul]
      have he' : ((collide R p).card:ℝ) ≤ 4 := by exact_mod_cast he
      rw [show 128*(N:ℝ)/p = 4*(32*(N:ℝ)/p) by ring]
      exact mul_le_mul_of_nonneg_right he' (by positivity)
end A239428.Sift

namespace A239428.Sift
open OMA.S_oeis_a239428 A239428.Residues
open Nat hiding log
open Finset Filter
open Real (log)
open scoped Classical

theorem inverse_square {L Y : ℕ} (hl : 1 ≤ L) (hy : L ≤ Y) :
    (∑ p ∈ primes L Y, 1/(p:ℝ)^2) ≤ (1:ℝ)/L := by
  have hs : primes L Y ⊆ Ico (L+1) (Y+1) := by
    rw [Ico_add_one_add_one_eq_Ioc]
    exact fun p h => mem_Ioc.mpr (prime_info.mp h).2
  let f := fun i : ℕ => -(1/((i:ℝ)-1))
  calc
    _ ≤ ∑ p ∈ Ico (L+1) (Y+1), 1/(p:ℝ)^2 :=
      sum_le_sum_of_subset_of_nonneg hs (fun _ _ _ => by positivity)
    _ ≤ ∑ p ∈ Ico (L+1) (Y+1), (f (p+1)-f p) := by
      apply sum_le_sum
      intro p hp
      have h₁ : (1:ℝ) < p := by
        exact_mod_cast (show 1 < p by have := (mem_Ico.mp hp).1;omega)
      have h₂ : 0 < (p:ℝ)-1 := by linarith
      simp only [f,Nat.cast_add_one,add_sub_cancel_right]
      field_simp
      linarith
    _ ≤ _ := by
      rw [sum_Ico_sub f (by omega)]
      simp only [f,Nat.cast_add_one,add_sub_cancel_right]
      linarith only [show (0:ℝ) ≤ 1/Y by positivity]

noncomputable def loss (R : ℕ → Finset ℕ) (L Y n : ℕ) :=
  ∑ p ∈ primes L Y, if n%p ∈ collide R p then 4/(p:ℝ) else 0

theorem loss_nonneg (R : ℕ → Finset ℕ) (L Y n : ℕ) :
    0 ≤ loss R L Y n := by
  apply sum_nonneg
  intro p _
  split <;> positivity

theorem avg_loss {Y K L N : ℕ} {A : Finset ℕ} {R : ℕ → Finset ℕ}
    (hk : 8 ≤ K) (hl : K ≤ L) (hy : L ≤ Y) (hn : Y^80 ≤ N)
    (ha : A ⊆ range (3*N))
    (hs : ∀ q ∈ primes K Y, (support A q).card+2 ≤ q)
    (hr : ∀ p ∈ primes K Y, Avoid A R p) (x : ℕ) :
    (∑ y ∈ A, loss R L Y (x+y)) * (factor K*log Y^2) ≤ 512*(N:ℝ)/L := by
  unfold loss
  rw [sum_comm, sum_mul]
  calc
    _ ≤ ∑ p ∈ primes L Y, 512*(N:ℝ)*(1/(p:ℝ)^2) := by
      apply sum_le_sum
      intro p hp
      have hp' : p ∈ primes K Y := prime_info.mpr
        ⟨(prime_info.mp hp).1,hl.trans_lt (prime_info.mp hp).2.1,(prime_info.mp hp).2.2⟩
      have h := collision_count hk (hl.trans hy) hn hp' ha hs (hr p hp') x
      rw [← sum_filter,sum_const,nsmul_eq_mul]
      refine le_trans (b := (128*(N:ℝ)/p)*(4/(p:ℝ))) ?_ ?_
      · rw [mul_right_comm]
        exact mul_le_mul_of_nonneg_right h (by positivity)
      · exact le_of_eq (by ring)
    _ ≤ _ := by
      rw [← mul_sum,div_eq_mul_one_div (512*(N:ℝ))]
      exact mul_le_mul_of_nonneg_left (inverse_square (by omega) hy) (by positivity)

theorem at_least_half {Y K L N : ℕ} {A : Finset ℕ} {R : ℕ → Finset ℕ} {c : ℝ}
    (hk : 8 ≤ K) (hl : K ≤ L) (hy : L ≤ Y) (hn : Y^80 ≤ N)
    (ha : A ⊆ range (3*N))
    (hs : ∀ q ∈ primes K Y, (support A q).card+2 ≤ q)
    (hr : ∀ p ∈ primes K Y, Avoid A R p)
    (hc : c*N ≤ A.card*log Y^2) (hL : 2048 ≤ L * (c*factor K)) (x : ℕ) :
    A.card ≤ 2 * (A.filter (fun y => loss R L Y (x+y) ≤ 1/2)).card := by
  have h₀ : 0 < (L:ℝ) := by exact_mod_cast (show 0 < L by omega)
  have h₁ : 0 < log Y := Real.log_pos (by exact_mod_cast (show 1 < Y by omega))
  have hf := factor_pos K
  have hh := avg_loss hk hl hy hn ha hs hr x
  have hu : (∑ y ∈ A, loss R L Y (x+y)) ≤ A.card/4 := by
    apply le_of_mul_le_mul_right _ (show 0 < factor K * log Y ^ 2 by positivity)
    apply hh.trans
    rw [div_le_iff₀ h₀]
    linarith only [mul_le_mul_of_nonneg_right hL (Nat.cast_nonneg (α := ℝ) N),
      mul_le_mul_of_nonneg_right hc (mul_nonneg h₀.le hf.le)]
  have hsum : ((A.card:ℝ) -
      (A.filter (fun y => loss R L Y (x+y) ≤ 1/2)).card) ≤ 2*∑ y ∈ A, loss R L Y (x+y) := by
    rw [← sum_boole,← show (∑ _x ∈ A, (1:ℝ)) = A.card by simp,
      ← sum_sub_distrib,mul_sum]
    apply sum_le_sum
    intro y _
    have := loss_nonneg R L Y (x+y)
    split <;> linarith
  exact_mod_cast (show (A.card:ℝ) ≤ 2 *
    (A.filter (fun y => loss R L Y (x+y) ≤ 1/2)).card by linarith)

theorem fiber_bound {Y K L N : ℕ} {A : Finset ℕ} {R : ℕ → Finset ℕ} {n : ℕ}
    (hk : 8 ≤ K) (hl : K ≤ L) (hy : L ≤ Y) (hn : Y^80 ≤ N)
    (ha : A ⊆ range (3*N)) (hr : ∀ p ∈ primes K Y, Avoid A R p)
    (hg : loss R L Y n ≤ 1/2) :
    (lefts A n).card * ((factor L)^2 * log Y ^ 4) ≤ 24*(N:ℝ) := by
  let P := (primes L Y).filter fun p => n%p ∉ collide R p
  have he : primes L Y \ P = (primes L Y).filter (fun p => n%p ∈ collide R p) := by
    ext p
    simp [P]
    tauto
  have hb : (∑ p ∈ primes L Y \ P, 4/(p:ℝ)) ≤ 1/2 := by
    rw [he,sum_filter]
    exact hg
  have ht : ∀ p ∈ P, (support (lefts A n) p).card + 4 ≤ p := by
    intro p hp
    obtain ⟨hp,hc⟩ := mem_filter.mp hp
    obtain ⟨h₁,h₂,h₃⟩ := prime_info.mp hp
    exact four_roots h₁.pos (hr p (prime_info.mpr ⟨h₁,by omega,h₃⟩)) hc
  have hh := sieve4 (hk.trans hl) hy (show P ⊆ primes L Y from filter_subset ..) hb
    (by omega : Y^80 ≤ 3*N) ((filter_subset _ _).trans ha) ht
  push_cast at hh
  unfold lefts
  linarith
end A239428.Sift

namespace A239428.Sift
open OMA.S_oeis_a239428 A239428.Residues
open Nat hiding log
open Finset Filter
open Real (log)
open scoped Classical

def high (N M : ℕ) := (Ioc (2*N) (4*N)).filter (fun n => M < a n)

theorem pair_lower {A : Finset ℕ} {P : ℕ → Prop} [DecidablePred P]
    (h : ∀ x ∈ A, A.card ≤ 2*(A.filter fun y => P (x+y)).card) :
    A.card^2 ≤ 2*((A ×ˢ A).filter fun z => P (z.1+z.2)).card := by
  have hh := sum_le_sum h
  rw [sum_const, smul_eq_mul, ← mul_sum] at hh
  rw [sq, card_eq_sum_ones (s := (A ×ˢ A).filter fun z => P (z.1+z.2)),sum_filter,sum_product]
  simp only [← sum_filter, sum_const, smul_eq_mul, mul_one]
  exact hh

theorem pair_upper {A : Finset ℕ} {N M : ℕ} {W : ℝ} (hw : 0 ≤ W)
    (ha : A ⊆ good N (2*N)) {P : ℕ → Prop} [DecidablePred P]
    (h : ∀ n, P n → (lefts A n).card * W ≤ 24*(N:ℝ)) :
    (((A ×ˢ A).filter fun z => P (z.1+z.2)).card:ℝ) * W ≤
      (high N M).card * (24*(N:ℝ)) + 8*N*M*W := by
  let T := (A ×ˢ A).filter fun z => P (z.1+z.2)
  let I := Ioc (2*N) (4*N)
  let f := fun z : ℕ × ℕ => z.1+z.2
  let F := fun n => T.filter (fun z => f z=n)
  have ht : Set.MapsTo f T I := by
    rintro ⟨x,y⟩ hx
    obtain ⟨hx,hy⟩ := mem_product.mp (mem_filter.mp hx).1
    have hh := mem_Ioc.mp (mem_filter.mp (ha hx)).1
    have hh' := mem_Ioc.mp (mem_filter.mp (ha hy)).1
    exact mem_Ioc.mpr ⟨by unfold f;dsimp;omega,by unfold f;dsimp;omega⟩
  have h₁ (n) : (F n).card ≤ 2*a n := by
    apply le_trans _ (fiber_le N (2*N) n)
    apply card_le_card
    intro z hz
    obtain ⟨hz,he⟩ := mem_filter.mp hz
    obtain ⟨hx,hy⟩ := mem_product.mp (mem_filter.mp hz).1
    exact mem_filter.mpr ⟨mem_product.mpr ⟨ha hx,ha hy⟩,he⟩
  have h₂ (n) : ((F n).card:ℝ)*W ≤ 24*N := by
    rcases (F n).eq_empty_or_nonempty with he|⟨z,hz⟩
    · simp [he]
    obtain ⟨hz,he⟩ := mem_filter.mp hz
    have hp : P n := he ▸ (mem_filter.mp hz).2
    refine le_trans ?_ (h n hp)
    apply mul_le_mul_of_nonneg_right _ hw
    apply Nat.cast_le.mpr
    apply card_le_card_of_injOn Prod.fst
    · rintro ⟨x,y⟩ hxy
      obtain ⟨hh,he'⟩ := mem_filter.mp hxy
      obtain ⟨hx,hy⟩ := mem_product.mp (mem_filter.mp hh).1
      change x+y=n at he'
      exact mem_filter.mpr ⟨hx,by dsimp;omega,by dsimp;rwa [show n-x = y by omega]⟩
    · rintro ⟨x,y⟩ h₁ ⟨x',y'⟩ h₂ he'
      have ha : x+y=n := (mem_filter.mp h₁).2
      have hb : x'+y'=n := (mem_filter.mp h₂).2
      change x=x' at he'
      exact Prod.ext he' (show y=y' by omega)
  change (T.card:ℝ) * W ≤ _
  rw [card_eq_sum_card_fiberwise ht,Nat.cast_sum,sum_mul]
  calc
    _ ≤ ∑ n ∈ I, ((if M < a n then 24*(N:ℝ) else 0) + 2*(M:ℝ)*W) := by
      apply sum_le_sum
      intro n _
      split
      · exact (h₂ n).trans (le_add_of_nonneg_right (by positivity))
      · rename_i hn
        rw [zero_add]
        have ht := (h₁ n).trans (Nat.mul_le_mul_left 2 (le_of_not_gt hn))
        apply mul_le_mul_of_nonneg_right _ hw
        exact_mod_cast ht
    _ ≤ _ := by
      rw [sum_add_distrib,← sum_filter,sum_const,sum_const,nsmul_eq_mul,nsmul_eq_mul]
      apply _root_.add_le_add le_rfl
      have hi : (I.card:ℝ) ≤ 4*N := by
        exact_mod_cast (show I.card ≤ 4*N by unfold I; rw [Nat.card_Ioc];omega)
      linarith only [mul_le_mul_of_nonneg_right hi (by positivity : (0:ℝ) ≤ 2*M*W)]

theorem density {Y K L N M : ℕ} {A : Finset ℕ} {c : ℝ}
    (hk : 8 ≤ K) (hl : K ≤ L) (hy : L ≤ Y) (hn : Y^80 ≤ N)
    (ha : A ⊆ good N (2*N))
    (hs : ∀ q ∈ primes K Y, (support A q).card+2 ≤ q)
    (hc : c*N ≤ A.card*log Y^2) (hc' : 0 < c) (hL : 2048 ≤ L * (c*factor K))
    (hm : 32*(M:ℝ)*log Y^4 ≤ c^2*N) :
    (c^2 * factor L^2 / 96)*N ≤ (high N M).card := by
  have hY : 0 < Y := by omega
  have hn' : 0 < N := (Nat.pow_pos hY).trans_le hn
  have hA : A ⊆ range (3*N) := by
    intro x hx
    have := (mem_Ioc.mp (mem_filter.mp (ha hx)).1).2
    exact mem_range.mpr (by omega)
  obtain ⟨R,hr⟩ := choose_avoid hs
  let W := factor L ^ 2 * log Y ^ 4
  let P := fun n => loss R L Y n ≤ 1/2
  have h₁ := pair_lower (A := A) (P := P) (fun x _ =>
    at_least_half hk hl hy hn hA hs hr hc hL x)
  have hw : 0 ≤ W := by unfold W; positivity
  have hh := pair_upper (M := M) (P := P) hw ha (fun n h => fiber_bound hk hl hy hn hA hr h)
  have h₂ := mul_le_mul_of_nonneg_right (Nat.cast_le (α := ℝ) |>.mpr h₁) hw
  push_cast at h₂
  have h₃ := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) hc 2)
    (sq_nonneg (factor L))
  have h₄ := mul_le_mul_of_nonneg_right hm (by positivity : 0 ≤ (N:ℝ)*factor L^2)
  unfold W at hh h₂
  apply le_of_mul_le_mul_right _ (by positivity : (0:ℝ) < N)
  linarith only [h₂,h₃,h₄,hh]
end A239428.Sift

namespace A239428.Sift
open OMA.S_oeis_a239428
open Nat hiding log
open Finset Filter
open Real (log)

def Runs := ∀ H : ℕ, ∃ x : ℕ, ∀ i ≤ H, (intervalCount (x+i)).Prime

theorem many_adjacent (h : Runs) (B D M : ℕ) :
    ∃ b > B, ∀ n ∈ Ioc b (b+D), M < a n := by
  obtain ⟨x,hx⟩ := h (2*(B+M+1)+D)
  have hp := pos_of_good (hx 0 (by omega))
  refine ⟨2*(x+B+M+1),by omega,?_⟩
  intro n hn
  obtain ⟨hl,hu⟩ := mem_Ioc.mp hn
  have hs : Icc x (x+M) ⊆ reps n := by
    intro k hk
    obtain ⟨h₁,h₂⟩ := mem_Icc.mp hk
    have he := hx (k-x) (by omega)
    have hf := hx (n-k-x) (by omega)
    rw [Nat.add_sub_of_le h₁] at he
    rw [Nat.add_sub_of_le (by omega)] at hf
    exact mem_filter.mpr ⟨mem_Icc.mpr ⟨by omega,by omega⟩,he,hf⟩
  apply lt_of_lt_of_le _ (card_le_card hs)
  rw [Nat.card_Icc]
  omega

theorem gate_of_gap {H N x : ℕ} (hN : 1 ≤ N)
    (hh : ∀ x : ℕ, ∃ i ≤ H, ¬(intervalCount (x+i)).Prime) (hx : x ∈ enters N) :
    ∃ j ∈ Icc 1 H, ∃ b : Bool, gateAt j b x := by
  obtain ⟨hl,hu,hp,_⟩ := enter_info hN hx
  by_contra! h
  have he : ∀ j ≤ H, intervalCount (x+j) = intervalCount x := by
    intro j hj
    induction j with
    | zero => rfl
    | succ j ih =>
      have ha : ¬ (x+(j+1)).Prime := h _ (mem_Icc.mpr ⟨by omega,hj⟩) false
      have hb : ¬ (2*(x+(j+1))-1).Prime := h _ (mem_Icc.mpr ⟨by omega,hj⟩) true
      have hh := step_eq (x+j) (by omega)
      rw [show 2*(x+j)+1=2*(x+(j+1))-1 by omega,add_assoc,if_neg ha,if_neg hb] at hh
      exact hh.trans (ih (by omega))
  obtain ⟨i,hi,hh'⟩ := hh x
  exact hh' ((he _ hi).symm ▸ hp)

theorem gate_set {H Y N : ℕ} (hh : ∀ x : ℕ, ∃ i ≤ H, ¬(intervalCount (x+i)).Prime)
    (hH : 0 < H) (hy : 2*H+8 ≤ Y) (hn : N = Y^100)
    (hm : (N:ℝ)/2 ≤ (enters N).card * log N ^ 2) :
    ∃ A ⊆ good N (2*N),
      (∀ q ∈ primes (2*H+8) Y, (support A q).card + 2 ≤ q) ∧
      (1/(40000*(H:ℝ)))*N ≤ A.card * log Y ^ 2 := by
  let J := Icc 1 H ×ˢ (univ : Finset Bool)
  let C := fun z : ℕ × Bool => (enters N).filter (gateAt z.1 z.2)
  have hY : Y ≤ N := hn.symm ▸ Nat.le_self_pow (by decide) Y
  have hj : J.card = H*2 := by simp [J,Nat.card_Icc]
  have hs : enters N ⊆ J.biUnion C := by
    intro x hx
    obtain ⟨j,hj,b,hb⟩ := gate_of_gap (by omega) hh hx
    exact mem_biUnion.mpr ⟨(j,b),mem_product.mpr ⟨hj,mem_univ _⟩,mem_filter.mpr ⟨hx,hb⟩⟩
  have hc : (enters N).card ≤ ∑ z ∈ J, (C z).card :=
    (card_le_card hs).trans card_biUnion_le
  obtain ⟨z,hz,hmx⟩ := exists_max_image J (fun z => (C z).card)
    (card_pos.mp (by rw [hj];omega))
  have ht := hc.trans (sum_le_card_nsmul J _ _ hmx)
  rw [smul_eq_mul,hj] at ht
  refine ⟨C z,(filter_subset ..).trans (filter_subset ..),?_,?_⟩
  · intro p hp
    have hj' := mem_Icc.mp (mem_product.mp hz).1
    obtain ⟨ha,hb,hc⟩ := prime_info.mp hp
    apply two_roots (j := z.1) (b := z.2) ha (by omega) (by omega)
    intro x hx
    obtain ⟨hx,hg⟩ := mem_filter.mp hx
    have he := enter_info (by omega) hx
    exact ⟨by omega,he.2.2.2,hg⟩
  · have he : ((enters N).card:ℝ) ≤ (H:ℝ)*2*(C z).card := by exact_mod_cast ht
    have hl : log N = 100*log Y := by rw [hn,Nat.cast_pow,Real.log_pow]; norm_num
    rw [hl] at hm
    rw [div_mul_eq_mul_div,div_le_iff₀ (by positivity)]
    linarith only [hm,mul_le_mul_of_nonneg_right he (sq_nonneg (log Y))]

theorem dense_of_no_runs (hh : ¬Runs) :
    ∃ d : ℝ, 0 < d ∧ ∀ M : ℕ, ∀ᶠ Y : ℕ in atTop,
      d*(Y:ℝ)^100 ≤ ((high (Y^100) M).card:ℝ) := by
  unfold Runs at hh
  push Not at hh
  obtain ⟨H,hH⟩ := hh
  have hp : 0 < H := by
    obtain ⟨i,hi,hn⟩ := hH 4
    by_contra! h
    rw [show i=0 by omega] at hn
    exact hn (by decide)
  let K := 2*H+8
  let c : ℝ := 1/(40000*(H:ℝ))
  have hc : 0 < c := by unfold c; positivity
  have hf := factor_pos K
  obtain ⟨L',hL'⟩ := exists_nat_gt (2048/(c*factor K))
  let L := max K L'
  have hl : K ≤ L := le_max_left ..
  have hL : 2048 ≤ (L:ℝ)*(c*factor K) :=
    (div_le_iff₀ (by positivity)).mp (hL'.le.trans (by exact_mod_cast le_max_right K L'))
  have hf' := factor_pos L
  refine ⟨c^2*factor L^2/96,by positivity,?_⟩
  intro M
  have he := (tendsto_pow_atTop (by decide : 100 ≠ 0)).eventually enter_many
  obtain ⟨B,hB⟩ := exists_nat_gt (32*(M:ℝ)/c^2)
  filter_upwards [he,eventually_ge_atTop B,eventually_ge_atTop L] with Y hy hb hy'
  have hY : 0 < Y := by unfold K at *; omega
  have hh : 2*H+8 ≤ Y := hl.trans hy'
  obtain ⟨A,ha,hs,hc'⟩ := gate_set hH hp hh rfl hy
  have hm : 32*(M:ℝ)*log Y^4 ≤ c^2*↑(Y^100 : ℕ) := by
    have ht : 32*(M:ℝ) ≤ (Y:ℝ)*c^2 :=
      (div_le_iff₀ (by positivity)).mp (hB.le.trans (by exact_mod_cast hb))
    have hj : log Y ^ 4 ≤ (Y:ℝ)^4 :=
      pow_le_pow_left₀ (Real.log_natCast_nonneg Y) (Real.log_le_self (by positivity)) _
    calc
      _ ≤ (Y:ℝ)*c^2 * (Y:ℝ)^4 := by gcongr
      _ = c^2 * (Y:ℝ)^5 := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left
        (by exact_mod_cast Nat.pow_le_pow_right hY (by decide : 5 ≤ 100)) (sq_nonneg c)
  have hd := density (by unfold K;omega : 8 ≤ K) hl hy'
    (Nat.pow_le_pow_right hY (by decide : 80 ≤ 100)) ha hs hc' hc hL hm
  rwa [Nat.cast_pow] at hd
end A239428.Sift

namespace A239428.Sift
open OMA.S_oeis_a239428
open Nat Finset Filter

def hits (b D M : ℕ) := (Ioc b (b+D)).filter (fun n => M < a n)

theorem average_windows {N D : ℕ} (hn : 0 < N) (hd : D ≤ N) (M : ℕ) :
    ∃ b ≥ N, (high N M).card * D ≤ 3*N*(hits b D M).card := by
  let I := Ioc N (4*N)
  let T := high N M ×ˢ Icc 1 D
  let f := fun z : ℕ × ℕ => z.1 - z.2
  have ht : Set.MapsTo f T I := by
    rintro ⟨n,j⟩ h
    obtain ⟨h₁,h₂⟩ := mem_product.mp h
    have ha := mem_Ioc.mp (mem_filter.mp h₁).1
    have hb := mem_Icc.mp h₂
    change n-j ∈ I
    exact mem_Ioc.mpr ⟨by omega,by omega⟩
  have hc : I.card=3*N := by unfold I; rw [Nat.card_Ioc]; omega
  obtain ⟨b,hb,hm⟩ := exists_max_image I (fun b => (hits b D M).card)
    (card_pos.mp (by rw [hc];omega))
  refine ⟨b,(mem_Ioc.mp hb).1.le,?_⟩
  have he : T.card = (high N M).card * D := by simp [T,Nat.card_Icc]
  rw [← he,card_eq_sum_card_fiberwise ht]
  calc
    _ ≤ ∑ _i ∈ I, (hits b D M).card := by
      apply sum_le_sum
      intro i hi
      apply le_trans _ (hm i hi)
      apply card_le_card_of_injOn Prod.fst
      · rintro ⟨n,j⟩ h
        obtain ⟨h,he⟩ := mem_filter.mp h
        obtain ⟨h₁,h₂⟩ := mem_product.mp h
        have ha := mem_Ioc.mp (mem_filter.mp h₁).1
        have hb := mem_Icc.mp h₂
        change n-j=i at he
        exact mem_filter.mpr ⟨mem_Ioc.mpr ⟨by dsimp;omega,by dsimp;omega⟩,(mem_filter.mp h₁).2⟩
      · rintro ⟨n,j⟩ h ⟨m,k⟩ h' he
        obtain ⟨h,hf⟩ := mem_filter.mp h
        obtain ⟨h',hf'⟩ := mem_filter.mp h'
        have h₁ := mem_Icc.mp (mem_product.mp h).2
        have h₂ := mem_Icc.mp (mem_product.mp h').2
        have h₃ := mem_Ioc.mp (mem_filter.mp (mem_product.mp h).1).1
        change n-j=i at hf
        change m-k=i at hf'
        change n=m at he
        exact Prod.ext he (show j=k by omega)
    _ = _ := by rw [sum_const,smul_eq_mul,hc]

theorem uniform_windows :
    ∃ δ : ℝ, 0 < δ ∧ ∀ M D B : ℕ, ∃ b > B, δ*D ≤ ((hits b D M).card:ℝ) := by
  by_cases hh : Runs
  · refine ⟨1,one_pos,?_⟩
    intro M D B
    obtain ⟨b,hb,he⟩ := many_adjacent hh B D M
    refine ⟨b,hb,?_⟩
    rw [hits,filter_eq_self.mpr he,Nat.card_Ioc, Nat.add_sub_cancel_left,one_mul]
  obtain ⟨d,hd,hm⟩ := dense_of_no_runs hh
  refine ⟨d/3,by positivity,?_⟩
  intro M D B
  obtain ⟨Y,hY,hB,hD⟩ := ((hm M).and ((eventually_gt_atTop B).and
    (eventually_ge_atTop D))).exists
  have hn := Nat.le_self_pow (by decide : 100 ≠ 0) Y
  obtain ⟨b,hb,hc⟩ := average_windows (by omega : 0 < Y^100) (hD.trans hn) M
  refine ⟨b,by omega,?_⟩
  have hc' : ((high (Y^100) M).card:ℝ) * D ≤ 3*(Y:ℝ)^100*(hits b D M).card :=
    by exact_mod_cast hc
  have h₀ : 0 < Y := by omega
  apply le_of_mul_le_mul_left _ (by positivity : (0:ℝ) < (Y:ℝ)^100)
  linarith only [hc',mul_le_mul_of_nonneg_right hY (Nat.cast_nonneg (α := ℝ) D)]
end A239428.Sift


namespace A239428.Basis
open OMA.S_oeis_a239428 A239428.Sift
open Finset Filter
open scoped Classical

def represents (k n : ℕ) := ∃ l : List ℕ, l.length = k ∧ l.sum = n ∧
  ∀ x ∈ l, (intervalCount x).Prime

theorem append {k n j m : ℕ} (h : represents k n) (h' : represents j m) :
    represents (k+j) (n+m) := by
  obtain ⟨l,hk,hn,h⟩ := h
  obtain ⟨r,hj,hm,h'⟩ := h'
  exact ⟨l++r,by simp [hk,hj],by simp [hn,hm],
    fun x hx => (List.mem_append.mp hx).elim (h x) (h' x)⟩

def P (k n : ℕ) := represents (2*k) (n+12*k)

theorem plus {k j n m : ℕ} (h : P k n) (h' : P j m) : P (k+j) (n+m) := by
  unfold P
  rw [mul_add,mul_add,show n+m+(12*k+12*j)=n+12*k+(m+12*j) by omega]
  exact append h h'

theorem base0 : P 1 0 := by
  exact ⟨[6,6],rfl,rfl,by simp;decide⟩

theorem base1 : P 1 1 := by
  exact ⟨[6,7],rfl,rfl,by intro x hx; simp at hx;rcases hx with rfl|rfl <;> decide⟩

theorem origin (k : ℕ) : P k 0 := by
  induction k with
  | zero => exact ⟨[],rfl,rfl,by simp⟩
  | succ k ih => exact plus ih base0

theorem shifted {n : ℕ} (ha : 5 < a n) : P 1 (n-12) := by
  obtain ⟨x,hx,hl⟩ : ∃ x ∈ reps n, 5 < x := by
    by_contra! h
    have hh : reps n ⊆ Icc 1 5 :=
      fun x hx => mem_Icc.mpr ⟨(mem_Icc.mp (mem_filter.mp hx).1).1,h x hx⟩
    exact ha.not_ge ((card_le_card hh).trans (by decide))
  obtain ⟨hx,h₁,h₂⟩ := mem_filter.mp hx
  have := mem_Icc.mp hx
  exact ⟨[x,n-x],rfl,by simp;omega,by
    intro y hy
    simp at hy
    rcases hy with rfl|rfl <;> assumption⟩

noncomputable def occupied (k n : ℕ) := (Ioc 0 n).filter (P k)

theorem mem_prefix {k n x : ℕ} : x ∈ occupied k n ↔ 0 < x ∧ x ≤ n ∧ P k x := by
  simp [occupied,and_assoc]

theorem large_prefix {Y n : ℕ} (hy : 7 ≤ Y) (hu : 4*Y^100 ≤ n) :
    (high (Y^100) 5).card ≤ (occupied 1 n).card := by
  have hl := Nat.le_self_pow (by decide : 100 ≠ 0) Y
  apply card_le_card_of_injOn (fun x => x-12)
  · intro x hx
    obtain ⟨h,h'⟩ := mem_filter.mp hx
    have := mem_Ioc.mp h
    exact mem_prefix.mpr ⟨by dsimp;omega,by dsimp;omega,shifted h'⟩
  · intro x hx y hy he
    have ha := mem_Ioc.mp (mem_filter.mp hx).1
    have hb := mem_Ioc.mp (mem_filter.mp hy).1
    dsimp at he
    omega

theorem cover_scale (B n : ℕ) (hn : 4*B^100 ≤ n) :
    ∃ Y ≥ B, 4*Y^100 ≤ n ∧ n < 4*(Y+1)^100 := by
  let T := (range (n+1)).filter fun y => 4*y^100 ≤ n
  have hb := Nat.le_self_pow (by decide : 100 ≠ 0) B
  have ht : B ∈ T := mem_filter.mpr ⟨mem_range.mpr (by omega),hn⟩
  have he := T.max'_mem ⟨B,ht⟩
  let Y := T.max' ⟨B,ht⟩
  refine ⟨Y,le_max' _ _ ht,(mem_filter.mp he).2,?_⟩
  by_contra! h
  have hh := Nat.le_self_pow (by decide : 100 ≠ 0) (Y+1)
  have hm : Y+1 ∈ T := mem_filter.mpr ⟨mem_range.mpr (by omega),h⟩
  exact (Nat.lt_succ_self Y).not_ge (le_max' T _ hm)

set_option maxHeartbeats 500000 in
theorem basis_density (h : ¬Runs) :
    ∃ d : ℝ, 0 < d ∧ d ≤ 1 ∧ ∀ n : ℕ, d*n ≤ (occupied 1 n).card := by
  obtain ⟨c,hc,hd⟩ := dense_of_no_runs h
  obtain ⟨A,hA⟩ := eventually_atTop.mp (hd 5)
  let B := A+7
  let F : ℝ := 4*2^100
  let Z := 4*B^100
  have hf : 0 < F := by unfold F;positivity
  have hz : 0 < Z := by unfold Z B;positivity
  let d := min (min 1 (c/F)) (1/(Z:ℝ))
  have h₁ : d ≤ 1 := (min_le_left ..).trans (min_le_left ..)
  have h₂ : d ≤ c/F := (min_le_left ..).trans (min_le_right ..)
  have h₃ : d ≤ 1/(Z:ℝ) := min_le_right ..
  have h₀ : 0 < d := lt_min (lt_min one_pos (div_pos hc hf)) (div_pos one_pos (Nat.cast_pos.mpr hz))
  clear_value d
  refine ⟨d,h₀,h₁,?_⟩
  intro n
  rcases Nat.eq_zero_or_pos n with he | hn
  · simp [he]
  rcases le_or_gt Z n with hl|hl
  · obtain ⟨Y,hy,hu,hv⟩ := cover_scale B n hl
    have hY : 7 ≤ Y := by unfold B at hy;omega
    have ht : (n:ℝ) ≤ F*Y^100 := by
      have hh : n ≤ 4*(2*Y)^100 := hv.le.trans
        (Nat.mul_le_mul_left 4 (Nat.pow_le_pow_left (by omega) 100))
      rw [mul_pow,← mul_assoc] at hh
      unfold F
      exact_mod_cast hh
    calc
      _ ≤ d*(F*Y^100) := mul_le_mul_of_nonneg_left ht h₀.le
      _ ≤ c*Y^100 := by
        rw [← mul_assoc]
        exact mul_le_mul_of_nonneg_right
          ((le_div_iff₀ hf).mp h₂) (pow_nonneg (Nat.cast_nonneg Y) 100)
      _ ≤ _ := (hA Y (by unfold B at hy;omega)).trans (Nat.cast_le.mpr (large_prefix hY hu))
  · have he : 1 ∈ occupied 1 n := mem_prefix.mpr ⟨by decide,hn,base1⟩
    have hp : 1 ≤ (occupied 1 n).card := card_pos.mpr ⟨1,he⟩
    refine le_trans (b := (1:ℝ)) ?_ (by exact_mod_cast hp)
    exact (mul_le_mul_of_nonneg_left (by exact_mod_cast hl.le : (n:ℝ) ≤ Z) h₀.le).trans
      ((le_div_iff₀ (Nat.cast_pos.mpr hz)).mp h₃)
end A239428.Basis

namespace A239428.Basis
open OMA.S_oeis_a239428 A239428.Sift
open Finset Filter
open scoped Classical

theorem last_gap (k n : ℕ) :
    ((occupied k n).card = 0 ∧ (occupied 1 n).card ≤ (occupied (k+1) n).card) ∨
    ∃ t < n, (occupied k n).card = (occupied k t).card+1 ∧
      (occupied (k+1) t).card+1+(occupied 1 (n-(t+1))).card ≤ (occupied (k+1) n).card := by
  rcases (occupied k n).eq_empty_or_nonempty with he|he
  · refine Or.inl ⟨by simp [he],card_le_card ?_⟩
    intro x hx
    obtain ⟨hx,hx',hp⟩ := mem_prefix.mp hx
    exact mem_prefix.mpr ⟨hx,hx',by simpa using plus (origin k) hp⟩
  let z := (occupied k n).max' he
  obtain ⟨hz,hzn,hp⟩ := mem_prefix.mp ((occupied k n).max'_mem he)
  let t := z-1
  have he' : z=t+1 := by unfold t;omega
  have ha (j) : z ∉ occupied j t := fun h => by
    have := (mem_prefix.mp h).2.1
    omega
  have hf : occupied k n = insert z (occupied k t) := by
    ext x
    rw [mem_insert]
    constructor
    · intro h
      have hx : x ≤ z := le_max' _ _ h
      obtain ⟨hl,_,hp⟩ := mem_prefix.mp h
      rcases lt_or_eq_of_le hx with h | h
      · exact Or.inr (mem_prefix.mpr ⟨hl,by omega,hp⟩)
      · exact Or.inl h
    · rw [mem_prefix,mem_prefix]
      rintro (rfl|⟨h,hu,hp⟩) <;> exact ⟨by omega,by omega,hp⟩
  refine Or.inr ⟨t,by omega,by rw [hf,card_insert_of_notMem (ha k)],?_⟩
  let L := insert z (occupied (k+1) t)
  let R := (occupied 1 (n-(t+1))).image (z+·)
  have hdis : Disjoint L R := by
    rw [disjoint_left]
    intro i hi hj
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hj
    have hx' := (mem_prefix.mp hx).1
    rcases mem_insert.mp hi with h|h
    · omega
    · have := (mem_prefix.mp h).2.1
      omega
  have hsub : L ∪ R ⊆ occupied (k+1) n := by
    intro i hi
    rcases mem_union.mp hi with h|h
    · rcases mem_insert.mp h with rfl|h
      · exact mem_prefix.mpr ⟨hz,hzn,by simpa using plus hp base0⟩
      obtain ⟨h,h',hh⟩ := mem_prefix.mp h
      exact mem_prefix.mpr ⟨h,by omega,hh⟩
    · obtain ⟨x,hx,rfl⟩ := mem_image.mp h
      obtain ⟨hx,hx',hh⟩ := mem_prefix.mp hx
      exact mem_prefix.mpr ⟨by omega, by omega,plus hp hh⟩
  have hcard := card_le_card hsub
  rw [card_union_of_disjoint hdis] at hcard
  unfold L R at hcard
  rw [card_insert_of_notMem (ha _),card_image_of_injective _ (add_right_injective z)] at hcard
  exact hcard

theorem enlarge {d : ℝ} (hd : ∀ n : ℕ, d*n ≤ (occupied 1 n).card) (k n : ℕ) :
    d*n + (1-d)*(occupied k n).card ≤ (occupied (k+1) n).card := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    rcases last_gap k n with h|⟨t,ht,h₁,h₂⟩
    · rw [h.1,Nat.cast_zero,mul_zero,add_zero]
      exact (hd n).trans (Nat.cast_le.mpr h.2)
    have hh := hd (n-(t+1))
    rw [Nat.cast_sub ht,Nat.cast_add_one] at hh
    have h₃ := Nat.cast_le (α := ℝ) |>.mpr h₂
    push_cast at h₃
    rw [h₁,Nat.cast_add_one]
    linarith only [h₃,hh,ih t ht]

theorem repeated {d : ℝ} (hle : d ≤ 1) (hd : ∀ n : ℕ, d*n ≤ (occupied 1 n).card)
    (k n : ℕ) : (1-(1-d)^k)*n ≤ (occupied k n).card := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ]
    linarith only [enlarge hd k n,mul_le_mul_of_nonneg_left ih (sub_nonneg.mpr hle)]

theorem fill {k n : ℕ} (hn : n < 2*(occupied k n).card) : P (k+k) n := by
  by_contra h
  let A := occupied k n
  have he : A ⊆ Ioc 0 n := filter_subset ..
  have ht : A.card ≤ (Ioc 0 n \ A).card := by
    apply card_le_card_of_injOn (fun x => n-x)
    · intro x hx
      obtain ⟨hx,hx',hp⟩ := mem_prefix.mp hx
      have hl : x < n := by
        rcases lt_or_eq_of_le hx' with hl|rfl
        · exact hl
        · exact (h (by simpa using plus hp (origin k))).elim
      exact mem_sdiff.mpr ⟨mem_Ioc.mpr ⟨by dsimp;omega,by dsimp;omega⟩,fun hh =>
        h (by simpa [Nat.add_sub_of_le hx'] using plus hp (mem_prefix.mp hh).2.2)⟩
    · intro x hx y hy he'
      have h₁ := (mem_prefix.mp hx).2.1
      have h₂ := (mem_prefix.mp hy).2.1
      dsimp at he'
      omega
  rw [card_sdiff_of_subset he,Nat.card_Ioc] at ht
  unfold A at ht
  omega

theorem finite_order (h : ¬Runs) :
    ∃ b > 0, ∀ n ≥ 6*b, represents b n := by
  obtain ⟨d,h₁,h₂,h₃⟩ := basis_density h
  have hl := tendsto_pow_atTop_nhds_zero_of_lt_one (sub_nonneg.mpr h₂)
    (show 1-d < 1 by linarith)
  obtain ⟨k,hk,hk'⟩ := ((hl.eventually (gt_mem_nhds (show (0:ℝ) < 1/2 by norm_num))).and
    (eventually_gt_atTop 0)).exists
  have hfull (n : ℕ) : P (k+k) n := by
    rcases Nat.eq_zero_or_pos n with he|he
    · rw [he]; exact origin _
    have hh := repeated h₂ h₃ k n
    have ht : (n:ℝ) < 2*(occupied k n).card := by
      linarith only [hh,mul_lt_mul_of_pos_right hk (Nat.cast_pos.mpr he)]
    exact fill (by exact_mod_cast ht)
  refine ⟨2*(k+k),by omega,?_⟩
  intro n hn
  have hu := hfull (n-12*(k+k))
  unfold P at hu
  rwa [Nat.sub_add_cancel (by omega)] at hu

theorem sum_or_difference :
    (∃ b > 0, ∀ n ≥ 6*b, represents b n) ∨
    (∀ d B : ℕ, ∃ x > B, (intervalCount x).Prime ∧ (intervalCount (x+d)).Prime) := by
  by_cases h : Runs
  · right
    intro d B
    obtain ⟨x,hx⟩ := h (B+1+d)
    exact ⟨x+(B+1),by omega,hx _ (by omega),by rw [add_assoc]; exact hx _ le_rfl⟩
  · exact Or.inl (finite_order h)
end A239428.Basis

namespace A239428.Basis
open OMA.S_oeis_a239428 A239428.Short A239428.Edge
open Finset Filter
open scoped Classical

def extra (n k : ℕ) := ∃ m, 53 ≤ m ∧ m ≤ n ∧ 1 < a m ∧ represents k (n-m)

theorem zero_extra {n : ℕ} (hn : 53 ≤ n) : extra n 0 ↔ 1 < a n := by
  constructor
  · rintro ⟨m,_,h,h₁,l,hl,he,_⟩
    simp only [List.length_eq_zero_iff] at hl
    rw [hl,List.sum_nil] at he
    rwa [show n=m by omega]
  · intro h
    exact ⟨n,hn,le_rfl,h,[],rfl,by simp,by simp⟩

theorem add_extra {x n k : ℕ} (hx : (intervalCount x).Prime) (hn : extra n k) :
    extra (n+x) (k+1) := by
  obtain ⟨m,hm,h',ha,hk⟩ := hn
  have hs : represents 1 x := ⟨[x],rfl,by simp,by simpa using hx⟩
  refine ⟨m,hm,by omega,ha,?_⟩
  rw [show n+x-m=n-m+x by omega]
  exact append hk hs

theorem crude {n : ℕ} (hn : 53 ≤ n) : ∃ k ≤ n, extra n k := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    rcases le_or_gt n 56 with h|h
    · exact ⟨0, by omega,(zero_extra hn).mpr (Seg.through_million hn (by omega))⟩
    obtain ⟨k,hk,h'⟩ := ih (n-4) (by omega) (by omega)
    refine ⟨k+1,by omega,?_⟩
    have he := add_extra (x := 4) (by decide) h'
    rwa [Nat.sub_add_cancel (by omega)] at he

theorem extra_exists {n : ℕ} (hn : 53 ≤ n) : ∃ k, extra n k :=
  let ⟨k,_,h⟩ := crude hn
  ⟨k,h⟩

noncomputable def defect (n : ℕ) :=
  if h : 53 ≤ n then Nat.find (extra_exists h) else 0

theorem defect_spec {n : ℕ} (hn : 53 ≤ n) : extra n (defect n) := by
  rw [defect,dif_pos hn]
  exact Nat.find_spec (extra_exists hn)

theorem defect_le {n k : ℕ} (h : extra n k) : defect n ≤ k := by
  by_cases hn : 53 ≤ n
  · rw [defect,dif_pos hn]
    exact Nat.find_min' (extra_exists hn) h
  · rw [defect,dif_neg hn]
    omega

theorem defect_zero {n : ℕ} (hn : 53 ≤ n) : defect n = 0 ↔ 1 < a n := by
  rw [← zero_extra hn]
  exact ⟨fun h => h ▸ defect_spec hn,fun h => Nat.eq_zero_of_le_zero (defect_le h)⟩

theorem shorten {D : ℕ} (hD : 1 < D) :
    ∀ᶠ n : ℕ in atTop, ∃ r ≥ 53, r*D ≤ n ∧ defect n ≤ defect r + 1 := by
  let k := 2*D
  have hk : 0 < k := by unfold k; omega
  have ht : Tendsto (fun n : ℕ => (n-53)/(k+1)) atTop atTop := by
    apply tendsto_atTop.mpr
    intro b
    filter_upwards [eventually_ge_atTop (53+b*(k+1))] with n hn
    exact (Nat.le_div_iff_mul_le (by omega : 0 < k+1)).mpr (by omega)
  filter_upwards [ht.eventually (plentiful hk), ht.eventually (eventually_ge_atTop (k+55)),
    eventually_ge_atTop 53] with n h₁ h₂ hn
  let t := (n-53)/(k+1)
  have hl : k+55 ≤ t := h₂
  have hc : 0 < (starts (k*t) ((k+1)*t)).card := by
    by_contra! h
    have he : (t:ℝ)/4 ≤ (starts (k*t) ((k+1)*t)).card * Real.log t^2 := h₁.1
    rw [Nat.eq_zero_of_le_zero h,Nat.cast_zero,zero_mul] at he
    have : (0:ℝ) < t := by exact_mod_cast (show 0 < t by omega)
    linarith
  obtain ⟨x,hx⟩ := card_pos.mp hc
  obtain ⟨h,h',hp⟩ := mem_filter.mp hx
  obtain ⟨hx,hu⟩ := mem_Ioc.mp h
  have hb : (k+1)*t ≤ n-53 := Nat.mul_div_le _ _
  have he : n-53 < (k+1)*(t+1) := Nat.lt_mul_div_succ _ (by omega)
  rw [mul_add,mul_one,add_mul,one_mul] at he
  rw [add_mul,one_mul] at hb hu
  have hr : 53 ≤ n-x := by omega
  refine ⟨n-x,hr,?_,?_⟩
  · have hh : n-x ≤ 2*t := by omega
    have h₃ := Nat.mul_le_mul_right D hh
    rw [show 2*t*D = k*t by unfold k;ring] at h₃
    omega
  · have hh := defect_le (add_extra hp (defect_spec hr))
    rwa [Nat.sub_add_cancel (by omega)] at hh

theorem sublog {D : ℕ} (hD : 1 < D) :
    ∃ C : ℕ, ∀ n : ℕ, defect n ≤ C + Nat.log D n := by
  obtain ⟨C,hC⟩ := eventually_atTop.mp (shorten hD)
  refine ⟨C,?_⟩
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    rcases le_or_gt C n with h|h
    · obtain ⟨r,hr,he,h'⟩ := hC n h
      have hl := Nat.log_mono_right (b := D) he
      rw [Nat.log_mul_base hD (by omega)] at hl
      have hh := ih r (by nlinarith)
      omega
    · by_cases hn : 53 ≤ n
      · obtain ⟨k,hk,he⟩ := crude hn
        exact (defect_le he).trans (by omega)
      rw [defect,dif_neg hn]
      omega

theorem defect_rate (t : ℕ) :
    ∀ᶠ n : ℕ in atTop, t*defect n ≤ Nat.log 2 n := by
  rcases Nat.eq_zero_or_pos t with he|he
  · simp [he]
  have hD : 1 < 2^(2*t) := Nat.one_lt_two_pow (by omega)
  obtain ⟨C,hC⟩ := sublog hD
  filter_upwards [eventually_ge_atTop (2^(2*t*C)),eventually_gt_atTop 0] with n hn hn'
  have hh := Nat.le_log_of_pow_le (by decide : 1 < 2) hn
  have ht := Nat.pow_log_le_self (2^(2*t)) hn'.ne'
  rw [← pow_mul] at ht
  have hl := Nat.le_log_of_pow_le (by decide : 1 < 2) ht
  linarith only [hh,hl,Nat.mul_le_mul_left t (hC n)]

theorem no_extra :
    (∀ n, defect n = 0) ↔
      ((∀ n : ℕ, 9 < n → 0 < a n) ∧
       (∀ n : ℕ, 1 ≤ n → (a n = 1 ↔ n ∈ ([8, 10, 11, 26, 33, 50, 52] : List ℕ)))) := by
  rw [reduction]
  constructor
  · exact fun h n hn => (defect_zero hn).mp (h n)
  · intro h n
    by_cases hn : 53 ≤ n
    · exact (defect_zero hn).mpr (h n hn)
    · rw [defect,dif_neg hn]
end A239428.Basis


namespace A239428.Sift
open Nat hiding log
open Finset
open Real (log)

noncomputable def dropFactor (K Y : ℕ) (P : Finset ℕ) := ∏ p ∈ primes K Y \ P, euler p

theorem euler_subset {K Y : ℕ} {P : Finset ℕ} (hk : 8 ≤ K) (hy : K ≤ Y)
    (hs : P ⊆ primes K Y) :
    dropFactor K Y P * (factor K * log Y ^ 2) ≤ ∏ p ∈ P, (1+v ∅ p) := by
  have hp (p) (h : p ∈ P) : 9 ≤ p := by
    have := (prime_info.mp (hs h)).2.1
    omega
  have h₀ : 0 ≤ ∏ p ∈ P, (1+v ∅ p) := prod_nonneg fun p h =>
    add_nonneg zero_le_one (v_bounds ∅ (show 5 ≤ p by have := hp p h; omega)).1.le
  have h₁ : 1 ≤ (∏ p ∈ P, (1+v ∅ p)) * ∏ p ∈ P, euler p := by
    rw [← prod_mul_distrib]
    exact one_le_prod fun p h => by simpa using euler_local ∅ (hp p h)
  have ht : K.primesLE ⊆ Y.primesLE := fun p h =>
    mem_primesLE.mpr ⟨(mem_primesLE.mp h).1.trans hy,(mem_primesLE.mp h).2⟩
  have he := product_bound Y (by omega)
  have hf := factor_pos K
  have hd : 0 < dropFactor K Y P :=
    prod_pos fun p h => euler_pos (prime_info.mp (mem_sdiff.mp h).1).1
  have hh := mul_le_mul_of_nonneg_left h₁
    (mul_nonneg hd.le (mul_nonneg hf.le (sq_nonneg (log Y))))
  rw [← prod_sdiff ht] at he
  change log Y ^ 2 * ((∏ p ∈ primes K Y, euler p) * factor K) ≤ 1 at he
  rw [← prod_sdiff hs] at he
  unfold dropFactor at *
  linarith only [hh,mul_le_mul_of_nonneg_left he h₀]

theorem retained_sub {K Y : ℕ} {P : Finset ℕ} (hk : 8 ≤ K) (hy : K ≤ Y)
    (hs : P ⊆ primes K Y) :
    dropFactor K Y P * (factor K * log Y ^ 2) ≤ 2 * total (v ∅) P Y := by
  let F := ∏ p ∈ P, (1+v ∅ p)
  have hp : ∀ p ∈ P, 5 ≤ p := by
    intro p h
    have := (prime_info.mp (hs h)).2.1
    omega
  have hF : 0 ≤ F := by
    apply prod_nonneg
    intro p h
    have := (v_bounds ∅ (hp p h)).1
    linarith
  have hl : 0 < log Y := Real.log_pos (by exact_mod_cast (show 1 < Y by omega))
  have hv : 10 * log Y * F ≤
      (∑ D ∈ P.powerset, mass (v ∅) D * log (modulus D)) +
        10 * log Y * total (v ∅) P Y := by
    have hh : F = ∑ D ∈ P.powerset, mass (v ∅) D := prod_one_add _
    rw [hh,total,small,sum_filter,mul_sum,mul_sum,← sum_add_distrib]
    apply sum_le_sum
    intro D hd
    have hn : 0 ≤ mass (v ∅) D := prod_nonneg fun p h =>
      (v_bounds ∅ (hp p (mem_powerset.mp hd h))).1.le
    split
    · exact le_add_of_nonneg_left (mul_nonneg hn (Real.log_natCast_nonneg _))
    · rename_i h
      have hY : 0 < Y := by omega
      have hb := Real.log_le_log (show 0 < (↑(Y^10 : ℕ):ℝ) by positivity)
        (show (↑(Y^10 : ℕ):ℝ) ≤ modulus D by exact_mod_cast (le_of_not_ge h))
      rw [Nat.cast_pow,Real.log_pow] at hb
      norm_num at hb
      linarith only [mul_le_mul_of_nonneg_left hb hn]
  rw [weighted_sum (v ∅) P (fun p h => ⟨(v_bounds ∅ (hp p h)).1,hp p h⟩)] at hv
  have hc : (∑ p ∈ P, (v ∅ p / (1+v ∅ p)) * log p) ≤ 5*log Y := by
    calc
      _ = ∑ p ∈ P, 2*(log p/p) := by
        apply sum_congr rfl
        intro p h
        have ha : (5:ℝ) ≤ p := by exact_mod_cast hp p h
        have h' : (0:ℝ) < p-2 := by linarith
        simp only [v, notMem_empty, ↓reduceIte]
        field_simp
        ring
      _ ≤ _ := by
        rw [← mul_sum]
        have ht : ∑ p ∈ P, log p/p ≤ 2*log Y :=
          le_trans (sum_le_sum_of_subset_of_nonneg (hs.trans sdiff_subset)
            (fun p _ _ => div_nonneg (Real.log_natCast_nonneg _) (by positivity)))
            (prime_log_bound Y (by omega))
        linarith
  refine (euler_subset hk hy hs).trans ?_
  apply le_of_mul_le_mul_left _ hl
  have hh := mul_le_mul_of_nonneg_left hc hF
  unfold F at *
  linarith only [hv,hh]

theorem sieve_subset {K Y X : ℕ} {P A : Finset ℕ} (hk : 8 ≤ K) (hy : K ≤ Y)
    (hs : P ⊆ primes K Y) (hx : Y^40 ≤ X) (hA : A ⊆ range X)
    (ha : ∀ p ∈ P, (support A p).card + 2 ≤ p) :
    A.card * (dropFactor K Y P * (factor K * log Y ^ 2)) ≤ 4*X := by
  have hp (p) (h : p ∈ P) : 5 ≤ p := by
    have := (prime_info.mp (hs h)).2.1
    omega
  have ht : Tests (v ∅) P (test (v ∅) A) :=
    admissible_aux (fun _ h => (prime_info.mp (hs h)).1) (fun p h => v_bounds ∅ (hp p h))
      (fun p h => cost_bounds (hp p h) (by simpa using ha p h))
  have hd := sieve_bound ht (by omega : 1 ≤ Y) hx hA
    (by intro x h p _;exact if_pos (mem_image.mpr ⟨x,h,rfl⟩))
  linarith only [hd,mul_le_mul_of_nonneg_left (retained_sub hk hy hs)
    (Nat.cast_nonneg (α := ℝ) A.card)]
end A239428.Sift

namespace A239428.Sift
open Nat hiding log
open Finset A239428.Edge A239428.Residues
open Real (log)

def rootAt (p : ℕ) (b : Bool) := if b then (p+1)/2 else 0

def pairPrimes (K Y t : ℕ) := (primes K Y).filter fun p =>
  ∀ b c : Bool, t%p ≠ (rootAt p b + rootAt p c)%p

def pairs (Y t : ℕ) (b c : Bool) := (range (t+1)).filter fun x =>
  Y < x ∧ Y < t-x ∧ gateAt 0 b x ∧ gateAt 0 c (t-x)

theorem rootAt_lt {p : ℕ} (hp : 2 < p) (b : Bool) : rootAt p b < p := by
  unfold rootAt
  split <;> omega

theorem rootAt_avoid {p x : ℕ} {b : Bool} (hp : p.Prime) (hl : 2 < p) (hx : p < x)
    (h : gateAt 0 b x) : x%p ≠ rootAt p b := by
  cases b
  · intro he
    exact not_prime_of_dvd_of_lt (Nat.dvd_iff_mod_eq_zero.mpr he) hp.two_le hx h
  · exact no_root hp hl hx h

theorem pair_roots {K Y t p : ℕ} (hk : 8 ≤ K) (hp : p ∈ pairPrimes K Y t) (b c : Bool) :
    (support (pairs Y t b c) p).card + 2 ≤ p := by
  obtain ⟨h,hc⟩ := mem_filter.mp hp
  obtain ⟨hp',hl,hu⟩ := prime_info.mp h
  have h₀ := Nat.mod_lt t hp'.pos
  have h₁ := rootAt_lt (by omega : 2 < p) b
  have h₂ := rootAt_lt (by omega : 2 < p) c
  apply support_two h₁ (show back p (t%p) (rootAt p c) < p from Nat.mod_lt _ hp'.pos)
  · intro he
    apply hc b c
    rw [he,add_comm]
    exact (back_add h₀ h₂).symm
  intro x hx
  obtain ⟨hx,hxl,hyl,hb,hc⟩ := mem_filter.mp hx
  have ht := mem_range.mp hx
  refine ⟨rootAt_avoid hp' (by omega) (by omega) hb,?_⟩
  intro he
  have hh : rootAt p c + x%p ≡ t-x + x%p [MOD p] := by
    unfold Nat.ModEq
    rw [Nat.add_mod_mod (t-x),Nat.sub_add_cancel (by omega),he]
    exact back_add h₀ h₂
  have hg := Nat.ModEq.add_right_cancel' _ hh
  exact rootAt_avoid hp' (by omega) (by omega) hc
    ((show (t-x)%p = rootAt p c % p from hg.symm).trans (Nat.mod_eq_of_lt h₂))

theorem pair_bound {K Y t : ℕ} (hk : 8 ≤ K) (hy : K ≤ Y) (ht : Y^40 ≤ t+1) (b c : Bool) :
    (pairs Y t b c).card * (dropFactor K Y (pairPrimes K Y t) * (factor K * log Y ^ 2)) ≤
      4*((t+1:ℕ):ℝ) :=
  sieve_subset hk hy (filter_subset ..) ht (filter_subset ..)
    (fun _ h => pair_roots hk h b c)
end A239428.Sift

namespace A239428.Sift
open Nat hiding log
open Finset A239428.Edge A239428.Residues
open Real (log)

theorem event_choice {x : ℕ} (h : event x) : gateAt 0 false x ∨ gateAt 0 true x := by
  simp only [gateAt, Bool.false_eq_true, ↓reduceIte, add_zero]
  have := h.2.1
  tauto

theorem split_pairs (Y n : ℕ) :
    (like n).card + 2 * (mixed n).card ≤
      2*(Y+1) + (pairs Y (n+2) false false).card + (pairs Y (n+2) false true).card +
        (pairs Y (n+2) true false).card + (pairs Y (n+2) true true).card := by
  rw [← aligned_eq,← opposed_card]
  have hd : Disjoint (aligned n) (opposed n) := by
    rw [disjoint_left]
    exact fun _ h h' => (mem_filter.mp h').2.2.2 (mem_filter.mp h).2.2.2
  rw [← card_union_of_disjoint hd]
  let L := range (Y+1)
  let R := L.image (fun y => n+2-y)
  let A := pairs Y (n+2)
  have hs : aligned n ∪ opposed n ⊆
      L ∪ R ∪ A false false ∪ A false true ∪ A true false ∪ A true true := by
    intro x hx
    have hh : x ∈ range (n+3) ∧ event x ∧ event (n+2-x) := by
      rcases mem_union.mp hx with h|h <;> obtain ⟨h,h₁,h₂,_⟩ := mem_filter.mp h <;>
        exact ⟨h,h₁,h₂⟩
    obtain ⟨hr,h₁,h₂⟩ := hh
    have ht := mem_range.mp hr
    simp only [mem_union]
    by_cases hl : x ≤ Y
    · have : x ∈ L := mem_range.mpr (by omega)
      tauto
    by_cases hu : n+2-x ≤ Y
    · have : x ∈ R := mem_image.mpr ⟨n+2-x,mem_range.mpr (by omega),by omega⟩
      tauto
    have ha (b c : Bool) (hb : gateAt 0 b x) (hc : gateAt 0 c (n+2-x)) :
        x ∈ A b c := mem_filter.mpr ⟨hr,by omega,by omega,hb,hc⟩
    rcases event_choice h₁ with h|h <;> rcases event_choice h₂ with g|g <;>
      have := ha _ _ h g <;> tauto
  have hl : L.card = Y+1 := card_range _
  have hr : R.card ≤ L.card := card_image_le
  have ht := card_le_card hs
  have hh := card_union_le L R
  have h₁ := card_union_le (L ∪ R) (A false false)
  have h₂ := card_union_le (L ∪ R ∪ A false false) (A false true)
  have h₃ := card_union_le (L ∪ R ∪ A false false ∪ A false true) (A true false)
  have h₄ := card_union_le (L ∪ R ∪ A false false ∪ A false true ∪ A true false) (A true true)
  unfold A at *
  omega

theorem pointwise_edges {K Y n : ℕ} (hk : 8 ≤ K) (hy : K ≤ Y) (ht : Y^40 ≤ n+3) :
    ((like n).card + 2 * ((mixed n).card:ℝ) - 2*(Y+1)) *
      (dropFactor K Y (pairPrimes K Y (n+2)) * (factor K * log Y ^ 2)) ≤ 16*(n+3) := by
  have hd : 0 < dropFactor K Y (pairPrimes K Y (n+2)) :=
    prod_pos fun p h => euler_pos (prime_info.mp (mem_sdiff.mp h).1).1
  have hf := factor_pos K
  have hh := Nat.cast_le (α := ℝ) |>.mpr (split_pairs Y n)
  have hb := pair_bound (t := n+2) hk hy ht
  have hu := mul_le_mul_of_nonneg_right hh
    (show 0 ≤ dropFactor K Y (pairPrimes K Y (n+2)) * (factor K * log Y ^ 2) by positivity)
  push_cast at hu hb
  linarith only [hu,hb false false,hb false true,hb true false,hb true true]
end A239428.Sift

namespace A239428.Sift
open Nat hiding log
open Finset A239428.Edge
open Real (log)

def discriminant (t : ℕ) := 2*t*(2*t-1)*(2*t-2)

theorem discr_pos {t : ℕ} (ht : 2 ≤ t) : 0 < discriminant t := by
  unfold discriminant
  exact Nat.mul_pos (Nat.mul_pos (by omega) (by omega)) (by omega)

theorem twice_root {p : ℕ} (hp : p.Prime) (hl : 2 < p) (b : Bool) :
    2 * rootAt p b ≡ (if b then 1 else 0) [MOD p] := by
  cases b
  · exact Nat.ModEq.refl 0
  · have := hp.eq_two_or_odd
    change 2*((p+1)/2) % p = 1 % p
    rw [show 2*((p+1)/2) = 1+p by omega,Nat.add_mod_right]

theorem omitted_subset {K Y t : ℕ} (hk : 8 ≤ K) (ht : 2 ≤ t) :
    primes K Y \ pairPrimes K Y t ⊆ (discriminant t).primeFactors := by
  intro p h
  obtain ⟨hp,he⟩ := mem_sdiff.mp h
  obtain ⟨hp',hl,_⟩ := prime_info.mp hp
  refine mem_primeFactors.mpr ⟨hp',?_,(discr_pos ht).ne'⟩
  simp only [pairPrimes,mem_filter,hp,true_and] at he
  push Not at he
  obtain ⟨b,c,he⟩ := he
  have he' : t ≡ rootAt p b + rootAt p c [MOD p] := he
  have hh := he'.mul_left 2
  rw [mul_add] at hh
  have hh' := hh.trans ((twice_root hp' (by omega) b).add (twice_root hp' (by omega) c))
  have hd := (Nat.modEq_iff_dvd' (by split_ifs <;> omega :
    (if b then 1 else 0)+(if c then 1 else 0) ≤ 2*t)).mp hh'.symm
  unfold discriminant
  cases b <;> cases c <;> norm_num at hd
  · exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left hd _) _
  · exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right hd _) _
  · exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right hd _) _
  · exact dvd_mul_of_dvd_right hd _

theorem primes_card_log {u : ℕ} (hu : 0 < u) : u.primeFactors.card ≤ Nat.log 2 u := by
  apply Nat.le_log_of_pow_le (by decide)
  have hh : (∏ _ ∈ u.primeFactors, 2) ≤ ∏ p ∈ u.primeFactors, p :=
    prod_le_prod' fun p h => (mem_primeFactors.mp h).1.two_le
  rw [prod_const] at hh
  exact hh.trans (Nat.le_of_dvd hu (prod_primeFactors_dvd _))

theorem drop_half {K Y t : ℕ} (hk : 8 ≤ K) (ht : 2 ≤ t)
    (hl : 8 * Nat.log 2 (discriminant t) ≤ K) :
    1/2 ≤ dropFactor K Y (pairPrimes K Y t) := by
  let D := primes K Y \ pairPrimes K Y t
  have hc : D.card ≤ Nat.log 2 (discriminant t) :=
    (card_le_card (omitted_subset hk ht)).trans (primes_card_log (discr_pos ht))
  have hb : (8:ℝ) * D.card ≤ K := by exact_mod_cast (show 8 * D.card ≤ K by omega)
  have hK : (0:ℝ) < K := by exact_mod_cast (show 0 < K by omega)
  have hr : ∑ p ∈ D, 4/(p:ℝ) ≤ 1/2 := by
    calc
      _ ≤ ∑ _ ∈ D, 4/(K:ℝ) := by
        apply sum_le_sum
        intro p hp
        exact div_le_div_of_nonneg_left (by norm_num) hK
          (by exact_mod_cast (prime_info.mp (mem_sdiff.mp hp).1).2.1.le)
      _ ≤ _ := by
        rw [sum_const,nsmul_eq_mul,← mul_div_assoc,div_le_iff₀ hK]
        linarith
  have hp : ∀ p ∈ D, p.Prime := fun _ h => (prime_info.mp (mem_sdiff.mp h).1).1
  have he := euler_drop hp
  rw [prod_pow] at he
  have hf : 0 < ∏ p ∈ D, euler p := prod_pos fun p h => euler_pos (hp p h)
  change 1/2 ≤ ∏ p ∈ D, euler p
  nlinarith

theorem uniform_edges {K Y n : ℕ} (hk : 8 ≤ K) (hy : K ≤ Y) (ht : Y^40 ≤ n+3)
    (hl : 8 * Nat.log 2 (discriminant (n+2)) ≤ K) :
    ((like n).card + 2 * ((mixed n).card:ℝ) - 2*(Y+1)) *
      (factor K * log Y ^ 2) ≤ 32*(n+3) := by
  have hu := pointwise_edges hk hy ht
  have hd := drop_half (Y := Y) hk (by omega : 2 ≤ n+2) hl
  have hf := factor_pos K
  by_cases h : 0 ≤ (like n).card + 2 * ((mixed n).card:ℝ) - 2*(Y+1)
  · linarith only [hu,mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hd
      (show 0 ≤ factor K * log Y ^ 2 by positivity)) h]
  · exact (mul_nonpos_of_nonpos_of_nonneg (le_of_not_ge h) (by positivity)).trans (by positivity)
end A239428.Sift

namespace A239428.Sift
open Nat hiding log
open Finset
open Real (log)
noncomputable def recip (p : ℕ) := (p:ℝ)⁻¹

theorem mass_harmonic {K : ℕ} {P : Finset ℕ} (hp : ∀ p ∈ P, p.Prime) :
    total recip P K ≤ 1 + 10 * log K := by
  have hi : Set.InjOn modulus (small P K) := by
    intro D hd E he hh
    have h₁ := mem_powerset.mp (mem_filter.mp hd).1
    have h₂ := mem_powerset.mp (mem_filter.mp he).1
    have hh' := congrArg Nat.primeFactors hh
    unfold modulus at hh'
    rwa [primeFactors_prod (fun p h => hp p (h₁ h)),primeFactors_prod (fun p h => hp p (h₂ h))] at hh'
  have hs : (small P K).image modulus ⊆ Icc 1 (K^10) := by
    intro i h
    obtain ⟨D,hd,rfl⟩ := mem_image.mp h
    have hd' := mem_powerset.mp (mem_filter.mp hd).1
    exact mem_Icc.mpr ⟨modulus_pos (fun p h => hp p (hd' h)),(mem_filter.mp hd).2⟩
  calc
    _ = ∑ i ∈ (small P K).image modulus, (i:ℝ)⁻¹ := by
      rw [sum_image hi]
      simp [total,mass,recip,modulus]
    _ ≤ ∑ i ∈ Icc 1 (K^10), (i:ℝ)⁻¹ :=
      sum_le_sum_of_subset_of_nonneg hs (by intros; positivity)
    _ = (harmonic (K^10) : ℝ) := by simp [harmonic_eq_sum_Icc]
    _ ≤ _ := by
      have h := harmonic_le_one_add_log (K^10)
      rw [Nat.cast_pow,Real.log_pow] at h
      norm_num at h
      exact h

theorem recip_bound {K : ℕ} (hk : 8 ≤ K) :
    ∏ p ∈ primes 8 K, (1+recip p) ≤ 2*(1+10*log K) := by
  let P := primes 8 K
  let F := ∏ p ∈ P, (1+recip p)
  have hp : ∀ p ∈ P, 5 ≤ p := by
    intro p h
    have := (prime_info.mp h).2.1
    omega
  have hr (p) (h : p ∈ P) : 0 < recip p := by
    have := hp p h
    unfold recip
    positivity
  have hF : 0 ≤ F := prod_nonneg fun p h => add_nonneg zero_le_one (hr p h).le
  have hl : 0 < log K := Real.log_pos (by exact_mod_cast (show 1 < K by omega))
  have hv : 10 * log K * F ≤
      (∑ D ∈ P.powerset, mass recip D * log (modulus D)) +
        10 * log K * total recip P K := by
    have hh : F = ∑ D ∈ P.powerset, mass recip D := prod_one_add _
    rw [hh,total,small,sum_filter,mul_sum,mul_sum,← sum_add_distrib]
    apply sum_le_sum
    intro D hd
    have hn : 0 ≤ mass recip D := prod_nonneg fun p h =>
      (hr p (mem_powerset.mp hd h)).le
    split
    · exact le_add_of_nonneg_left (mul_nonneg hn (Real.log_natCast_nonneg _))
    · rename_i h
      have hK : 0 < K := by omega
      have hb := Real.log_le_log (show 0 < (↑(K^10 : ℕ):ℝ) by positivity)
        (show (↑(K^10 : ℕ):ℝ) ≤ modulus D by exact_mod_cast (le_of_not_ge h))
      rw [Nat.cast_pow,Real.log_pow] at hb
      norm_num at hb
      linarith only [mul_le_mul_of_nonneg_left hb hn]
  rw [weighted_sum recip P (fun p h => ⟨hr p h,hp p h⟩)] at hv
  have hc : (∑ p ∈ P, (recip p / (1+recip p)) * log p) ≤ 2*log K := by
    refine le_trans ?_ (prime_log_bound K (by omega))
    apply le_trans _ (sum_le_sum_of_subset_of_nonneg (show P ⊆ K.primesLE from sdiff_subset)
      (f := fun p : ℕ => log p / (p:ℝ))
      (fun p _ _ => div_nonneg (Real.log_natCast_nonneg _) (by positivity)))
    apply sum_le_sum
    intro p h
    rw [div_eq_mul_inv (log p),mul_comm (log p)]
    exact mul_le_mul_of_nonneg_right (div_le_self (hr p h).le
      (le_add_of_nonneg_right (hr p h).le)) (Real.log_natCast_nonneg p)
  have hh := mul_le_mul_of_nonneg_left hc hF
  have ht := mass_harmonic (K := K) (P := P) (fun _ h => (prime_info.mp h).1)
  change F ≤ _
  apply le_of_mul_le_mul_left _ hl
  unfold F at *
  linarith only [hv,hh,mul_le_mul_of_nonneg_left ht hl.le,
    mul_nonneg hl.le (show 0 ≤ ∏ p ∈ P, (1+recip p) from hF)]
end A239428.Sift

namespace A239428.Sift
open Nat hiding log
open Finset A239428.Edge
open Real (log)

theorem telescope {K : ℕ} (hk : 1 ≤ K) :
    ∏ p ∈ Icc 2 K, (1 - (p:ℝ)⁻¹ ^ 2) = ((K:ℝ)+1)/(2*K) := by
  induction K, hk using Nat.le_induction with
  | base => norm_num
  | succ K h ih =>
    rw [prod_Icc_succ_top (by omega),ih,Nat.cast_succ]
    have hh : (0:ℝ) < K := by exact_mod_cast h
    field_simp
    ring

theorem factor_lower {K : ℕ} (hk : 8 ≤ K) :
    factor 8 ≤ 16 * (1+10 * log K)^2 * factor K := by
  let P := primes 8 K
  have hp : P ⊆ Icc 2 K := by
    intro p h
    obtain ⟨_,h₁,h₂⟩ := prime_info.mp h
    exact mem_Icc.mpr ⟨by omega,h₂⟩
  have hs : 1/2 ≤ ∏ p ∈ P, (1 - (p:ℝ)⁻¹ ^ 2) := by
    apply le_trans _ (prod_le_prod_of_subset_of_le_one hp _ _)
    · rw [telescope (by omega)]
      have h : (0:ℝ) < K := by exact_mod_cast (show 0 < K by omega)
      rw [le_div_iff₀ (by positivity : 0 < 2*(K:ℝ))]
      linarith
    · intro i hi
      have h : (1:ℝ) ≤ i := by exact_mod_cast (show 1 ≤ i by have := mem_Icc.mp hi;omega)
      exact sub_nonneg.mpr (pow_le_one₀ (by positivity) (inv_le_one_of_one_le₀ h))
    · intro i _ _
      exact sub_le_self _ (sq_nonneg _)
  have he : (∏ p ∈ P, (1 - (p:ℝ)⁻¹ ^ 2))^2 =
      (∏ p ∈ P, (1+recip p))^2 * (∏ p ∈ P, euler p) := by
    rw [← prod_pow,← prod_pow,← prod_mul_distrib]
    apply prod_congr rfl
    intro p _
    unfold recip euler
    ring
  have hf : factor K = (∏ p ∈ P, euler p) * factor 8 :=
    (prod_sdiff (primesLE_mono hk) (f := euler)).symm
  have h₀ : 0 ≤ ∏ p ∈ P, (1+recip p) :=
    prod_nonneg (by intros;unfold recip; positivity)
  have h₁ : 0 ≤ ∏ p ∈ P, euler p :=
    prod_nonneg fun _ h => (euler_pos (prime_info.mp h).1).le
  have h₂ := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 1/2) hs 2
  rw [he] at h₂
  have h₃ := h₂.trans (mul_le_mul_of_nonneg_right
    (pow_le_pow_left₀ h₀ (recip_bound hk) 2) h₁)
  rw [hf]
  linarith only [mul_le_mul_of_nonneg_right h₃ (factor_pos 8).le]

theorem explicit_edges {K Y n : ℕ} (hk : 8 ≤ K) (hy : K ≤ Y) (ht : Y^40 ≤ n+3)
    (hl : 8 * Nat.log 2 (discriminant (n+2)) ≤ K) :
    ((like n).card + 2 * ((mixed n).card:ℝ) - 2*(Y+1)) *
      (factor 8 * log Y ^ 2) ≤ 512*(n+3)*(1+10*log K)^2 := by
  have hu := uniform_edges hk hy ht hl
  by_cases h : 0 ≤ (like n).card + 2 * ((mixed n).card:ℝ) - 2*(Y+1)
  · linarith only [mul_le_mul_of_nonneg_right hu (sq_nonneg (1+10*log K)),
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (factor_lower hk)
        (sq_nonneg (log Y))) h]
  · have := factor_pos 8
    exact (mul_nonpos_of_nonpos_of_nonneg (le_of_not_ge h) (by positivity)).trans (by positivity)
end A239428.Sift

namespace A239428.Lag
open OMA.S_oeis_a239428 A239428.Edge Finset

def delay (d : ℕ) (f : ℕ → ℤ) (x : ℕ) := f (x-d)

theorem conv_delay {f : ℕ → ℤ} (hf : f 0 = 0) (g : ℕ → ℤ) (d n : ℕ) :
    conv (delay d f) g (n+d) = conv f g n := by
  induction d with
  | zero => simp [show delay 0 f = f from rfl]
  | succ d ih =>
    have h : delay (d+1) f = shift (delay d f) := by
      funext x
      unfold shift delay
      rw [show x-1-d = x-(d+1) by omega]
    rw [h,← Nat.add_assoc,conv_shift (by simp [delay,hf]),ih]

abbrev up (d k : ℕ) := ¬ (intervalCount (k-d)).Prime ∧ (intervalCount k).Prime
abbrev down (d k : ℕ) := (intervalCount (k-d)).Prime ∧ ¬ (intervalCount k).Prime

def pos (d k : ℕ) : ℤ := if up d k then 1 else 0
def neg (d k : ℕ) : ℤ := if down d k then 1 else 0

def same (n d : ℕ) := (range (n+d+1)).filter fun x =>
  (up d x ∧ up d (n+d-x)) ∨ (down d x ∧ down d (n+d-x))
def opposite (n d : ℕ) := (range (n+d+1)).filter fun x => up d x ∧ down d (n+d-x)

theorem lag_change (d : ℕ) : Q - delay d Q = pos d - neg d := by
  funext k
  simp only [Pi.sub_apply,delay,Q,pos,neg,up,down]
  split_ifs <;> simp_all

theorem same_eq (n d : ℕ) :
    conv (pos d) (pos d) (n+d) + conv (neg d) (neg d) (n+d) = ↑(same n d).card := by
  unfold conv same
  rw [← sum_add_distrib, ← sum_boole]
  apply sum_congr rfl
  intro x hx
  by_cases h₁ : (intervalCount (x-d)).Prime <;>
    by_cases h₂ : (intervalCount x).Prime <;>
    simp [pos,neg,up,down,h₁,h₂]

theorem opposite_eq (n d : ℕ) :
    conv (pos d) (neg d) (n+d) = ↑(opposite n d).card := by
  unfold conv opposite
  rw [← sum_boole]
  apply sum_congr rfl
  intro x hx
  unfold pos neg
  split_ifs <;> simp_all

theorem lag_diff {n d : ℕ} (hd : d ≤ n) :
    ((ordered (n+d)).card : ℤ) + (ordered (n-d)).card - 2 * (ordered n).card =
      (same n d).card - 2 * (opposite n d).card := by
  have h : Q 0 = 0 := by decide
  have hh := congrArg (fun f => conv f f (n+d)) (lag_change d)
  change conv (Q-delay d Q) (Q-delay d Q) (n+d) =
    conv (pos d-neg d) (pos d-neg d) (n+d) at hh
  have hv : conv (delay d Q) Q n = conv Q Q (n-d) := by
    simpa [Nat.sub_add_cancel hd] using conv_delay h Q d (n-d)
  rw [conv_square_sub,conv_square_sub,same_eq,opposite_eq,
    conv_delay h,conv_comm Q (delay d Q) n,hv,conv_comm Q (delay d Q) (n+d),
    conv_delay h,count_conv,count_conv,count_conv] at hh
  exact hh

def pool (n : ℕ) (D : Finset ℕ) := D.biUnion (opposite n)

theorem pool_sub (n : ℕ) (D : Finset ℕ) : pool n D ⊆ ordered n := by
  intro x hx
  obtain ⟨d,_,hd⟩ := mem_biUnion.mp hx
  obtain ⟨_,⟨_,h₁⟩,h₂,_⟩ := mem_filter.mp hd
  rw [show n+d-x-d = n-x by omega] at h₂
  exact mem_ordered.mpr ⟨h₁,h₂⟩

theorem obstruction_all {i : ℕ} (hi : 53 ≤ i) (ha : a i ≤ 1) :
    ∃ n > 1000001, (∀ D, (pool n D).card ≤ 2) ∧
      ∀ d, 1 ≤ d → d + 53 ≤ n → 2 * (opposite n d).card < (same n d).card := by
  let T : Set ℕ := {v | ∃ k ≥ 53, (ordered k).card = v}
  have hm : (ordered i).card ∈ T := ⟨i, hi, rfl⟩
  let s := sInf T
  have hs : s ≤ 2 := (Nat.sInf_le hm).trans (ordered_small ha)
  have hmin : ∀ j ≥ 53, s ≤ (ordered j).card :=
    fun j hj => Nat.sInf_le (show (ordered j).card ∈ T from ⟨j,hj,rfl⟩)
  have hex : ∃ k, 53 ≤ k ∧ (ordered k).card = s := Nat.sInf_mem ⟨_,hm⟩
  let n := Nat.find hex
  have hn : 53 ≤ n ∧ (ordered n).card = s := Nat.find_spec hex
  refine ⟨n,?_,fun D => (card_le_card (pool_sub n D)).trans (hn.2.le.trans hs),?_⟩
  · by_contra! hu
    have := ordered_large (Seg.through_million hn.1 hu)
    omega
  intro d hd hu
  have hc : (ordered (n-d)).card ≠ s :=
    fun h => Nat.find_min hex (show n-d < n by omega) ⟨by omega,h⟩
  have h₁ := hmin (n-d) (by omega)
  have h₂ := hmin (n+d) (by omega)
  have h₃ := lag_diff (by omega : d ≤ n)
  omega

theorem reduce_lags
    (h : ∀ n > 1000001, (∃ D, 2 < (pool n D).card) ∨
      ∃ d, 1 ≤ d ∧ d+53 ≤ n ∧ (same n d).card ≤ 2 * (opposite n d).card) :
    (∀ n : ℕ, 9 < n → 0 < a n) ∧
    (∀ n : ℕ, 1 ≤ n → (a n = 1 ↔ n ∈ ([8, 10, 11, 26, 33, 50, 52] : List ℕ))) := by
  apply reduction.mpr
  intro i hi
  by_contra! ha
  obtain ⟨n,hn,h₁,h₂⟩ := obstruction_all hi ha
  rcases h n hn with ⟨D,hD⟩ | ⟨d,hd,hu,he⟩
  · exact hD.not_ge (h₁ D)
  · exact he.not_gt (h₂ d hd hu)
end A239428.Lag

namespace A239428.Lag
open Finset

theorem telescope_diff (C : ℕ → ℤ) {n d : ℕ} (hd : d ≤ n) :
    (∑ i ∈ range d, ∑ j ∈ range (2*i+1),
      (C (n-i+j+1) + C (n-i+j-1) - 2*C (n-i+j))) =
      C (n+d) + C (n-d) - 2*C n := by
  induction d with
  | zero => simp;ring
  | succ d ih =>
    let F (j : ℕ) := C (n-d+j) - C (n-d+j-1)
    have he : (∑ j ∈ range (2*d+1),
        (C (n-d+j+1) + C (n-d+j-1) - 2*C (n-d+j))) = F (2*d+1) - F 0 := by
      rw [← sum_range_sub F]
      apply sum_congr rfl
      intro j _
      unfold F
      rw [← Nat.add_assoc, Nat.add_sub_cancel]
      ring
    rw [sum_range_succ,ih (by omega),he]
    unfold F
    rw [Nat.add_zero (n-d),show n-d+(2*d+1) = n+(d+1) by omega,
      show n+(d+1)-1=n+d by omega,show n-d-1=n-(d+1) by omega]
    ring
end A239428.Lag
