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
end A239428.Seg

namespace A239428.Batch
open Nat OMA.S_oeis_a239428 Seg
variable {w B C m j k i : ℕ}


def pack (w : ℕ) (f : ℕ → ℕ) : ℕ → ℕ
  | 0 => 0
  | j+1 => pack w f j ||| ((f j &&& (2^w-1)) <<< (w*j))

def expand (w s : ℕ) := (s <<< w) - s

theorem pack_end (w : ℕ) (f : ℕ → ℕ) (m : ℕ) (hi : w*m ≤ i) :
    (pack w f m).testBit i = false := by
  induction m with
  | zero => simp [pack]
  | succ j ih =>
    rw [Nat.mul_succ] at hi
    simp [pack,ih (by omega),show ¬i-w*j < w by omega]

theorem read_pack (f : ℕ → ℕ) (hj : j < m) (hk : k < w) :
    (pack w f m).testBit (w*j+k) = (f j).testBit k := by
  induction m with
  | zero => omega
  | succ n ih =>
    rcases eq_or_lt_of_le (Nat.le_of_lt_succ hj) with rfl|hl
    · rw [pack,testBit_or,pack_end _ _ _ (by omega)]
      simp [hk]
    · have h := Nat.mul_le_mul_left w hl
      rw [Nat.mul_succ] at h
      simp [pack,ih hl,show ¬w*j+k ≥ w*n by omega]

theorem pack_add (w : ℕ) (f : ℕ → ℕ) (j : ℕ) :
    pack w f (j+1) = pack w f j + (f j &&& (2^w-1)) * 2^(w*j) := by
  have h : pack w f j < 2^(w*j) :=
    Nat.lt_pow_two_of_testBit _ fun _ hi => pack_end w f j hi
  rw [pack,Nat.shiftLeft_eq,add_comm,mul_comm, Nat.two_pow_add_eq_or_of_lt h, Nat.or_comm]

end A239428.Batch

namespace A239428.Batch
open Nat OMA.S_oeis_a239428 Seg
variable {w B C m j k i : ℕ}


def units (w m : ℕ) := pack w (fun _ => 1) m

theorem units_at (hw : 0 < w) (hj : j < m) : (units w m).testBit (w*j) = true := by
  simpa [units] using read_pack (fun _ => 1) hj hw

theorem units_only (hw : 0 < w) (h : (units w m).testBit i = true) :
    ∃ j < m, i = w*j := by
  by_cases hi : m ≤ i/w
  · rw [units,pack_end _ _ _ (by rw [mul_comm];exact (Nat.le_div_iff_mul_le hw).mp hi)] at h
    contradiction
  have he : i = w*(i/w)+i%w := (Nat.div_add_mod i w).symm
  have hh := read_pack (fun _ => 1) (lt_of_not_ge hi) (Nat.mod_lt i hw)
  rw [← he] at hh
  rw [units,hh,show (1:ℕ)=2^0 by rfl,Nat.testBit_two_pow] at h
  have : 0 = i%w := of_decide_eq_true h
  exact ⟨_,lt_of_not_ge hi,by omega⟩

def Pins (w m s : ℕ) := ∀ i, s.testBit i = true → (units w m).testBit i = true

theorem pins_eq {s : ℕ} (hw : 0 < w) (hs : Pins w m s) :
    s = pack w (fun j => (s.testBit (w*j)).toNat) m := by
  apply Nat.eq_of_testBit_eq
  intro i
  by_cases hi : m ≤ i/w
  · have hh : w*m ≤ i := by rw [mul_comm];exact (Nat.le_div_iff_mul_le hw).mp hi
    rw [pack_end _ _ _ hh]
    exact Bool.eq_false_iff.mpr fun h => Bool.noConfusion ((hs _ h).symm.trans (pack_end _ _ _ hh))
  have he : i = w*(i/w)+i%w := (Nat.div_add_mod i w).symm
  have hh := read_pack (fun j => (s.testBit (w*j)).toNat) (lt_of_not_ge hi) (Nat.mod_lt i hw)
  rw [← he] at hh
  rw [hh]
  by_cases h : i%w = 0
  · rw [h,add_zero] at he
    rw [h,← he]
    cases s.testBit i <;> decide
  · have hn : (units w m).testBit i = false := by
      unfold units
      have hc := read_pack (fun _ => 1) (lt_of_not_ge hi) (Nat.mod_lt i hw)
      rw [← he] at hc
      rw [hc,show (1:ℕ)=2^0 by rfl,Nat.testBit_two_pow]
      simp [Ne.symm h]
    have hf : s.testBit i = false := Bool.eq_false_iff.mpr fun hh =>
      Bool.noConfusion ((hs _ hh).symm.trans hn)
    rw [hf]
    symm
    apply Nat.testBit_lt_two_pow
    have := Nat.lt_two_pow_self (n:=i%w)
    cases s.testBit (w*(i/w)) <;> simp; omega

end A239428.Batch

namespace A239428.Batch
open Nat OMA.S_oeis_a239428 Seg
variable {w B C m j k i : ℕ}


theorem expand_pack (hw : 0 < w) (f : ℕ → Bool) :
    expand w (pack w (fun j => (f j).toNat) m) =
      pack w (fun j => if f j then 2^w-1 else 0) m := by
  have h : 1 < 2^w := (show 1 ≤ w from hw).trans_lt Nat.lt_two_pow_self
  unfold expand
  rw [Nat.shiftLeft_eq,← Nat.mul_sub_one]
  induction m with
  | zero => simp [pack]
  | succ m ih =>
    rw [pack_add,pack_add,add_mul,ih]
    cases f m
    · simp
    · simp only [Bool.toNat_true,if_true,Nat.and_self,Nat.and_two_pow_sub_one_eq_mod,
        Nat.mod_eq_of_lt h,one_mul]
      rw [mul_comm (2^(w*m))]

theorem expand_bit {s : ℕ} (hj : j < m) (hk : k < w) (hs : Pins w m s) :
    (expand w s).testBit (w*j+k) = s.testBit (w*j) := by
  have hw : 0 < w := by omega
  conv_lhs => rw [pins_eq hw hs,expand_pack hw (fun j => s.testBit (w*j)),read_pack _ hj hk]
  cases s.testBit (w*j) <;> simp [hk]

theorem pins_mask (w m x : ℕ) : Pins w m (x &&& units w m) := by
  intro i hi
  rw [testBit_and,Bool.and_eq_true] at hi
  exact hi.2

theorem pins_xor {x y : ℕ} (hx : Pins w m x) (hy : Pins w m y) : Pins w m (x ^^^ y) := by
  intro i hi
  rw [testBit_xor] at hi
  cases h : x.testBit i
  · exact hy _ (by simpa [h] using hi)
  · exact hx _ h

theorem pins_and {x : ℕ} (y : ℕ) (hx : Pins w m x) : Pins w m (x &&& y) := by
  intro i hi
  rw [testBit_and,Bool.and_eq_true] at hi
  exact hx _ hi.1

end A239428.Batch

namespace A239428.Batch
open Nat OMA.S_oeis_a239428 Seg
variable {w B C m j k i : ℕ}



def move (up dn eq q : ℕ) :=
  (up &&& (q >>> 1)) ||| (dn &&& (q <<< 1)) ||| (eq &&& q)

def shift (B u x y q : ℕ) :=
  let z := x &&& y
  let up := expand (2*B+1) (y ^^^ z)
  let dn := expand (2*B+1) (x ^^^ z)
  let eq := expand (2*B+1) (u ^^^ (x ^^^ y))
  move up dn eq q

def Tape (B j t v q : ℕ) (P : ℕ → Prop) :=
  ∀ d, t ≤ d → d+t ≤ 2*B → q.testBit ((2*B+1)*j+d) = true → P (v+d-B)

variable {t v v' q x y : ℕ} {P : ℕ → Prop}

theorem shift_tape (hj : j < m) (ht : Tape B j t v q P)
    (hx : Pins (2*B+1) m x) (hy : Pins (2*B+1) m y)
    (hv : v' + (x.testBit ((2*B+1)*j)).toNat = v + (y.testBit ((2*B+1)*j)).toNat) :
    Tape B j (t+1) v' (shift B (units (2*B+1) m) x y q) P := by
  intro d hd hu h
  have hk : d < 2*B+1 := by omega
  have hz := pins_and y hx
  have he : Pins (2*B+1) m (units (2*B+1) m) := fun _ h => h
  simp only [shift,move,testBit_or,testBit_and,expand_bit hj hk (pins_xor hy hz),
    expand_bit hj hk (pins_xor hx hz),expand_bit hj hk (pins_xor he (pins_xor hx hy)),
    testBit_xor,units_at (by omega : 0 < 2*B+1) hj,
    testBit_shiftRight,testBit_shiftLeft] at h
  have ha := ht (d+1) (by omega) (by omega)
  have hb := ht (d-1) (by omega) (by omega)
  have hc := ht d (by omega) (by omega)
  have h₁ : 1+((2*B+1)*j+d) = (2*B+1)*j+(d+1) := by omega
  have h₂ : (2*B+1)*j+d-1 = (2*B+1)*j+(d-1) := by omega
  cases h₃ : x.testBit ((2*B+1)*j) <;> cases h₄ : y.testBit ((2*B+1)*j) <;>
    simp [h₁,h₂,h₃,h₄,show (2*B+1)*j+d ≥ 1 by omega] at h hv
  · rw [hv]; exact hc h
  · rw [hv,show v+1+d = v+(d+1) by omega]; exact ha h
  · rw [show v'+d=v+(d-1) by omega];exact hb h
  · rw [hv];exact hc h

theorem tape_center (ht : Tape B j t v q P) (hb : t ≤ B)
    (hq : q.testBit ((2*B+1)*j+B) = true) : P v := by
  simpa using ht B hb (by omega) hq

end A239428.Batch

namespace A239428.Batch
open Nat OMA.S_oeis_a239428 Seg
variable {w B C m j k i : ℕ}


def read (w m a d : ℕ) := (a >>> d) &&& units w m

def mark (B m q t : ℕ) := read (2*B+1) m q B <<< t

theorem read_bit (a d : ℕ) (hw : 0 < w) (hj : j < m) :
    (read w m a d).testBit (w*j) = a.testBit (w*j+d) := by
  simp only [read,testBit_and,units_at hw hj,Bool.and_true,testBit_shiftRight,add_comm d]

theorem mark_at {t q : ℕ} (hk : k < B) (ht : t < B)
    (h : (mark B m q t).testBit ((2*B+1)*j+k) = true) :
    k=t ∧ q.testBit ((2*B+1)*j+B) = true := by
  rw [mark,testBit_shiftLeft,Bool.and_eq_true,decide_eq_true_eq] at h
  obtain ⟨l,hl,he⟩ := units_only (by omega : 0 < 2*B+1)
    (pins_mask (2*B+1) m (q >>> B) _ h.2)
  have hlj : l = j := by
    rcases lt_trichotomy l j with h'|h'|h'
    · have hh := Nat.mul_le_mul_left (2*B+1) h'
      rw [Nat.mul_succ] at hh
      omega
    · exact h'
    · have hh := Nat.mul_le_mul_left (2*B+1) h'
      rw [Nat.mul_succ] at hh
      omega
  subst l
  have ha := h.2
  rw [he,read_bit _ _ (by omega) hl] at ha
  exact ⟨by omega,ha⟩

def sweep (B m a b : ℕ) : ℕ → ℕ → ℕ → ℕ × ℕ
  | 0, _, r => (r,0)
  | t+1, q, r =>
    let step := B-(t+1)
    let x := read (2*B+1) m a (step+1)
    let y := read (2*B+1) m b (2*step+1)
    let q' := shift B (units (2*B+1) m) x y q
    let r' := shift B (units (2*B+1) m) x y r
    let result := sweep B m a b t q' r'
    (result.1,result.2 ||| mark B m q' step)

def Events (B j i a b : ℕ) :=
  ∀ t < B, (a.testBit ((2*B+1)*j+(t+1)) = true ↔ (i+t+1).Prime) ∧
    (b.testBit ((2*B+1)*j+(2*t+1)) = true ↔ (2*(i+t)+1).Prime)

theorem advance {a b t : ℕ} (hi : 0 < i) (hj : j < m) (he : Events B j i a b)
    (ht : t < B) :
    intervalCount (i+t+1) + ((read (2*B+1) m a (t+1)).testBit ((2*B+1)*j)).toNat =
    intervalCount (i+t) + ((read (2*B+1) m b (2*t+1)).testBit ((2*B+1)*j)).toNat := by
  rw [read_bit _ _ (by omega) hj,read_bit _ _ (by omega) hj]
  have h := step_eq (i+t) (by omega)
  simp only [← (he t ht).1,← (he t ht).2] at h
  cases hx : a.testBit ((2*B+1)*j+(t+1)) <;> cases hy : b.testBit ((2*B+1)*j+(2*t+1)) <;>
    simpa [hx,hy] using h

end A239428.Batch

namespace A239428.Batch
open Nat OMA.S_oeis_a239428 Seg
variable {w B C m j k i : ℕ}


theorem sweep_spec {a b d t q r v : ℕ} (hi : 0 < i) (hj : j < m)
    (he : Events B j i a b) (hd : t+d = B)
    (hq : Tape B j t (intervalCount (i+t)) q Nat.Prime)
    (hr : Tape B j t (intervalCount (i+t)) r (fun z => z=v)) :
    ((sweep B m a b d q r).1.testBit ((2*B+1)*j+B) = true → intervalCount (i+B)=v) ∧
    ∀ k < B, (sweep B m a b d q r).2.testBit ((2*B+1)*j+k) = true →
      (intervalCount (i+k+1)).Prime := by
  induction d generalizing t q r with
  | zero =>
    have ht : t = B := by omega
    subst t
    exact ⟨tape_center (P:=fun z => z=v) hr le_rfl,fun k _ h => by simp [sweep] at h⟩
  | succ d ih =>
    let x := read (2*B+1) m a (t+1)
    let y := read (2*B+1) m b (2*t+1)
    have hx : Pins (2*B+1) m x := pins_mask _ _ _
    have hy : Pins (2*B+1) m y := pins_mask _ _ _
    have hv := advance hi hj he (show t < B by omega)
    have hq' := shift_tape hj hq hx hy hv
    have hr' := shift_tape hj hr hx hy hv
    have hh := ih (t:=t+1) (by omega) hq' hr'
    rw [sweep,show B-(d+1)=t by omega]
    refine ⟨hh.1,?_⟩
    intro k hk h
    rw [testBit_or,Bool.or_eq_true] at h
    rcases h with h|h
    · exact hh.2 k hk h
    · obtain ⟨rfl,hh⟩ := mark_at hk (show t < B by omega) h
      exact tape_center hq' (by omega) hh

def seed (B C j : ℕ) := B + ((C &&& (2^20-1)) + (((C >>> 20) &&& (2^20-1))*j)/1024 +
  ((C >>> (40+9*j)) &&& 511))

def label (B C j : ℕ) :=
  if seed B C j - B ≤ seed B C (j+1) then 1 <<< (seed B C (j+1)-(seed B C j-B)) else 0


theorem seed_ge (B C j : ℕ) : B ≤ seed B C j := Nat.le_add_right ..

theorem label_spec {d : ℕ} (h : (label B C j).testBit d = true) :
    seed B C j+d-B = seed B C (j+1) := by
  have := seed_ge B C j
  unfold label at h
  split at h
  · rw [Nat.one_shiftLeft,testBit_two_pow,decide_eq_true_eq] at h
    omega
  · simp at h

end A239428.Batch

namespace A239428.Batch
open Nat OMA.S_oeis_a239428 Seg
variable {w B C m j k i : ℕ}


def process (B m C p a b : ℕ) :=
  let q := pack (2*B+1) (fun j => p >>> (seed B C j-B)) m
  let r := pack (2*B+1) (label B C) m
  sweep B m a b B q r

def test (B m C p a b : ℕ) :=
  let result := process B m C p a b
  let s := pack B (fun j => result.2 >>> ((2*B+1)*j)) m
  (read (2*B+1) m result.1 B == units (2*B+1) m,s)

def SoundPrime (p : ℕ) := ∀ k, p.testBit k = true → k.Prime

theorem lane {p a b : ℕ} (hi : 0 < i) (hj : j < m)
    (he : Events B j i a b) (hp : SoundPrime p)
    (hc : intervalCount i = seed B C j)
    (ht : (test B m C p a b).1 = true) :
    intervalCount (i+B)=seed B C (j+1) ∧
    ∀ k < B, (test B m C p a b).2.testBit (B*j+k) = true →
      (intervalCount (i+k+1)).Prime := by
  let q := pack (2*B+1) (fun l => p >>> (seed B C l-B)) m
  let r := pack (2*B+1) (label B C) m
  have hq : Tape B j 0 (intervalCount (i+0)) q Nat.Prime := by
    intro d _ hd h
    rw [add_zero,hc,show seed B C j+d-B=seed B C j-B+d by have := seed_ge B C j;omega]
    unfold q at h
    rw [read_pack _ hj (by omega),testBit_shiftRight] at h
    exact hp _ h
  have hr : Tape B j 0 (intervalCount (i+0)) r (fun z => z=seed B C (j+1)) := by
    intro d _ hd h
    unfold r at h
    rw [read_pack _ hj (by omega)] at h
    rw [add_zero,hc]
    exact label_spec h
  have hh := sweep_spec hi hj he (zero_add B) hq hr
  constructor
  · apply hh.1
    change (read (2*B+1) m (process B m C p a b).1 B == units (2*B+1) m) = true at ht
    have hb := congrArg (fun z : ℕ => z.testBit ((2*B+1)*j)) (eq_of_beq ht)
    simp only [read_bit _ _ (by omega : 0 < 2*B+1) hj,units_at (by omega : 0 < 2*B+1) hj] at hb
    exact hb
  · intro k hk h
    change (pack B (fun l => (process B m C p a b).2 >>> ((2*B+1)*l)) m).testBit (B*j+k) = true at h
    rw [read_pack _ hj hk,testBit_shiftRight] at h
    exact hh.2 k hk h

end A239428.Batch

namespace A239428.Batch
open Nat OMA.S_oeis_a239428 Seg
variable {w B C m j k i : ℕ}


def Valid (i s : ℕ) :=
  ∀ k : ℕ, s.testBit k = true → (intervalCount (i+k+1)).Prime

theorem test_spec {p a b : ℕ} (hi : 0 < i) (hb : 0 < B)
    (he : ∀ j < m, Events B j (i+B*j) a b) (hp : SoundPrime p)
    (hc : intervalCount i = seed B C 0)
    (ht : (test B m C p a b).1 = true) :
    intervalCount (i+B*m) = seed B C m ∧ Valid i (test B m C p a b).2 := by
  have hj (j : ℕ) (h : j ≤ m) : intervalCount (i+B*j) = seed B C j := by
    induction j with
    | zero => simpa using hc
    | succ j ih =>
      rw [mul_succ,← add_assoc]
      exact (lane (by omega) (show j < m by omega) (he j (by omega))
        hp (ih (by omega)) ht).1
  refine ⟨hj _ le_rfl,?_⟩
  intro k hk
  have hl : k < B*m := by
    by_contra! h
    change (pack B (fun l => (process B m C p a b).2 >>> ((2*B+1)*l)) m).testBit k = true at hk
    rw [pack_end _ _ _ h] at hk
    contradiction
  have hkm : k/B < m := (Nat.div_lt_iff_lt_mul hb).mpr (by rwa [mul_comm])
  have hd := Nat.div_add_mod k B
  have ht' := (lane (by omega : 0 < i+B*(k/B)) hkm (he _ hkm) hp
    (hj _ hkm.le) ht).2 (k%B) (Nat.mod_lt k hb)
  rw [add_assoc i,hd] at ht'
  exact ht' hk

def p0 := sieve 5000 13 70
def cross (A L : ℕ) : ℕ → ℕ
  | 0 => 0
  | r+1 =>
    let d := r+2
    let q := cross A L r
    if p0.testBit d then q ||| (multiples d (L+d) 21 >>> (A%d)) else q

def chunk (A L : ℕ) := (2^L-1) ^^^ (cross A L 4100 &&& (2^L-1))

def p1 := p0 ||| (chunk 5000 530000 <<< 5000)


theorem p0_spec {d : ℕ} (hd : d < 5000) : p0.testBit d = true ↔ d.Prime :=
  sieve_spec hd (by decide) (by decide)

theorem multiples_mod {A L d : ℕ} (hd : 0 < d) (hl : L+d ≤ 2^21) (hk : k < L) :
    (multiples d (L+d) 21 >>> (A%d)).testBit k = true ↔ d ∣ A+k := by
  have h := Nat.mod_lt A hd
  rw [testBit_shiftRight,multiples_spec (by omega)]
  have he : d ∣ A+k ↔ d ∣ A%d+k := by
    simp only [Nat.dvd_iff_mod_eq_zero,Nat.mod_add_mod]
  rw [he]
  exact ⟨fun ⟨q,_,hq⟩ => ⟨q,hq.symm⟩,fun ⟨q,hq⟩ =>
    ⟨q,by have := Nat.le_mul_of_pos_left q hd;omega,hq.symm⟩⟩

end A239428.Batch

namespace A239428.Batch
open Nat OMA.S_oeis_a239428 Seg
variable {w B C m j k i : ℕ}


variable {A L r : ℕ}

theorem cross_spec (hr : r ≤ 4100) (hl : L+4101 ≤ 2^21) (hk : k < L) :
    (cross A L r).testBit k = true ↔ ∃ d ≤ r+1, d.Prime ∧ d ∣ A+k := by
  induction r with
  | zero =>
    rw [cross,show (0:ℕ).testBit k=false by simp,Bool.false_eq_true,false_iff]
    rintro ⟨d,hd,hp,_⟩
    have := hp.two_le
    omega
  | succ r ih =>
    have hu : (cross A L (r+1)).testBit k = true ↔
        (cross A L r).testBit k = true ∨ (r+2).Prime ∧ r+2 ∣ A+k := by
      rw [cross]
      split
      · rename_i h
        rw [testBit_or,Bool.or_eq_true,multiples_mod (by omega) (by omega) hk,
          and_iff_right ((p0_spec (by omega : r+2 < 5000)).mp h)]
      · rename_i h
        rw [← p0_spec (by omega : r+2 < 5000)]
        simp [h]
    rw [hu,ih (by omega)]
    constructor
    · rintro (⟨d,hd,hp⟩|h)
      · exact ⟨d,by omega,hp⟩
      · exact ⟨_,le_rfl,h⟩
    · rintro ⟨d,hd,hp⟩
      rcases eq_or_lt_of_le hd with rfl|h
      · exact Or.inr hp
      · exact Or.inl ⟨d,by omega,hp⟩

theorem chunk_spec (ha : 5000 ≤ A) (hl : L+4101 ≤ 2^21) (hu : A+L ≤ 4102^2)
    (hk : k < L) :
    (chunk A L).testBit k = true ↔ (A+k).Prime := by
  have he : (cross A L 4100).testBit k = true ↔ ¬(A+k).Prime := by
    rw [cross_spec le_rfl hl hk]
    constructor
    · rintro ⟨d,hd,hp,h⟩
      exact not_prime_of_dvd_of_lt h hp.two_le (by omega)
    · intro h
      have hn := minFac_sq_le_self (show 0 < A+k by omega) h
      have hs : (A+k).minFac ≤ 4101 := by nlinarith
      exact ⟨_,hs,Nat.minFac_prime (by omega),minFac_dvd _⟩
  rw [chunk,testBit_xor,testBit_and,testBit_two_pow_sub_one,decide_eq_true hk]
  cases h : (cross A L 4100).testBit k <;> simp [h] at he ⊢ <;> tauto

theorem outside (hk : ¬k < L) (v : ℕ) :
    ¬ ((2^L-1) ^^^ (v &&& (2^L-1))).testBit k = true := by
  simp [hk]

theorem p1_sound : SoundPrime p1 := by
  intro k h
  rw [p1,testBit_or,Bool.or_eq_true] at h
  rcases h with h|h
  · by_cases hk : k < 5000
    · exact (p0_spec hk).mp h
    · exact (outside hk (composites 5000 13 70) h).elim
  · rw [testBit_shiftLeft,Bool.and_eq_true,decide_eq_true_eq] at h
    by_cases hk : k-5000 < 530000
    · have hh := (chunk_spec (by decide : 5000 ≤ 5000) (by decide) (by decide) hk).mp h.2
      rwa [Nat.add_sub_of_le h.1] at hh
    · obtain ⟨_,hs⟩ := h
      exact (outside hk (cross 5000 530000 4100) hs).elim

end A239428.Batch

namespace A239428.Batch
open Nat OMA.S_oeis_a239428 Seg
variable {w B C m j k i : ℕ}


def sm := 3929296275749774733082393322688615740243730513090837649247915694660965800288462314547084224287756508992680565844371230860969091848313027775749834124279928144856863173983484478577469959676129629625798739150279505378803416628916103691690136126746254092132387985535050520547979736705144874796567857013433074024760294663252260691246276694350911550310994370698197587637648273564834389990201153181751145001844686417137197084561243999434403653353528986544020806965002437070818708834835704090460754073126550236117801979835181773795932082806187611419281447212336822913188125371927735601803084405372872874518639157103756014666268513324507589873410975862373433209608933833190667579953331518024542893568282997586843083847070341890273916510158502784875081765632082235884672094338816819750313537384986326364070382420974124101592263839686543719559058751255572611866373480594047004290291365699044942897429856385935556197330720067797075545542150362702794837166110800768592894090324429714950255751549359591919909025327581858945666398005593903216122120873583380627729313122040901605879606880626246827526711903558186408724295830960787914741937311377234654349201016380055613808072902301715191113737184624664033468944181147415979555701030154866877911075519141386682278858449569092861599736012650490424438878208325092621667925833018806171321602599025959817285331938256

set_option maxRecDepth 24000 in
set_option maxHeartbeats 1500000 in
theorem sm_scan : sm = scan (sieve 9003 14 93) 4499 1 1 0 := by decide +kernel

theorem sm_sound : SoundMask sm := by
  have hp : ∀ k < 9003, (sieve 9003 14 93).testBit k = true ↔ k.Prime :=
    fun _ hk => sieve_spec hk (by decide) (by decide)
  have h := scan_sound (j:=4499) hp (by decide : 1 ≤ 1) (by decide)
    (show SoundMask 0 by intro k hk; simp at hk)
  rw [show intervalCount 1 = 1 by decide] at h
  rw [sm_scan]
  exact h

def rows (s : ℕ) : ℕ → ℕ × ℕ
  | 0 => (0,0)
  | k+1 =>
    let t := rows s k
    if sm.testBit (k+1) then
      let r := s <<< (k+1)
      (t.1 ||| r,t.2 ||| (t.1 &&& r))
    else t


theorem row_at {s : ℕ} (hs : Valid i s) (hi : k ≤ i)
    (hk : sm.testBit k = true) {t : ℕ} (ht : (s <<< k).testBit t = true) :
    k ∈ reps (i+t+1) := by
  rw [testBit_shiftLeft,Bool.and_eq_true,decide_eq_true_eq] at ht
  have h₁ := sm_sound _ hk
  have h₂ := hs _ ht.2
  rw [show i+(t-k)+1 = i+t+1-k by omega] at h₂
  have := pos_of_good h₁
  exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega,by omega⟩,h₁,h₂⟩

end A239428.Batch

namespace A239428.Batch
open Nat OMA.S_oeis_a239428 Seg
variable {w B C m j k i : ℕ}


theorem rows_spec {s : ℕ} (hs : Valid i s) (hi : k ≤ i) (t : ℕ) :
    ((rows s k).1.testBit t = true → ∃ r ≤ k, r ∈ reps (i+t+1)) ∧
    ((rows s k).2.testBit t = true → 1 < a (i+t+1)) := by
  induction k with
  | zero => simp [rows]
  | succ k ih =>
    specialize ih (by omega)
    rw [rows]
    split
    · rename_i hk
      simp only [testBit_or,testBit_and,Bool.or_eq_true,Bool.and_eq_true]
      constructor
      · rintro (h | h)
        · obtain ⟨r,hr,he⟩ := ih.1 h
          exact ⟨r,by omega,he⟩
        · exact ⟨k+1,le_rfl,row_at hs hi hk h⟩
      · rintro (h|⟨h,h'⟩)
        · exact ih.2 h
        obtain ⟨r,hr,he⟩ := ih.1 h
        exact Finset.one_lt_card.mpr ⟨r,he,k+1,row_at hs hi hk h',by omega⟩
    · refine ⟨?_,ih.2⟩
      intro h
      obtain ⟨r,hr,he⟩ := ih.1 h
      exact ⟨r,by omega,he⟩

def lower (i B m : ℕ) :=
  pack (2*B+1) (fun j => chunk i (B*m+1) >>> (B*j)) m

def upper (i B m : ℕ) :=
  pack (2*B+1) (fun j => chunk (2*i) (2*(B*m)+1) >>> (2*(B*j))) m

theorem events_at (hi : 5000 ≤ i) (hl : B*m ≤ 1000000)
    (hu : i+B*m ≤ 8400000) (hj : j < m) :
    Events B j (i+B*j) (lower i B m) (upper i B m) := by
  intro t ht
  have hh := Nat.mul_le_mul_left B hj
  rw [Nat.mul_succ] at hh
  constructor
  · rw [lower,read_pack _ hj (by omega),testBit_shiftRight,
      chunk_spec hi (by omega) (by omega) (by omega)]
    rw [show i+(B*j+(t+1))=i+B*j+t+1 by omega]
  · rw [upper,read_pack _ hj (by omega),testBit_shiftRight,
      chunk_spec (by omega) (by omega) (by omega) (by omega)]
    rw [show 2*i+(2*(B*j)+(2*t+1))=2*(i+B*j+t)+1 by omega]

end A239428.Batch

namespace A239428.Batch
open Nat OMA.S_oeis_a239428 Seg
variable {w B C m j k i : ℕ}


def Verified (i c : ℕ) :=
  intervalCount i = c ∧ ∀ n, 53 ≤ n → n ≤ i+4608 → 1 < a n

theorem start : Verified 50001 4459 := ⟨midpoint,fun _ hl hu => through_100000 hl (by omega)⟩

def certify (i B m C k c d : ℕ) : Bool :=
  let z := test B m C p1 (lower i B m) (upper i B m)
  seed B C 0 == c && seed B C k == d && z.1 &&
    window (rows z.2 4500).2 4500 (B*m-4500) == 2^(B*m-4500)-1

theorem advance_many {c d : ℕ} (hi : 5000 ≤ i) (hb : 0 < B)
    (hl : B*m ≤ 1000000) (hu : i+B*m ≤ 8400000)
    (hk : B*k+4608 ≤ B*m)
    (hc : Verified i c) (ht : certify i B m C k c d = true) :
    Verified (i+B*k) d := by
  let z := test B m C p1 (lower i B m) (upper i B m)
  change (seed B C 0 == c && seed B C k == d && z.1 &&
    window (rows z.2 4500).2 4500 (B*m-4500) == 2^(B*m-4500)-1) = true at ht
  simp only [Bool.and_eq_true,beq_iff_eq] at ht
  obtain ⟨⟨⟨h₀,h₁⟩,hz⟩,hw⟩ := ht
  have hs := hc.1.trans h₀.symm
  have hh := test_spec (by omega : 0 < i) hb (fun _ hj => events_at hi hl hu hj) p1_sound hs hz
  constructor
  · have ht' (j : ℕ) (h : j ≤ m) : intervalCount (i+B*j) = seed B C j := by
      induction j with
      | zero => simpa using hs
      | succ j ih =>
        rw [mul_succ,← add_assoc]
        exact (lane (by omega) (show j < m by omega) (events_at hi hl hu (by omega))
          p1_sound (ih (by omega)) hz).1
    have hm : k ≤ m := le_of_mul_le_mul_left (by omega : B*k ≤ B*m) hb
    exact (ht' _ hm).trans h₁
  intro n hn hn'
  by_cases h : n ≤ i+4608
  · exact hc.2 _ hn h
  have hr := from_window (n:=n-(i+1)) (by omega) (by omega) hw
  have ha := (rows_spec hh.2 (by omega : 4500 ≤ i) _).2 hr
  rwa [show i+(n-(i+1))+1 = n by omega] at ha

def block (i c d k C : ℕ) := certify i 128 1024 C k c d

theorem next {c d : ℕ} (hi : 5000 ≤ i) (hu : i+131072 ≤ 8400000) (hk : k ≤ 988)
    (hc : Verified i c) (ht : block i c d k C = true) :
    Verified (i+128*k) d :=
  advance_many (C:=C) hi (by decide : 0 < 128) (by decide : 128*1024 ≤ 1000000)
    hu (by omega) hc ht

end A239428.Batch

namespace A239428.Batch
open Nat OMA.S_oeis_a239428 Seg
variable {w B C m j k i : ℕ}


open Finset

theorem units_formula (hw : 0 < w) :
    units w m = (2^(w*m)-1)/(2^w-1) := by
  have h : 1 < 2^w := (show 1 ≤ w from hw).trans_lt Nat.lt_two_pow_self
  have he : units w m*(2^w-1)+1 = 2^(w*m) := by
    induction m with
    | zero => simp [units,pack]
    | succ m ih =>
      unfold units at ih ⊢
      rw [pack_add,Nat.and_two_pow_sub_one_eq_mod,Nat.mod_eq_of_lt h,one_mul,
        Nat.mul_succ,pow_add,add_mul,Nat.mul_sub_one (2^(w*m))]
      have hh : 2^(w*m) ≤ 2^(w*m)*2^w := Nat.le_mul_of_pos_right _ (by omega)
      omega
  rw [← he,Nat.add_sub_cancel,Nat.mul_div_cancel _ (by omega)]

theorem pack_count (hw : 0 < w) (f : ℕ → Bool) :
    pack w (fun j => (f j).toNat) m ≡
      ((range m).filter (fun j => f j)).card [MOD 2^w-1] := by
  have h : 1 < 2^w := (show 1 ≤ w from hw).trans_lt Nat.lt_two_pow_self
  induction m with
  | zero => simp [pack,Nat.ModEq]
  | succ m ih =>
    have he : 2^(w*m) ≡ 1 [MOD 2^w-1] := by
      have ht : (2:ℕ)^w ≡ 1 [MOD 2^w-1] := by
        symm
        exact (Nat.modEq_iff_dvd' h.le).mpr (dvd_refl _)
      rw [pow_mul]
      simpa using Nat.ModEq.pow m ht
    rw [pack_add,range_add_one,filter_insert]
    cases f m
    · simpa using ih
    · simp only [Bool.toNat_true,Nat.and_two_pow_sub_one_eq_mod,Nat.mod_eq_of_lt h,
        one_mul,if_true,card_insert_of_notMem (show m ∉ (range m).filter (fun j => f j) by simp)]
      exact ih.add he

def strip (m s r : ℕ) := ((s >>> r) &&& ((2^(32*m)-1)/(2^32-1))) % (2^32-1)

theorem strip_le (m s r : ℕ) :
    strip m s r ≤ ((range m).filter (fun j => s.testBit (32*j+r))).card := by
  let x := read 32 m s r
  have he := pins_eq (by decide : 0<32) (show Pins 32 m x from pins_mask _ _ _)
  have h : x ≡ ((range m).filter (fun j => s.testBit (32*j+r))).card [MOD 2^32-1] := by
    conv_lhs => rw [he]
    have hh := pack_count (m:=m) (by decide : 0<32) (fun j => x.testBit (32*j))
    refine hh.trans ?_
    unfold Nat.ModEq
    apply congrArg (fun z : ℕ => z % (2^32-1))
    congr 1
    apply filter_congr
    intro j hj
    rw [show x.testBit (32*j) = _ from read_bit s r (by decide : 0 < 32) (mem_range.mp hj)]
  unfold strip
  rw [← units_formula (by decide : 0 < 32)]
  exact le_trans (le_of_eq h) (Nat.mod_le ..)

end A239428.Batch

namespace A239428.Batch
open Nat OMA.S_oeis_a239428 Seg
variable {w B C m j k i : ℕ}


open Finset

def tally (m s : ℕ) : ℕ → ℕ
  | 0 => 0
  | r+1 => tally m s r + strip m s r

theorem tally_bound (m s r : ℕ) :
    tally m s r ≤ ∑ u ∈ range r, ((range m).filter (fun j => s.testBit (32*j+u))).card := by
  induction r with
  | zero => simp [tally]
  | succ r ih => rw [tally,sum_range_succ];exact Nat.add_le_add ih (strip_le m s r)

theorem tally_spec {s : ℕ} (hs : Valid i s) (m : ℕ) :
    tally m s 32 ≤ (good i (i+32*m)).card := by
  apply (tally_bound m s 32).trans
  let g := fun u => (range m).filter (fun j => s.testBit (32*j+u))
  rw [← card_sigma (range 32) g]
  apply card_le_card_of_injOn (fun z => i+(32*z.2+z.1)+1)
  · intro z hz
    obtain ⟨hu,hj⟩ := mem_sigma.mp hz
    obtain ⟨hl,hh⟩ := mem_filter.mp hj
    have hu' := mem_range.mp hu
    have hl' := mem_range.mp hl
    exact mem_filter.mpr ⟨mem_Ioc.mpr ⟨by dsimp;omega,by dsimp;omega⟩,hs _ hh⟩
  · rintro ⟨x,y⟩ h ⟨x',y'⟩ h' he
    have hx := mem_range.mp (mem_sigma.mp h).1
    have hx' := mem_range.mp (mem_sigma.mp h').1
    dsimp at he hx hx'
    have : x=x' := by omega
    have : y=y' := by omega
    subst x' y'
    rfl

theorem good_split {b u : ℕ} (hb : b ≤ u) :
    (good 0 u).card = (good 0 b).card + (good b u).card := by
  have he : good 0 u = good 0 b ∪ good b u := by
    unfold good
    rw [← filter_union,Ioc_union_Ioc_eq_Ioc (Nat.zero_le _) hb]
  rw [he,card_union_of_disjoint]
  rw [disjoint_left]
  intro x hx hy
  have h := mem_Ioc.mp (mem_filter.mp hx).1
  have h' := mem_Ioc.mp (mem_filter.mp hy).1
  omega

end A239428.Batch

namespace A239428.Batch
open Nat OMA.S_oeis_a239428 Seg
variable {w B C m j k i : ℕ}


def bits (i C : ℕ) :=
  test 128 1024 C p1 (lower i 128 1024) (upper i 128 1024)

def recordAt (i c d k C v : ℕ) : Bool :=
  block i c d k C && tally (4*k) (bits i C).2 32 == v

def Prefix (i c g : ℕ) := Verified i c ∧ g ≤ (good 0 i).card

theorem first : Prefix 50001 4459 0 := ⟨start,Nat.zero_le _⟩

theorem count_next {c d g v : ℕ} (hi : 5000 ≤ i) (hu : i+131072 ≤ 8400000)
    (hk : k ≤ 988) (hc : Prefix i c g) (ht : recordAt i c d k C v = true) :
    Prefix (i+128*k) d (g+v) := by
  rw [recordAt,Bool.and_eq_true,beq_iff_eq] at ht
  refine ⟨next hi hu hk hc.1 ht.1,?_⟩
  rw [good_split (Nat.le_add_right i (128*k))]
  apply Nat.add_le_add hc.2
  have hh := ht.1
  change (seed 128 C 0 == c && seed 128 C k == d && (bits i C).1 &&
    window (rows (bits i C).2 4500).2 4500 (128*1024-4500) == 2^(128*1024-4500)-1) = true at hh
  simp only [Bool.and_eq_true,beq_iff_eq] at hh
  have he := test_spec (by omega : 0 < i) (by decide : 0 < 128)
    (fun _ hj => events_at hi (by decide : 128*1024 ≤ 1000000) hu hj)
    p1_sound (hc.1.1.trans hh.1.1.1.symm) hh.1.2
  rw [← ht.2,show 128*k=32*(4*k) by omega]
  exact tally_spec he.2 (4*k)

end A239428.Batch

namespace A239428.Batch
open OMA.S_oeis_a239428
set_option maxRecDepth 240000
set_option maxHeartbeats 8000000
set_option Elab.async false

theorem passed {i c d k C v : ℕ} (h : recordAt i c d k C v = true) :
    block i c d k C = true := by
  rw [recordAt,Bool.and_eq_true] at h
  exact h.1

def data50001 : ℕ :=
  55298785454428434034119943450362926602297986634040378871775581887707441969979069390233047504052890408257816622206556388018654564038417900069492732809583228544760507450138755377538705935519495119891458382566924007660648526858705269126920945685182904565383518516905129202648383485731834039353858208313814972726905109105499894126647828756859258939696978681732816921809090638959295589292474775502584859663705591495691978725228481721488999310525157831801689405623888823040505418584651282820428646183223060751346267644594455695339492630471690975548241410598342763299963997752354288817201845433848898482838099601071810469828147639258255418459466393653619456128824966216655595682962011568615279719737436849978744274471747197706661763483014056297306731163146011679647104538174994820701965322937143149108554476703932466995786851593571059546496905050068096566479924738694978052867614093577374681951595001131951455851302352867262646340745794235493659098031088531362750445345806131007017219090088902191654905560089910301134329952713807513665847092959698110744173395357363837379553343126866788087121019144608748374858747097051910313934499424098250470161738055090588090120159278572848596671964509025127236144313079583941851230858714655049881678097059783367184660899294885414123642616258163140680006418406308289243780295379316492037599338208814716120736134142559666578792754643082317721419043700316257164655529918985416000299776749367278467835474212239003007629299787935561363049500558326171005128353862438800873433654098158026160646613636388033238956451758035225254092930279160736646411505201506454592758486062945993995902384919914012275206537096452002243556421793287208703452822450224353746606585512851463539348851793671913718168062849066852136291566763684241760820465998129187626381230178690388526615588055324253753428751958549056064858171945995814075909056128686799726815814139469351352332487192521200114840058538121897476482392082371774493701817322054601484485106858620434318756325086296626353742515303850772411357311230740877692815441226503689306260187234769877490861054923067513167132000475398784449604915541933143531338163743589791251388894429615647370358835484435690338228115535045360412819428446839025970855845529949833118554775177459547289656950453322395912147368976441833994712537075313090348048364029629143218448482733831149547256279879068636747859759773379260202061338990391547799021413801297719611378826552763615698612346575333556292920305240337975359531882233617278022248674852138661402098735973453564885009011631420395125584320016000664679557290271600625240736937942123209905357375189424288737180097833916211097767156381288414016141989954048890152906337036649298232599700016212983491311952759572608122337786634152616623473968834629095875827444697368945275469628261557957940116804898656235

theorem joint50001 : recordAt 50001 4459 14171 988 data50001 13492 = true := by decide +kernel

theorem packet50001 : block 50001 4459 14171 988 data50001 = true :=
  @passed 50001 4459 14171 988 data50001 13492 joint50001

theorem stage176465 : Prefix 176465 14171 13492 :=
  count_next (i:=50001) (k:=988) (c:=4459) (d:=14171) (g:=0) (C:=data50001) (v:=13492)
    (by decide) (by decide) (by decide) first joint50001

def data176465 : ℕ :=
  55300476398547064939154080493406761749721647944160573845387080473660955836457172890354631781788582951466732042672890647374271320027180401395518116316567560448321261244816808907292784701223047725063379886670346082452669875519620369055849669087235257134658049210454124625538443252876463210567627161459299752575689217536532937778285325415228200457673068190895725939830013699513167620909330930664869036677873003829713722326300758536000002546716447298030949901985768106343416527985439189838448181945908273382800435479949667944039897605648961896475844203926406828710510973888840882705189564350938794961161098541802361954033528222417009837564764089151759162239302065570936694350722447099512687464027839034858365537212227432390588885768479630161304329387524258828178946899779668695343798423167261175749106518877765916494870917281472687668523987405918565399349699708132831001193774025446124154297445677298370981716369734629019120415087884515194940192113714507093703386182834033537343005832035200726795479355353802835742215727119783092852291185824777042741101281849256676948985137757433875364978084841700457661798998531621883114749518599816466501304795406958052863472850723657642390731626861654468483162564634569233458435973412618129450383501418411879926191304189897893882450812723590210139809852018573403342249242899586210548617135410306367687489703570256838856744236657045769995941218129403469101730202274133917635157193665267786009883774442269633401897061420245405227312246030800610286819130646023783025574927389367838295344688572516410221955904846951318247767337930999946197064849398024779402544498561291327937937869668031357994659099520894002720973505801111247531138744128507336647770787833592435755344760992172108906743041921193518712096670995478680292258276789566871524317126857048124871498363801628310533763943247120950278903944188392880309567511559184310634563129156142217539771135942865996210225316893202429456401411962943558766207977044980417987685612079126920308970666786472889748102515702661146627111271631220427760862076928546051785665574138192270054620053194658181689473806532124845508765790799749172098881092528373071771151264656810212322312520698529390792537037426121449617402499659134606557318636631398579530661093480904150392439308344937737846622828664993920942589598531205535194712262763491931549061680257869539635860402214814015346193335849959637759343309078237660299163579996942341526343418982897125879216939222257829254016779351120609927137635863382062836482860719536716724145980148936139980976360372450181639874407605142120658534027720126995018699079644943613271349423114958043689984143528627547078968831359588334847680775738834030883737639355538335759767155825969698471742911874940842789567695541931651087253120349531194700177524634643772025248328066479565373524241465488859

theorem joint176465 : recordAt 176465 14171 23310 988 data176465 12637 = true := by decide +kernel

theorem packet176465 : block 176465 14171 23310 988 data176465 = true :=
  @passed 176465 14171 23310 988 data176465 12637 joint176465

theorem stage302929 : Prefix 302929 23310 26129 :=
  count_next (i:=176465) (k:=988) (c:=14171) (d:=23310) (g:=13492) (C:=data176465) (v:=12637)
    (by decide) (by decide) (by decide) stage176465 joint176465

def data302929 : ℕ :=
  55301320202397604173839632377315429962490076717400987831805857684848913091224361452181982710156178524515074445621721488673903099538889978326375725350110908095821817106285705262059959808977641625541325764361821858820419816922253640011859752928243747901321391777624578509634946223182144852770292151510559720478781276765571962185067194285318515018669987022239311063511561868393727418799230189379736774396604199757721065872549188105914988078247370031622641202962702151994503465722989651513310985786323623099392351214571315216592456537348293874908490053844846960915040575933318329669326974090612194968584639665081819185857692134805527973521042572482933257599554311521499067917966772937551143475138323520512122396108532589753484094283285542477832725027397973931021716763946663460231558656825779840065115145318155900692401781751109181526958778780289807186850405548832618092960144547989920256773316494581236981979733073308843209927111474713546626314320276404343477483000598104043039614130904495296583819221637092309544301345122845613742627154452583241632194763617238657811370529579912517832232910584448203227093673297434091187234869547949341703230236318128071720909332658328178004696994311310324875805690091552553479398774434108812745105137594686746215974633319458551124663298535069604329516791399802256029294515665030326818454563812274360906897987863795131200166868825765997196872796332212713263752926212566228542568748048267724084051031664605909735588182980016709684894077620604193412672023335818491041214966812676041439205812872441434633421213630161481381597329909887699567965289651353409219677571508058767634893359431969071138322405672929481909137449814325038357575954799715502444345499709499099089211749561287910479790557574045250088256222001322846837277657958827983124193739127831492134386113383831924631190437193129228552689689521337672491482371313460748791172808397915123431302523704727806034407735996593650253493135176165031802397967347751420103029983353875095671657768010338055954082234810059710598799560783699385978185464053767904626555400798970950789696069028019805322602996917303239871051526839121864558983274001459043864487290278359892379948795126745945828930753288367059965923276044713403125063329656408829567607106655077372115442277386359377928362175547119271909946549935082513489227791881257104230802864631747617724819795867152369193946527828359254618769126104360178369126361713546351662602853429577783601208763065973089338133312666930789223150646012094893627235017240980004084326436147224812687166922510873173520871947060803175297715331257524894099171576848782496940055197835924175344695645237137695590122381607348866367513053291915558926397210465868982406206800785978261875363725688116101925648630162555331613776784043034651950609635612787087136276745719445723584176270903105934

theorem joint302929 : recordAt 302929 23310 32152 988 data302929 11865 = true := by decide +kernel

theorem packet302929 : block 302929 23310 32152 988 data302929 = true :=
  @passed 302929 23310 32152 988 data302929 11865 joint302929

theorem stage429393 : Prefix 429393 32152 37994 :=
  count_next (i:=302929) (k:=988) (c:=23310) (d:=32152) (g:=26129) (C:=data302929) (v:=11865)
    (by decide) (by decide) (by decide) stage302929 joint302929

def data429393 : ℕ :=
  55297523032750208824784868227658014321697519159283256146391930909637024097151670571342914214565332747816053667379886823289784650167135700769864968056751606709400790981425402015107344367990817465694478564306481926603869930873044184427609831687764632938981087127791185314723639605064781759649687115669142285904636910154649190181516339882848770221277270014391645355125140122105655720341172838952789989448030590176034317944744131737840862947283968152263186733722340452004384015511450130234259173994609007685112442555185709249098034643414151846705998732906999528994958405753633329670082461381871128187611660735577748917785910573016447573140291071726444250766261128686792484751815962370048305580206860032229440155821136600510030066878668527652041698906581916722893402195073191251836263584304996166599026882397305424119261476920921112136189530497311454047550747068757309729456040264160578031205791680679470279428655223875051084920080589575476568524269983066072020942001769709598343037333198473717910270761437662083047062931008753029322682724746074903386297228623273883819978866747297096397429439893825409836859810305356705613778647757548065503261172699742540586631159725827387478593905754493148791944612077421142723127378147609968599713270087508532911561053811827936977606846856468554804720527343926874433285786787712625706946531559118125105515337568857342673294326852355966423227464644611874637616904448093389743155965836396794420563003760452184938498551350229557859880733239192296170291489020086303901466342853859502542093690470981596729829381673118794118788890858264300750789394439828135746200001121726793578205222742572136379717310035995854324818750639561746293996319906596179132972477628698021727757445659623029177855071863130741596153763317259462276513239409403042600984328035254231021874959117296266798706931976561229137358448574488669891779666707806199761318441815550308429353259584878234250797437285073771015811437763378465071567766282957700021496793038416335940697326764775026964371180364306792102817469855942290621234594964877634533047174372703330554834483529952903037077644499917327007944202061414332757965353615226143134468961397130297532702075608680363953026015804675975373460246273288723379100346345054336082317780683415812823726217830988440072191921997125929884939641792247064834502667617135558304370445100100702174716108075706062063453863047900936278986294907462815029353234981632163732588198269025804902526599602164802609738446568540212097685276007275075057242894558100582425730190173239115792006691449026175662234031162164865813742671686684291440438975774151492263850586290212666936118238860282584737173308347290120315669733038008975501812440497729869319794738056369336713361655202204103792503263126711761959603682358705263396534448371472039230775703685837270290052172957645848

theorem joint429393 : recordAt 429393 32152 40822 988 data429393 12532 = true := by decide +kernel

theorem packet429393 : block 429393 32152 40822 988 data429393 = true :=
  @passed 429393 32152 40822 988 data429393 12532 joint429393

theorem stage555857 : Prefix 555857 40822 50526 :=
  count_next (i:=429393) (k:=988) (c:=32152) (d:=40822) (g:=37994) (C:=data429393) (v:=12532)
    (by decide) (by decide) (by decide) stage429393 joint429393

def data555857 : ℕ :=
  55300899117271136175589411050450341884023614734841792180714753946346721554440612041723376134638995340864394397138386235683167803082352822234403035659573401466103638385838908380771257239497555253910298232498469060392360756780535194673541405042375077866574105480076587226546726918621059484329254586360875572393288573341771021179258728226053218069664450470068456339028481272963773311092310596600998631949516855465730839445725252703988983832300633303490820413217218534657578039313254592314401649662531476542531687673666403981690011767198571573994843510421448186646939182096744667985077907586766362305477660667023191088984312977613231935552475640219290885130803507814146078599964299943538358560030179107377034840091307871493973060586066786418554637964166732672116885519597405341988066809350903387013476086075275612337860599458206805656821016018574719522211645339500791440654199952135188172425537841984602260922827558003752851181684463014925340080684697575161474906574302648124485730650499472051408488773574741470093809037917026972284044795955999044238511129810741138072809010709360673248368743055749552782710934090773362375294748916122841697231355211457941839985473020345998708385001017748517090997178843268808959686833625352129153944790948638992957816260229705614620603945949848276136113269021453979152374037453526236581778234475494004986386527111857986702415008520333385238877496024394608932849171434373979314191984498811057776126718690679704021439864146634327943960612831451687757951917593825250568314482420116591457432889960392003676334140955038904663453006423657930290746612670363179550225289135125957420839504790120188212765363353623918530009827843406997874989806658126547739754767561578046829949217420770359077632636557009328975394238635248750968191260098740670379244959895163584118131937522138807956011551360665389814844728208307159660692140295896490611375017745513389510008002326708396527138934306830744815841673601173822956477979558724357396802286750934790926107531024407553071794759762619358113474426475807551516275711830901614431958657047600829097223546829067985601613102780290464301952134199331830795995973322185335769679539508924478270714664773608854821260184074766501917653764941117214872467813340343458434258724258106127032587136542098779369361511714618343049167593410482240841096164621084786852681901961264830275731804330040129068173216693860063226039777111700234830376142334927730691553802884810370740234484161268365509623322346143285285210932222062315865850746837583285768186215471788738889571448071510274421616699572447599019252436527502721178191496170023708720374553939727119185878540253010636112089099189220945613141914313651386578752882936055708036744960061089273263942493277756531982451194169688281630196352893417741425573704752153494787162329290113564479073765025684982

theorem joint555857 : recordAt 555857 40822 49353 988 data555857 12056 = true := by decide +kernel

theorem packet555857 : block 555857 40822 49353 988 data555857 = true :=
  @passed 555857 40822 49353 988 data555857 12056 joint555857

theorem stage682321 : Prefix 682321 49353 62582 :=
  count_next (i:=555857) (k:=988) (c:=40822) (d:=49353) (g:=50526) (C:=data555857) (v:=12056)
    (by decide) (by decide) (by decide) stage555857 joint555857

def data682321 : ℕ :=
  55303428925795410126764243435559360878465003182275868668906991631004197037983128275898136960191012586526193713035604373797673755598478966230846812470726614377691770247031945787970207229881922715415055277669661178677822075959715808013114869631854886501222813232582126232286111882238902299264946443738950842542664722443881683233812527436158067476918975040178459228863361503785078185111115369942050115517541403286856224801044923683990941164064424163722714748026934650875464323618738404993990906652308213440714855982350996163425885970675579622640211386860683768032600225686989328865814137731106052264908450874169260726280869367406729009573631548205173162488769473328256869184270477159946111597822739763411363900867276759906251984019613587337915217579603671303226466034241021786338259163099974322370797680650847309203962444477192653776015707139319575670843307335525236188024339419282478954727399369719782660681240602613760651660174863896248442341650812374313578859781979197674614131980850466007747943205876986794296624398266042550261086892069285590539471003382925268179647751986428060726428163842297398448081789140261718786178327124510870567724358622551047357088844694793229127098454654780517206160756597152371307302078198926110958149709937889124873006982285982606193261890531024812671814712915739531578285817928756449956175960023109754837307570348156693736861083025964757249898329645119485752280321818209902632027030499162017667581006846997394610560066629278721069803642682864466377400138588431501011609262565928637284672620691309829839902627264180174461614234646716716745804783940152792708934322908087581645444119423816906808290499512810663003779799882988620829828754561492521658965048718998340649393859892572188624566379487194121655298601027777568220343118760896991333131916688673713135719303273918838799002484953156866011260748683627503535812175389350229156530060128456985114615335641771325478177663473925774287957242548108767466015221375637025286290658362888217047671802407985554715356914239410230788938008898927100631466398027792822867822209521329098396165905398822271613362642481579231471188784748602600853162637301850256206275711018544279717036831074968186298741335578493114880331542545686787616266722614519603408328660183437475469542348419775859225000164801823397646401916309909782358265190356819419130240607159651742561787751784251511135468609425057250905480665167987600310014938488211570941412717741937371425079407301135499320318285117628564458382489455809872617484057959581670085306222735760677155974208881649471507831324415558411463378844377292205389541886061845715007595304550830810839428207851821343770659827022700340218272067497522898472768625878180972845168945530642701182453246075875193066338463804875038072098404804220195301644310770121324102363779772115289705690180392894281

theorem joint682321 : recordAt 682321 49353 57773 988 data682321 12501 = true := by decide +kernel

theorem packet682321 : block 682321 49353 57773 988 data682321 = true :=
  @passed 682321 49353 57773 988 data682321 12501 joint682321

theorem stage808785 : Prefix 808785 57773 75083 :=
  count_next (i:=682321) (k:=988) (c:=49353) (d:=57773) (g:=62582) (C:=data682321) (v:=12501)
    (by decide) (by decide) (by decide) stage682321 joint682321

def data808785 : ℕ :=
  55303010312836980960807983008473677142258017658701673269082218195396035537473544972275926124506047223300567307363236164876384301996751960473070550538323972669838115489484695210550775162040643055079933577377974673693321451178396254520720982152603927661351091447981100059690131693144766932698469158270870610016494985231254779641859642103314260490058254315067260192331792373834718771325921521456960748718850517751107161147692864938972856000577557828109864431788681375582188933508236315317727190297248270346552442635583117045047357924930510418388044469927924304922651362177521051965603722696141211050628563424099058478358882625103215608933716684696474871239978919279050613249814188606676855271790875518394244130664801094413388991262776456957391174352881380771886067809980932407687972529854085668004489722745320036172121545160844901602640520908162791594359788226216485591517584301177793960053530571065548644226657495110102463770951923668017049752836724105519185350546640926633788290825109483418930302671355384408557884139066863217952759979516239206452099649130074699715934233501161291570808800156565010980529289585209256622955951364300960567227050468695637379247858547369730032685652780074688035370119029896667102824370065939431692693652599491603495600622298608828416418004126136375669145343704773448182106672052967942771282174573445665747222260490982693101742171703962503669340497820285808172164602828051251948521087719065696305779412980739010473639130262898143732558692379493106245849038789658064909958734757354949562562593600109289311597096365089150445455868316949643668236643225727923378054303891869722351163750026571825315252345126624625117133328730569392794860150657850011471005409456454073711450885783882335584314780725087811573185207279569115051596531961803784679888002482915567301298686024415486381509117283818650081212451482554808927882791865987528932810732040271990734927408289877587896492450554132974565920681766021053037639674492697286869316560839459183911712546252295285291292765080090669031772024914443790611130016448636927807135194551364021220785255047337103768170218151313409258700791936564228186199780186336390207114255820830457295324408813790769695373365650365877044634041058672148161047609849937036866550763220712879627458805631619015465740013482877946422574467839915274422607666031223126999158842483730162647246938289483541343077257192211296945446580995104971257988235995973645710236499793632309778076033125847259066003871458405982542906172897380552422667633870955637492764419664621795433495505200656847053052782490476431077629670970098979169849497717289223521702081800025003434988293414066111504149265071978585361362711616209284793666963008511989290224597649269170149267528025191592060399214540115312267239323676097839594507075347011098347701817308469076847853508925382701

theorem joint808785 : recordAt 808785 57773 66132 988 data808785 11242 = true := by decide +kernel

theorem packet808785 : block 808785 57773 66132 988 data808785 = true :=
  @passed 808785 57773 66132 988 data808785 11242 joint808785

theorem stage935249 : Prefix 935249 66132 86325 :=
  count_next (i:=808785) (k:=988) (c:=57773) (d:=66132) (g:=75083) (C:=data808785) (v:=11242)
    (by decide) (by decide) (by decide) stage808785 joint808785

def data935249 : ℕ :=
  55300896649984860669493074410025674098204220234563122182447447442643051001875738052604178809622642709582679608291888803538808837722530853175071080663903576850408520410339543989767695053286838254550838099491148609739650868359062382863269387130024251943162393253381978002005460551505019299244744620502100742675394112939190035578957236634301384979369578332162250875995222318364047205395705404605455157075789604691740996328772219476798861899235106556338929708443665213110662508302246578256535964985762567885287559482417122340372231244958819655318515567930999194418855793092263825208983526235830438457479042243834388347814279897532354456574691843161163402943877745544872514297254125727559015782215663892025400506724589743829237508788153073546157142657982744642439548645004961173947589616437990768743667815386074887588018090190372304453241512822153266977748537694228260754254774827900424123192641011653282608185462512356941637024492761051596211755275102024424498499427751225578469554513840452331787350415285044631127753339704839053065396566537389258467698631812388129703241212052748341056758250790566677959300311427386895065192142313451295364150190154429063986992391484129234693778735943885521688603159741120427487643009322879579398204815303353680029140531241421157331699416665596737727332522990424832356793807827736517666743214158532633733747110772538638971875263410400426526568131511935173465985714736077042726671523931587362761267700336229812807280469590870363388792673394144921582158097878430330487749853473445585374495048949673060110036001489430874708416868394775814054854846273201732371962436822633709473305355009912732833594914447219603338353276954685801820712647785009098847511302800666513923837404924312954253501915730050925567455968946153487281629407318656341340883463413622754552871367795293185753661835983711612401853299758168780135978913925201482596659383565817749906377527120829865294476112738994006799726652859980544140720371221745550993778011384961592458657457756016954624786999721496564750459224882138907902569552536105966420027526779342351664022970245953018931849411798390296553503679360757970235368936512301860782014544478531772031330284451126210876232141623788097328488926269711375140943344519006539758592530027112590487986939450697114820567965322408605585204841803641449752713576337685882498837264712022866666458845533737650393981265903582805165924857526643023357167685746335661758419971840125960164738196577921203396120002167466414872594428845356262517748102831517484568816817485524112748931636320354893771403935576634213278646532205981434363623538062360004443082962648466546757159265471932307849719931939401853636199205206837363034807763811813941850888520493883709106242464003679390648795537046403798835202426506669021462707356397909521644758133252056190460107144748400852

theorem joint935249 : recordAt 935249 66132 74469 988 data935249 11047 = true := by decide +kernel

theorem packet935249 : block 935249 66132 74469 988 data935249 = true :=
  @passed 935249 66132 74469 988 data935249 11047 joint935249

theorem stage1061713 : Prefix 1061713 74469 97372 :=
  count_next (i:=935249) (k:=988) (c:=66132) (d:=74469) (g:=86325) (C:=data935249) (v:=11047)
    (by decide) (by decide) (by decide) stage935249 joint935249

def data1061713 : ℕ :=
  55302588403644071155262088649197280102757686497517202563722103606395864394604399838537562253824897676689615105806475871387744182021793099272642005093544119926828257478189377029037220427292890411137565091089874247074217689446053012589058970215042187603194903849695944248179545566860370867537351308394422351810879334791360504189110301564302688659955244656246155283504121688599329718490246721027789181765790148538122940181088181625078994649120207131258677891964867851655420326042319437145018464394024588544496349249481531379569561217136250734049170512016587133103097282820557688729202671926354976195506443416021803331236015764098219982007471434455951140544695673768483662675119157450197429900050227836231282936984106012446929801880730087776739392693174220515838578906579670082042500993993909788526207229463956584825943084358924781022421669875742205816231086665148448323806981920354543963445985059234408258028745381696193902552606987864581731935662248540690818637346051784033473725193990636902136193634399459709147868892210889401076206947450599974175019024648586517627432521927901662154513155295435004924463056647350192786721792483829660104776338798941032400042597080011741207502528760319883200325654232090950500995723757930441225473189658242438740811764848194258426181441363581802077005652698652976662963913867339914110267659040540148370823864403946125255764476957985543607104545825536659817244518432859366284131047079597989886289545638094724054535824620248411096301088198837276240491524252625703687075693946136634943952340083453491266699133297342320268690980642218830819251545593540499763761925563646775896255668835124193805152597390794236000172211117357417589564180701523150775051652134121185734529026698399920349141927812556339136312454903672324862214606852000512568504687795462433729526912354258659919379433229151827655971625357729866480248560827657327898365540649150990484686188497331769276851779392583535491688470685356634999877351533323689079617081186564724117623652701677466223321413284655342444616495386072723795670535573241082294396656639633528866786135265376377765844630089005679609899487319969795942736985321177550759618219675136259049662018216365612676756482571795061478488132059557746191957390812436659591827076961935846316243847028308358705860729556641071245835269862957422654394382497778154708406534279626025814477244001643755889536594742015241167983298765680472745598441890059200911935789703886775362553930524876534163777102701287861225956448808944515738533270551814114777769415511239728011461841705690754292997603071930734721807170330179090818071786790587009066404969093515962130293845447448300388692520470093981867863822674428007777511197945154800378390757514862911689515555019383526417924113625905434822065940470642535225404995141807715359778632277905032388837290640744805

theorem joint1061713 : recordAt 1061713 74469 82580 988 data1061713 10842 = true := by decide +kernel

theorem packet1061713 : block 1061713 74469 82580 988 data1061713 = true :=
  @passed 1061713 74469 82580 988 data1061713 10842 joint1061713

theorem stage1188177 : Prefix 1188177 82580 108214 :=
  count_next (i:=1061713) (k:=988) (c:=74469) (d:=82580) (g:=97372) (C:=data1061713) (v:=10842)
    (by decide) (by decide) (by decide) stage1061713 joint1061713

def data1188177 : ℕ :=
  55299638345281928560348474786785870681685637283739510777270404948187810001969680331118315923814345206201778480425117520715284691993345799084979653652935840779554397347794179856702850486745453243107031506297670707781996013044224700675008251103885655226611331538345935125062014092706970245339873053073176497495862874200926923076117438148359995027091690110271451422681246154119399384344438956311488496328655151385758714425059918931317333294467185387512922066430259537267028659000202998156942867387531572884650388000471381621779458534815617421682492504097324932857387720691723165739949478540746673609481335626353023811146103319312233927134413205125907528877187191650722661574402333981050666508983860754470797145486245003965233788607688934587379254062130068559782340677136206576589987528651993672242225983223287106049460431950183247458511754913050442719671700151532506030097850328307617598755460646300706636032993223085702546263165659370642644294326139786920029226373110439683919143844377130103998892178729082294118787079576950616800725091419750109519134130756243728394156573927824043638469448698823467803897234432215798462113413887060834740406668401180567188116787398656284336320312801736845853349042007279136125820226887017771794647505843044218624779699569787246588722332989961672195819903775257988560137927520937283780707875126349235243664949849188544482651521753620716757325032445255800073819945302533476903585342280119720560244624508037311888528137419459467053831711249965081613897319818491190898000049274735955495559881940527681389902873003120511181267990340222542376249689182367257413797660162755689322492638379567242835881799438813442876197316372832034443630748207678564647754785367960642708003626324169924371723602610398267020910476669919843444682037531609933684140869576650143365887612935881322630906805403070772183612619388655052679786366879299208271039669527567860789189454139791482153573169508629831519703718615370378009528593953695708643908976577226149729458214765469598903965918962965010769849585902756941325452728702941725691202863530299923320723493260398768454254858797455922861090304573879580545773539475051980495372624683470098185924575316283261000919112884856742029899329993091560926395016335757487326916695006509970077242746619699701018895815868767878372506906379488002276223197114093671349698585018003336939262969338641996559359966762550352879256105543611409505144061927640008574719728891267706181741066633788854001490281454183248603520860240531293779795036032086926686592974146357895474745401390881019642795021409537880460335166049877984766061305787311358483378713590524539615078054735729733755987427000089470546528518042060039924934876056299096848901227015650465436355663276109212121377960782310299544031981902533985980544112025404124686101685585168838348699242587046164

theorem joint1188177 : recordAt 1188177 82580 90772 988 data1188177 11111 = true := by decide +kernel

theorem packet1188177 : block 1188177 82580 90772 988 data1188177 = true :=
  @passed 1188177 82580 90772 988 data1188177 11111 joint1188177

theorem stage1314641 : Prefix 1314641 90772 119325 :=
  count_next (i:=1188177) (k:=988) (c:=82580) (d:=90772) (g:=108214) (C:=data1188177) (v:=11111)
    (by decide) (by decide) (by decide) stage1188177 joint1188177

def data1314641 : ℕ :=
  55300058604738761068955379665959205964561216489127509697565484837685666539597376434318416779203068837973231447971321944339369643377632515152106817983133423689295202803834011234843850879178865768925324326533626767556715698641423082380574871843396749718464810256821172482135596030609036532182886846659821969310238826791343628194144513193285952800956182919752847137535240015296300306352211068241993211880589121615622484356449800985724841921742935717640698286090343867065189531103681537983977083750355740251538418953245867051399058660911194181228030623808301438703346024535108977406181863353654618350558272007795674544053057519945004889192714659497373900286041225616356805864175033076653299156216336103851620130547248304866067810462520731067437147875788984705184535667617899027009059874071148849228158229798267006674818517655562440070428975518858499653548348448778748323141437284797926565422126497812993695736194877036823251899142012923264489478454678648200214677373450748857433299156370450420688788326871346634180723636510883135055181659753896228732821685384466287265725056720137392313450325292622160935740570457616903044841782344814476150917977617900483727911322399468961377392681185379012047603860958251974454371768517562712007971219383229245758860228399911255460373637307690452302872839556139852336568803252292528391015756653150364189254809967565298484259004746564670977857855135818182247450618320454399681559012705933369454015365435443577546858067431890319819782875675848448563106106631891652164452959708432569289716834110162325935233478388755627890067384398595883824349234289244982927967653758374556810134526099075567472863874487962191473651045485105889982391360921584040831197858421214633799027759741747643212351427560560984710520468873879879570315507261053109534691139301808913211232464033831251941185406560116842708658739409580913297709761621407475679676733342310575169101095183094989966287973343833616955271091348917513217960103143879046642489999290763013961151390188271890542494970027136737144997454820891913574205428400448539194363200945167414868141958645075303472165470317606924080475944418370472082544723186078113307399500692287816490247031761323199923976444342105412760012038166279568017385625520924563831661515060914920447946374271632259468997568203953054443230890285668699215635351020208316187128476697216829213576912563422582314866646633498778004224281148362848924433505739323081863727058707167469642749901868431981619732117628771116773992211042379261568969399635056795889795724965195635673304593381667257349529631151366076985464294144196427923487003181632085107749170128176207733326332680815074251612371053430655870867199818959579569362958806576151236512337644989224643967751306583821360692158619931028488294794386433467951033629690084311992643989520844996352958792232689940

theorem joint1314641 : recordAt 1314641 90772 98917 988 data1314641 11020 = true := by decide +kernel

theorem packet1314641 : block 1314641 90772 98917 988 data1314641 = true :=
  @passed 1314641 90772 98917 988 data1314641 11020 joint1314641

theorem stage1441105 : Prefix 1441105 98917 130345 :=
  count_next (i:=1314641) (k:=988) (c:=90772) (d:=98917) (g:=119325) (C:=data1314641) (v:=11020)
    (by decide) (by decide) (by decide) stage1314641 joint1314641

def data1441105 : ℕ :=
  55299637519653139667651545208478330574691307434703247291861021378587982418341850056161688615592409056885429687437823073614721565444275456908916788892685816818241123733949956008514149072016297103902546227174213717175387341168319584848033246714666804832316273364753123165102763139798199665002140725693513122731253794396663238025714009774975607131837984971362744986848241235487054483971505864121942686506043413736028244981027048496256376805300006869375723810262986372765852479712496787401741309028960472361148703793467599182575138577690995738658470098701920368248409558283111252509135333557748366986064966325041761662593686629837909751267658903730880154995429466797367622178172769460632893416355452719392511936355183486648583487142371374554669641618919464736246357828247888018907852982090947076445989760992823234026604416588907762742955528750062210041190117219938779649418222474316286379544619033531373681893938341367894019557928248380492068993238164393778197236316693709110099864132150755635642787841640259391084568282894672948553371876825511931786836602184189023639150372660332304418344178390566296337159465800320640935194432178137651267381360654616184736002845374224657052244041844817766672454136060171918240336290916747672850224910740572696398617904726663168037566463972632723644932772900148331986412369518763785621058202722404985109896004510630065537138949661839550231136947410583317282916040002466255033581757859329134439409998612284286610505764320557896355987422978333246329053148729903239605162626666783135583806480030293171534350066579778723854563099080166311945584525537473561823190563603744261935549417165760856580471990747792484371281136872034836433681392888355484849722281355817033174093241378834751836149662806161326645886924860362273164467685608506568115783894120929378437389737281083751867540520806240388767208460532367434720035574568177660255548659968132569258354195066856736562912130727886843450606128220358012271072331964392325128511492070059463258013449601652821774707772731432100219763285075438866824703813137702680027077332888674193754003948141148705380441887320618316283521506555950746343763495791324208920917742890223493772865066777935222552379846910934182943384784158445518706155236320440996453481679310568431002649082670067457913753955655493353010856865363200682629486199798828565497945408074367793006097191359685720656540889611450549937334954946464251197360561239311159551279617158095269923885140236216558807190822597818512923165644770097747567218534709756071533226526732208205141239714069095918628911559841173648578166489790025923530835310152574712400775032005081783239127966907205528214629768264524714322036448422229196955374452496324367617757008008155766698513620154823380362175489133763349104530845633380471741062287842538107884654005565506096013372521830252773

theorem joint1441105 : recordAt 1441105 98917 106955 988 data1441105 11129 = true := by decide +kernel

theorem packet1441105 : block 1441105 98917 106955 988 data1441105 = true :=
  @passed 1441105 98917 106955 988 data1441105 11129 joint1441105

theorem stage1567569 : Prefix 1567569 106955 141474 :=
  count_next (i:=1441105) (k:=988) (c:=98917) (d:=106955) (g:=130345) (C:=data1441105) (v:=11129)
    (by decide) (by decide) (by decide) stage1441105 joint1441105

def data1567569 : ℕ :=
  55297949873284215113004268344684132024026934583982426142987236886537453368452398722341848032757951090889729429858997180330355813465258617915443789853990865093568488408575967068583616485799685820812951201965664479174627142537038730110561445225570662082996639679912573569872112312422510832067129466485982983708050959976562806750466325140840807059088102467071663899971146845563874087890776202984959900874294171534370639049622741297396015660931175509604181634342844938466667792178609895080512857091225603195949215492110665240979541880617297341920770104096644290744504656604738861578872517512728217197819607559631596868781385870329679431274081340897309655730760592137332978837649998517601861138305099194942299858714453833833785362643473057112492827383401611078753564659083895882417676811549268278419996456323443363661915490783571781603273720669086998369964504360153386202649168780099925295814241240951667083817408828387374533941400745966082594446196535119088971915640327119794662907897166315530072917856170074703028476382578580835047327769646214725076860139516408473735375953703580016633642988826999807928028605949213190623474859750199066831471587041194318492377134329826868265515037032309563914349127778943828478897450829876954249298255690800450104286927474708326433391478395093340067610988383876692961949240459295784758574871008842716250607230281436055300669400371922272290430153742442485169499499227448700496382151763689019395276182764392149561178166573998159034452620827945756485137382633092587972464856480685994667583212340773622817522994929644656774644918849036654474558469164416986074016000385712189479949054760275553554670902452356283195487112565642960663603253652196121526217611618988265837013861308856694373292652867277197118303204234009678409241676941498804900694549068521986460111469009010538124701511957816222542613141290732417756706579898877919410181099123082018187501403630581462608825400881841981164565295432765385733314390144402759294567409247843570413478301021763814123344784145364653744744365050390937908197210564625991352423904808009874686332636701130680035905071020138962893346734286074086050179984164422352633605822639297418714156402619153413930887992309642797992765945990730893168746942662476975971927202986079979416737580786883158069283064345283056287516909688972768973062988181081791440152189603369617013223803636038098052523076843302923087790311183834575346097201644890532182212857407255903144336627650049385433489810344805829979236961592357752900037807027849746809325712305825736404240933935616994340804998424554595189799624422816743884353420916017562211798522435847825354795144247939735872451871317598982534422230934523743855046887030822516016400516829164486149763018877782859190080293184708415757962351837462529745311663111227066948803872660332082101508363592507467

theorem joint1567569 : recordAt 1567569 106955 115044 988 data1567569 10518 = true := by decide +kernel

theorem packet1567569 : block 1567569 106955 115044 988 data1567569 = true :=
  @passed 1567569 106955 115044 988 data1567569 10518 joint1567569

theorem stage1694033 : Prefix 1694033 115044 151992 :=
  count_next (i:=1567569) (k:=988) (c:=106955) (d:=115044) (g:=141474) (C:=data1567569) (v:=10518)
    (by decide) (by decide) (by decide) stage1567569 joint1567569

def data1694033 : ℕ :=
  55299218905016098738355710100690260410018587969341309997602651536107387499474305284872584152504926818518743598566328499708820815272837734805558969224782542920411987627032203567681233757527325629238406369324105680858337167781627306469910676294486963583814508658960135897156214474959252706256048136852932081887326626860388427349169133892521379045568422745221449542743682400722417606532429859422265345098043766465585833269320173347623467938512184153177830832926076970609537494072714190163578678348881204851092881866520960736310825715978824866781022169103767455601587420820507195991734084191617259197851553919340261286072836684711760130760902067658228588425093877502641593685012766824462652060183228409456449160117237224179249970380132610238294554591387825604766767281908668018180893990561162873967868333364213517667996421843415834027987639184134743274390491663489006998281739181048982640880247252275379978145748407972901359288143941531628675904226670022786845060013962142256850574935665168846022621977127049550599274627494307763660415285168903759877541568458700770342393999228197390534427525191041497120362833307531877505795497847991810046793015390674871006972389003083225017709423586180525804356973503623467958423305968530134550677974470545586458922590579237350417880090447253054904422651907522922000685908274746507578968785595485121256236615121349933376137006635026774639396275163120591632013394071020253833154491360461345492948512195382858443532059732335553706321205184295237543463809795061499728409950614502990626880153601679657191769505663797030322296516971047689603472020140521654428188905512644038287162792768939844793829245570458887854970780674110710341954186258669958555092835242381155393831369443418137596337809598983918507498864253373787341500527067090280439981084900013662510001071016593358704385052774999831582955136313846260721856034353526857240243644504090877563843538670996675529059670342172122840771793506884042585592830297476636590009084979467441190760971758284111326103236346442152828232433752374963680952086008713197895061384937563568578194543598095504888523508353794910242555462340770896846962996976559650491755878055324745256303905369925894623723934342406931290214493220177502177557884547657900400530318074432354626833528218889748812949845179454635636482828791893711765175478850049901959387076344646021891855032794650389296508231743487060184849077018423936704525764835646798645530377961845366783774606254497625554468808323688264992002519599065088265808101690026290880230664456931997781156871622898879944875627506262649814690884648567681296799855843861264692089153299432467631655769458933832662689778955560239963943751340986292356755695831078232645204447068461103329323708936171117124312223379546237697925133168164677831730156709000994029165491039859626017100149979987940

theorem joint1694033 : recordAt 1694033 115044 123006 988 data1694033 11203 = true := by decide +kernel

theorem packet1694033 : block 1694033 115044 123006 988 data1694033 = true :=
  @passed 1694033 115044 123006 988 data1694033 11203 joint1694033

theorem stage1820497 : Prefix 1820497 123006 163195 :=
  count_next (i:=1694033) (k:=988) (c:=115044) (d:=123006) (g:=151992) (C:=data1694033) (v:=11203)
    (by decide) (by decide) (by decide) stage1694033 joint1694033

def data1820497 : ℕ :=
  55304271918530596555911329409866195564213687568799933056816934256143169195255620708955822880751639442487702795093896423437646907447892182895100580519923920894766853115078425374629649034054548025952191996948722829866968502269995607200008312642189442459709928676972390783369176671022305056048735889970800731395571655470698803908451756291960362786982430193426034165911484283814391080908386501864081645243091617404908308098194735039502928380628043906663323258678867043647850824942849068689656938774981232594420661204965414464787822745822291763639072663738010879004175765567706878429712224240711484434689646761333814059530245851588956804213632104732793241045667117973858171378267762862167448238630138035581914154347848293661795876566570238986229912614697697498616832144828285890069951295081194937204752159977132925704273955392598562458904242957358777808931669821130659622063266525781004934271168589073190192036632867645995205994308434977208162192225972475405791416969481164310989760965844742995641242228016442044062805035169812080639111120312516813918274859294474681340489582261041481913337396063521752979302493868407001960430479323915744667501971977136834007296020364869494014729170236811536288771020173823938098108112197258795074127587107387513953223496576170245149544260287809729019812252933050015799742974635341870681074217090174969727399909092201630328929201243270275419118143587492230194667952770746101057922738539795361082762210358864400381482717436705003591485481508751656573786047703058036286981548009133206510898228584367975411552314224609343179289815657001982774774113398642996641750492562377530291186797799657441041096528233052131034124099502170740484337774920373431559130499168040585291666897119005185456004651093494143437685012634577647130272688057036683526035357083452247068707212392493618779272096290313605185982453975160195325806438898871899774207919404215579748449734285891723254764356258843931305671211163147949624601927310356282757683792171310758613091131920378730781238384747560904446067842085112516342572501974568041209769137618519257672839838763985094128186450458692228877497681483627998970845532727492195547316788502246386593561364297704357660906908525739909207049375844373330848841847362146962125785340597421392224622023232124856941869530251937125963467175068003925116985723910942211787405785806314121441553500037343681054179599546828159202620851725000492737816356833877483642122401428024081828590847124543152724204777729549838705731341135463711702512909154523328217532343698938126301706914193879233949037741668930448648234621045426960378822978937382181119031983654440755236224243460087773621144169011894492912123215013676668198706970947024911562601130838078796365188248890886783330221214554833625503042526098889920644839040107536848646281019461810028386031372357197566

theorem joint1820497 : recordAt 1820497 123006 130901 988 data1820497 10627 = true := by decide +kernel

theorem packet1820497 : block 1820497 123006 130901 988 data1820497 = true :=
  @passed 1820497 123006 130901 988 data1820497 10627 joint1820497

theorem stage1946961 : Prefix 1946961 130901 173822 :=
  count_next (i:=1820497) (k:=988) (c:=123006) (d:=130901) (g:=163195) (C:=data1820497) (v:=10627)
    (by decide) (by decide) (by decide) stage1820497 joint1820497

def data1946961 : ℕ :=
  55300896643546976242182088575852625964965314230183368151753223563228027811142500109704790018891695412865847965647222741712015807661975996605559841329099695464612755799512161446329745867194620923825310077307210801979004710785379817623721961142340268958797159355240677411795620440642519139922857065434726236730073470187178476345804318984110051188519923267940380547494516688090820502673768975521940965234417519974213530548331027459737079620812240382578184435143813037665999950879281203407885002191405354213966382132059252945429666789132335673112970575776183691567382805470219523879236794331622266896358963587310892847960337827552894562969184796321198407579115989905668977911129252595020808934824943088722773015851577543993963004889454886141326999227826128246763274027881307139349782655292724619320125828270485408320711222886766664301876723720240086889077796533912263270054395804755512873852498239579784591419761207122530658374528010176268165311767548723686207039432556770287258840733961995419123419779805460113591256072748701334765962500133224147662725147901356364408885334267720307318427432373027065410578788810282855796521315815693475445483899755734582320097087705387497094548285171399930527176827752253844771897687693789239921384253541957112681707381031379647595322673702138519957887766077635497085493756973660742338754735762720158622203451936247467994143045898916969987330076882976663853894925018824054635412409701036211987321936357626464314142257752509482642514105718784677133020640765386777992004296090298202681579084872376365942435059902187938792471088971421978844047724154336969396706191268107753545231499128746891291178814684033114484291697070513445904785211405354954345089196648054472645903505544257603661455891189480897006371103468122446586131201968563979376423190081533489823914346957268586501585170099171108869384371995080448321795912258793756105021804534031658779557980675413905585960903905119564032086087729617037296981353467644305159152175820079988380765991873288025426604708096083874048115845059377124174139671713618511508041127219304515420913867200080011768682757509314015917281443388141567707922827255448472687670774372498193703895094417334054699492349591805601277737051679211711088243242876874690581046173834666832226768229346479221238822853718735265336280748559926104274469794484438906112874986909062614355452727449509069482347341158964878980646590615719406830396931589029557260885858766569430882881180115919978520295162094099708961707317041870791466508200069898140719495805358209857744788251019051695941988262462762174737495775345860188764733284232055402476609822201562350026831548617065140526879449876052344262515297337586504659961768402136305903417489243888150258065489706058707840265269678179250262872148307152071659921028305557781402385536632600184212405470652136917

theorem joint1946961 : recordAt 1946961 130901 138781 988 data1946961 11134 = true := by decide +kernel

theorem packet1946961 : block 1946961 130901 138781 988 data1946961 = true :=
  @passed 1946961 130901 138781 988 data1946961 11134 joint1946961

theorem stage2073425 : Prefix 2073425 138781 184956 :=
  count_next (i:=1946961) (k:=988) (c:=130901) (d:=138781) (g:=173822) (C:=data1946961) (v:=11134)
    (by decide) (by decide) (by decide) stage1946961 joint1946961

def data2073425 : ℕ :=
  55298790403520616011909325877002240088054965016123973207348077665361619747326598621574018109277232117122228273608300971427535572708934452236644987124302387397691394043149127218094040922342658813587365388264818115709376275258618886988549589843969444830587838380138945675808392537110214829934389512470763383978678279719465477852223446003832183690749114342415906325553059675070569088468667840274945558512363804677878628590705713557073212115138122448647469495832235998650419227188412242896689782945090668746694857822246271809680633731474990160040183840564247914497927407575579453547741314482143095769115087009902079767741228389963273157415638562876651636509443823973494398107354182354036357113688464697430907199069053432140613191104851306428578775159488814879799865078621782812927047573039542858768862662808695551803283097468179305080924145056027818488072572736403287162582606406409141023614430375298221885797914833008112686537410848726396414049265842544459840256373022122286373174039394879099743075930308342743324709228742485028286558088078192691687088965319910598525487920495897066972419225146540208923072211323150837786611207887801822768720568507739268945995537116231971327615356487081350398192200991154087270710035571067731530536421136538919141240915226244295424413922673892170895933477809193451297964194010148462404770144893590164219586375619667415256561542337035045342837256784360379698082790398213984328506920451681611541235497345485997588069273177700027797796219182221412000608915255423243996737562115826746718630212075718981579876936486939889846819438738525540369896174630903998062661134025445495598073965422214561619837697763800823154988485558213101456065137798275912172319911782015543477768391376862728418858076220287070521256378082554341177120776491444825873168772588917358759729407946048977644782534193740405762756296471517387742345067499221772035341852072369976428724033168060781486798248256847981654690946500257551368389926067127499005982439418074161210374034009241773060672999592471180211248724501538141417102875166243748973683251357842842754027558536771399689680046258851221606940764026074833500194959577764782166454031287525482004635971594622803970775147722778749242720638626211183227530152584547071831118378924220134883838088033009688981204308271932749085844232857002851010215247807245925299510302695266153876693525239774863287571003760169087164361516419170588453994965300886142370786611229485653961439407734080738953170867864261148403850672199898993701000042124913559762970212209318168429253847862270446073954456490821498326382876549954386759901584042593978826880699917865448218047686388701540419627120021870845471646985532348008359329643368480173807632053909768966023414170118995707213484611491243246727466362264984513642151496721590201714483655879683319538402322525854877

theorem joint2073425 : recordAt 2073425 138781 146666 988 data2073425 10280 = true := by decide +kernel

theorem packet2073425 : block 2073425 138781 146666 988 data2073425 = true :=
  @passed 2073425 138781 146666 988 data2073425 10280 joint2073425

theorem stage2199889 : Prefix 2199889 146666 195236 :=
  count_next (i:=2073425) (k:=988) (c:=138781) (d:=146666) (g:=184956) (C:=data2073425) (v:=10280)
    (by decide) (by decide) (by decide) stage2073425 joint2073425

def data2199889 : ℕ :=
  55303853303902948954164228855405426792079902711565027842476676993311014972361123146478779839467738344754904672052400269581999952342528100186054349788331936280667515481802444253843637523502384176175302137223800944166635107895733568164686285558105607912337988936380534152322634453661106442476447576543631544182524375657238807200256332376642924469748596099370458845980515117133121568705801781990707329634338199872558377434560783080836476029107560624843923077805990078325090140405463914957838312922147875148163229471694313852985768493316292225009499441837813694618970865201352939548206003550970077536839080161881805523467210718751433906453509904177599837967366652165266450174647814384199837513235554100330331413483193031173398055937590029581207929372041296965319874318845041077406919129963577211804998171895121270663227950416593804774339708723931677481384134321753427885863479462015118722891138834749779523401431064059803367696539851457688583339792542359251886887567619951690710560413526016696333073619582667027119313595180670532001198827424417007411771091400867981279274426633990510137794781820349015354120753170144882339383534055137940623243366100776528170800671741413774043093340059087770497892334319333997427724132311360300622146737270572549788757804601933666160629518949727611951257607933997124629503110102356167689668243127090588537797596906480663737370141353621016746092494477210296009912220258479987988344416268992851975755223749877061328763334179210837098793335854943806235243040338996010113545783721023227134246409519826286248179590272416391093854122754802085946971977369775993441106152178698664776192154015731150777486911419865559647360760325458591335186475825545544886937349975317186518916043646925608537636888594844526078422784992342335227265794347489967323057135250760893177151529159899977913222576372926039263423887373759830173695365011519868739291135444291303362955817731787429116956723335389147842484509919812641309818256133077160191299503142789934954591678521378173516766908408976921854921204300378232370144769717624926250355758296781759914396957218116197444079208102249253966876818443290163500137867496211036098057208853439172497020395986510573911842750843335251888575167231529181632441777783451874698320406154414209494326515568451379741960653550237980073929879409368576744595758773003597990151784640801211742837841263866021424401951633439474496706195851041252187437209596631778435155295110822848275296623739258146081727521175820318187531746365086474840953253147693299195334301110632177358388712742645161512551499858594470714576996280240899498806457312284759956403126608541981057745373948908624766376722625724380150574078688708222154331203314970245165181910429232649972033950851030618654617921430284058299567248287994155163736143429031263414767481860447762772083763072613226

theorem joint2199889 : recordAt 2199889 146666 154589 988 data2199889 10714 = true := by decide +kernel

theorem packet2199889 : block 2199889 146666 154589 988 data2199889 = true :=
  @passed 2199889 146666 154589 988 data2199889 10714 joint2199889

theorem stage2326353 : Prefix 2326353 154589 205950 :=
  count_next (i:=2199889) (k:=988) (c:=146666) (d:=154589) (g:=195236) (C:=data2199889) (v:=10714)
    (by decide) (by decide) (by decide) stage2199889 joint2199889

def data2326353 : ℕ :=
  55301317727082910589327220548688062877566806967737444545904247336788380477294840897567524763866372950901370446142208196779020901086867248230344362602018710755163250567969264923176280323234191894097603183643388314519220230680178939037063676366504746268817345668602492739711130722425822241772454258231224132340035607742798710999786002438032454751757061392622971019034172468130980009596165359609156036214975885235749846716490613157818050737838029721235513123160371507516474432940284494144734610251908279334850562308090700398673890779090086888420785510920299109554892887505031129292206378829007561327233989522806343132094733130759591204275862633578258291398885097762354482330420160581599510547404049229797613784413603011971978688114100217805379305447312583278284131827619191043607001552648632563690555591409453638019051512119624715036640113762924300946004583634227204055221331335854031720359201450098340305630380432482198662205446179598299084731541442178206461578073844764206106230084351113988467686974341753827341356935594182787765132551824169661555913175143132741233331881466817598493620316811693095035352772160438047423077432621877181718643470389217837273902619432447030215529104165484202202542994128737851574209712668453493726928407355951448057927609725362682060668792863740079551066477096054043932474057040940975033508781653158481174814526829956003577821369776498951714595376199841312725193067422442210516951208626125236767663550271205135725202508345367341349912117583437416611477304156779089770096904103175003971708799930732153723482424821128984809675982407486961041960511503672431278756387421552285584497332224245276538891247248746095850699693200019447716326137995406867960049407429609403007303235766967889787761296886282689062710719234487552296370608013419813888657797883084993426696634066176070112700876302432631510254973271811799390514642443064827818430587443057395371878068744075135164036429407049692279880521470963054257909789022195857042582555862581093090304365246911977621989147701306795112504369961134326231036959252548025862682703409807653058138163813909806535952510720005077317483615876832845573295678697404963887945559676445030510399134180235480864755293023415273055503386943777525918700604267408692713892964343024890137398253602146315359999316659907088325500247895772096839300470465556193198017029319531557428264696460856766800081453397123337802762810079074048098213034647031700292936305503153608477857500991336795299944462121033143501027761970030627826468082879196365261216266784163956367595840411347903995977499452301991224651608381215613079968973734782223811923448386377040190682973492388925615296877767205874613565093986670424533225816980994184335299132440656708267075670605864101044086037606102753390533967540332611115098001866975908183336745138620207266805655625947741

theorem joint2326353 : recordAt 2326353 154589 162481 988 data2326353 9880 = true := by decide +kernel

theorem packet2326353 : block 2326353 154589 162481 988 data2326353 = true :=
  @passed 2326353 154589 162481 988 data2326353 9880 joint2326353

theorem stage2452817 : Prefix 2452817 162481 215830 :=
  count_next (i:=2326353) (k:=988) (c:=154589) (d:=162481) (g:=205950) (C:=data2326353) (v:=9880)
    (by decide) (by decide) (by decide) stage2326353 joint2326353

def data2452817 : ℕ :=
  55300482152376551633177598587674671880946188333758070827753679359206796823292315156296635230849798710770911314947986774521459688739113630755536885642592573768576705388243438511595845574371245294138225153798566522618818606865061448867403948259322792989632706324030875221980260530798267183160338069925937642397247315607957573526414630566062494762347035605542928097497509772190066492019998938728756081837022129140639809842724967709861955143379869832481293249092457729521211444959974693873138519186160228511236614580721918168817012518394906191534649610150846423199883972598778451428910448819511856323734154463234479477032517997561522801314375005159415966280047366242297996138873614792769859107930383113559238792063554121761778002139977033562718377392666092158378513681584763139213076817234664396618154097469780459143702671222475610760369309656375490881399334745006172402075881525671365900628735557247665509025137425228912321007350335164404935608525636110470789573237686895769237003831769499182364583085695392301613677882250473349154793869005559788463357904826463059539855739087264484960227576954657744346570482659913990957418854178847616152726852342585543497614246298112167461831253490087627542730430405065969228000012667430279210130866255911137923038199757142577737877574209568516670591544677479778403534446836058836508464755846105172784368179869360055151082479377858988611030674897844079539432568982326653296000361924557965473123682348938331911310845870542397562136713590649818243449179369145953287214463007570770081183029443450273321325216034609813707178531010003216548944589566418810658138675805593975438963877046882298213126877487110634765427258943440250928725827317221331685691676533432073742430938815820222956180607812868385634713675420859285029179107009420077911268744511571631847822951877839658217825124280463423594554243399021720690822177192988660001088268141373432487755370688422717766326609499059734719577338793743532015591276317522995734253999444903524677956287978088932358258834436272894572362623430535919781730153490806652592625411979034054969254832438840588647809566488641648739809289774747046416009252319820807388186883993932280175858424464457907536023190619589737071388977518377521285723870150009676928438970825248502291947558024000396254702093345634774586370892118048815467782034837354336810536495750061830927835476546456560822312867530606435485636222901506933298861897008438464674624458414813472193780933897554449605274609937969599869182166828447251051963992506866922607838095395998767999307520855391085775550634192032353407717504207711499218071713349408548918483205313133404605147287083291334548966295907745118571005447702999021340117745508122632746408266220479171783443893365593976143701352497701212783650559249255507664680226955579455244527171786071386922051850318543153

theorem joint2452817 : recordAt 2452817 162481 170289 988 data2452817 10508 = true := by decide +kernel

theorem packet2452817 : block 2452817 162481 170289 988 data2452817 = true :=
  @passed 2452817 162481 170289 988 data2452817 10508 joint2452817

theorem stage2579281 : Prefix 2579281 170289 226338 :=
  count_next (i:=2452817) (k:=988) (c:=162481) (d:=170289) (g:=215830) (C:=data2452817) (v:=10508)
    (by decide) (by decide) (by decide) stage2452817 joint2452817

def data2579281 : ℕ :=
  55300058585431572783774435383733100796064021513708428958291331198278186802967284325571524289826032407488749050817158578989197300130589237908119577360216984102734838314246877364896798704831962698020240865633510324058345912523801128153232209514089160106944535398481717540600265716733214422766053338768637388424900843684591715162097839710299092607416004988399938934892764941279323004954959527975108181590554220477067309685638983292964665631438509431917548886003284682343411500757843800976345010079406134955089621965857962427769214638663245651148458245925778606400401111732465460062634065846136943403692075439803880859966800396020701254595386041937069785422827529881250528097739638808279418431370394345566823139697130146573157036868788344531870643573762301527572185184237250689592955117082033547467761206480532655039769049963847652805535351155193518097122247898372365038818828965893423367934027849162344553202941679754755493452792958870187338567235304165302785903243068230902488666628268997830712253293793090680801384933939506444161470632455720533444430164565951493352691267710758784969089703214699791843246122890038321531904728974073279696617783264226947735309148825789941681338481593903955875757485230787579501200302549394739125046039256272629338722919558002699059493075790041301963963319942053828583923525427018096177242094026507557756282678258694420497052893401342401719194662755465867836135702607595907789945212121904483655744867669503153984452238549501465012125759749900382778310083381211167226737475476721758324660064831015758657546143064742349829911704469310442766846870144758608646577808683041498030632178847726057291678276811906679208477910353087658660675750161608768283969813122889915228830721169265084085570797256851378153346798790865614290133733176632119774351779397061593891480919574408343313864277449125508772446196157788684952969667830907007200992985959987788115905799457822432045756101010587121739934842839505252626765987421478323691608776633142498662743775708493701190588682207334065316352214460835688393941501751873347758437228588658849653787218826729152051711565789511590943431268135422644342605029018376160211292984156871239989678393400428765694076666453700851827890434840865634483999118964548221185686746777345104877115091463768671459638833309412668546809185578917483452739348815021723381520201251864530620141344856489445877098821741440693976232953600265603381949980919879494974300153055021945941301685404057991959050581913560656749025563075964094507869842792829827912870150844483375788713217582500377454670787871712600330185212839005541481964499269460834918904396390382755755144941695775292982973870128397189430043733157956223826817409664555762530065766741077571237990835447420800842075693482574842274057829038931316004205458414412686002462955029466543700889109344196529

theorem joint2579281 : recordAt 2579281 170289 178063 988 data2579281 10551 = true := by decide +kernel

theorem packet2579281 : block 2579281 170289 178063 988 data2579281 = true :=
  @passed 2579281 170289 178063 988 data2579281 10551 joint2579281

theorem stage2705745 : Prefix 2705745 178063 236889 :=
  count_next (i:=2579281) (k:=988) (c:=170289) (d:=178063) (g:=226338) (C:=data2579281) (v:=10551)
    (by decide) (by decide) (by decide) stage2579281 joint2579281

def data2705745 : ℕ :=
  55305545880012858717665193606012871146308179328385371678448989172665864815834356131339117903585594082378689381391132716171859559636358997409078674882531557709354737253337408973687920747177090186197251568771866534825572335677255964642115845973331794528376298855159064109220170874834459692733375877009874282797822946116467582452003907636991992127622937139951370822906238215180392301645305113163896829096479060751165516973168524995215924913413851857653630875246749837677788850665950025109920465593974017069338886290794350033615482739336858564019583941217974814027030313967271569739905728014785097194261375255650883760871262706947903803545305634775518933537012675815732882709156684121184664789469448781297199647276660842704914542628722635530200131194049840138327081267347140089767803222720610583796974824283808179773745741581789933169985178664762784977556320286518818782877431125464805470707541774806876837122760750175161185068643823496713845594478825719255281845450040524170082285140673499635930081066218049195949468821402181937886638642525985515466205797404105281449237144604014873717520187161293927593715559091359659513559189067161401655019912097094565967159838985856807420636695187270638312944332357970560248914177686051655135723321280458931656692129010597448546156477944484643056872896198360096374278347512100746524084108569015797821730921554984728527078861582939636772379842120892296511449280467102581839722344904470805425912397594316049183526649314972585584492537313722956762689859117518394846355885464404915053225516805545453777908911062572694755456302195351024125830695432063935043576301276240403931825923057497539625076073775274536480720623372013613242373978171765284801182374183104335560813804058449629011632364689141323009928554730690247030205721362784932852983292215930032877660168310422316838035918720787686678509282681823932822644133269915192011265772681990051935239185223303715396313005691729930049326150955322005661559496354820635847773370777187108927385031691567827273353666904533661468829537569072767421117526067705866349321621194265779621801298854665943380185533900043998228276818924549165182131499736146806131516805156021291164056143622727218823813396538999775088713674389526417262332983792583688765322117777963906718430941800857435533497215477890748296550696255938683449509732744805944444488465089404419463902922916535483928639169997563562146679517632095496182193167386576149652484453350938903535246118779904898484939327827839340015759667564762242496798144210103428712039042868908511345031590544443294917609074837370170776997037862202338752452469421594448286976664546096871583994295201561237861730664203368182313840395382665071435897730992242443937092888745244616655423186229846113824385862536196794617723236879271298380084706757164068058551095668070243076819584124368399

theorem joint2705745 : recordAt 2705745 178063 185740 988 data2705745 10490 = true := by decide +kernel

theorem packet2705745 : block 2705745 178063 185740 988 data2705745 = true :=
  @passed 2705745 178063 185740 988 data2705745 10490 joint2705745

theorem stage2832209 : Prefix 2832209 185740 247379 :=
  count_next (i:=2705745) (k:=988) (c:=178063) (d:=185740) (g:=236889) (C:=data2705745) (v:=10490)
    (by decide) (by decide) (by decide) stage2705745 joint2705745

def data2832209 : ℕ :=
  55303423986416545047093817678732487381021931216295062595385902245358112654302514032313155059423028384348895533102098136385043843652181986023054596978841578144100260567471892948999769196158514285023206735116543244213647881503599112450054304369513161604013477586738661682777438443807420332610403503039851486217867110999839460398492050567244298156680776495168805805196591513295415038573132925899484830489118911031552777296255770840387871100916776595083340303225566046565929294840857858670093392005940050197171731210723034278835714433568756491996449946820957662903717840773219986027648021289576479816426370142126138259244901971834883017718806867337028957933749752333671385193808094841248655951234173972131803370372007032623118362997639802763313390065117322986874543612733705454617000154978575611088651221971782080450128248116021071286963083419445029347406827998509440290431961112186509739240639579632830016602656238761738851613112793875199733371046323608886087798866932257472662874123362423472219869147862407684337181570579711430430091315050434196100445234204424461066644560401225504955432521256063322137467703427504635747126937756560800946480884827067674909124342795017952389964379991113209129345280696705349572824938533010634667572899792234485143528021238450621185915094886513322654176948884553848821181709003504090023789485340416575080666561602227546811197414322446890288705020507920014376461434687982907756238491557154116418214692547331460229965512709507443116158908065712238531403768713162489760139639894844444795426258739740920953414345120364193731031350665482062475887298738788016684864512515948931838643700294628222616827114836188722145860760332675276464239332106148914113761859946019004231723901782745082918822673148327134788515021878233105329984514341187394336843827537026932388394537432252522749700954548182757886321331298763746950171736128998658764966605698397684380386172593401393801247025458370072193139098768935870023506421497145107273542453009646859100181079099369164649765189051771170809229121952987451071997763258130243475138786211952132600179425415222605342177546089613218199018617547562592275491193404525921195584874399019093910509409531120324963165521601391870093682099194002532238051741182640395510285088656569734497601760551908288865216912921203568765865801733379955322457374152601906688339173751831781527201235224116945132415608944958524925917334820790626842723772093545530411834985698434835951899560900070744307516721712750994275478748147472077985790930064944818838909706389595415293923686523423767234203694464546233615842777589926654177822585259505730477654543140366480837408181232985245211450559234248338308204371948016918323952857506294153325270712125282650439127317806838723382734846800166543557202931573830376169642811293938145722372900918223157672033118047097868

theorem joint2832209 : recordAt 2832209 185740 193554 988 data2832209 10689 = true := by decide +kernel

theorem packet2832209 : block 2832209 185740 193554 988 data2832209 = true :=
  @passed 2832209 185740 193554 988 data2832209 10689 joint2832209

theorem stage2958673 : Prefix 2958673 193554 258068 :=
  count_next (i:=2832209) (k:=988) (c:=185740) (d:=193554) (g:=247379) (C:=data2832209) (v:=10689)
    (by decide) (by decide) (by decide) stage2832209 joint2832209

def data2958673 : ℕ :=
  55301744596577677877131558147853324385363818189437211136756614665903158556104561566498924635989981694827930960614342326018758666843403641316560118650792308005649283242827436087000754874732252516259655686823825243989793177346804740564484324644851472116897544732474374207464247817088536207432208789148001329561296120863298200298451974063165397887019557779930516964793175591736952551451685360715250085119406791619335094701098208197138815241472979655911495029017049692699462162433768540055417101356863117324168227462556159204461244485668655873674145604901121720628794627906869329791082413367505722513054409656442415287834540015344441607716052746556570639743042047502828060986425650927072085019033620851578041011376169362894313163801679328520435096018992231405150406669295073885023010947872492302853472987550743838553658450375782493698886828600676227620840605044644967346001876089554152644128601085337658447215802252556162016846242475021024069577467718750091300414806657311638451505220877271775268825728730894866759211672518280738628948149257752965932077272770071075438949499981673502121141404703294414992621832415466454078933076039977254011684008479951683808221862274052832893040966206129523676483654997027961432555356190351789442097455865900159939952818055963211520290294495377608004883737580964193788402424978257967993930078387272670643566800130412575599131065474977174328612436438511074917990048061718236613941119042071898969300461862594260341450522701249544417970902013855278688903508496665357151627252123663000556318772718435746770856023692708494120450772600925721395696169120088199832960212356537424577397055569264396733088433672063526951163471439231652043987600804087972389564372087674141257794619673970210487926828469712123566688192058510755383795270103740709790332782187158166913573958428959704819416078510015410775155816460826188473259598509484951798406967262455407887559022526029667162687207292166630479080968089305185225080573526000986465773665770109278404014349482868215741216900152183278802192429010999335334868760912451436546183248021871430284423263173412292166610796412520475605351426777878097017132136610094495785434168523627236145295990355763374577365365814428332417217204273157730200902739601818387653025446322001920984125243565946735070370933801411422810961045835871382707342883837150996717676090863045428484002260927287278388774915916095633957665548638679182167426622596929027761854940557318089209376603995986239720147050478397682851749067134000759851588054729433865979571492682520882663659909776437556848664759420131756679034408756363071369177938463487068589530682226283429857775549755569201474853178775452433499592333465920991048611361780116190041113018317040249658205682766915323248124862772495500164459167262732113013261081612082572371924375424746208285823440821351058

theorem joint2958673 : recordAt 2958673 193554 201266 988 data2958673 10054 = true := by decide +kernel

theorem packet2958673 : block 2958673 193554 201266 988 data2958673 = true :=
  @passed 2958673 193554 201266 988 data2958673 10054 joint2958673

theorem stage3085137 : Prefix 3085137 201266 268122 :=
  count_next (i:=2958673) (k:=988) (c:=193554) (d:=201266) (g:=258068) (C:=data2958673) (v:=10054)
    (by decide) (by decide) (by decide) stage2958673 joint2958673

def data3085137 : ℕ :=
  55302168961787597169537333839092450069903560749662890496143438145411975760527514589642419630867461909712919984569036549036166363622560527923460152607681164838417859746841881682694933304918731629896361397230174010490836821730953803685417163599468356181597970718892191139846884465433875969107453740163766316082917233381081919352156679348350130582086362763591076187321159552020767494965765264505342099163640866864699822998145999910707082090613446215940402267667361935706248820406407482381103160222653612443556583907839204534161162416732016277935346676006778205828892458939841929388164548766822833593679120760670028896556055727536191583947511088230564303432871201737593617527327082033021194135555498130565753233963671574966277120879562543067164785121136164217633492332245262206338242951262962553374343508052825464528025774688573651347523862507981811686411314219414918450758217192190485250535791021108634794235777072379076481380671507026710609660407695023029952464393596699906073535383154760369780516332635752648791296329327047221660394259948473020154413085802866474205112281142672788697125583028603963233291923904468525247891142462240574934768626173275563494875447297002343019364544648583976625175600400872678790503916099365796295372150277755871677204949292860675463576263610939767548285606471405583253480042166013738116441180649542097766001847311454598094474021159615176703890588048719205478312715918151013143051227281245595771975818328666071422164465490533072445434069426095641665089451616535193491395442201000197579534322796303045910544288367470548130620007844714512458705812732510592303697140080024547741731766134933037407634208735776785654682052430634498260783302822834705978431527313161763686751290177755612674737687432928575424118996223350239235445117435571110208265956258960580883639136792233588821286002717810635270429554001493571400230428801892351731820956148032292074763400343730687278685646532102114467804588324275073544959394978302555607392322851857364859857935904447205725740139990480220071233720021829220878780813744380599141745907161896460673882594667125910154238211157970899413937344704283803150524373057640526642140620448187545408033534834256759356043475509463829324941545384193212238441472529078403701708069077568157957561452721171500992900285981781814970966571902264157423565083231631502193124500017127786521872549256188091999276160955132032595052703791067534295494606939515419271345133766919044570079782510795044704080971942168934040350745152788815364165389065015863214202572296173848210059382812154778526400127103653198347576654182318065534265860651182109584802432655724769434286017253512227634544852378646620542164814381672300820604754858647156539710739373449925742168214779737270175552779389215212149181297600302607778208124570079753186068406747953889361479283079581874

theorem joint3085137 : recordAt 3085137 201266 208867 988 data3085137 10467 = true := by decide +kernel

theorem packet3085137 : block 3085137 201266 208867 988 data3085137 = true :=
  @passed 3085137 201266 208867 988 data3085137 10467 joint3085137

theorem stage3211601 : Prefix 3211601 208867 278589 :=
  count_next (i:=3085137) (k:=988) (c:=201266) (d:=208867) (g:=268122) (C:=data3085137) (v:=10467)
    (by decide) (by decide) (by decide) stage3085137 joint3085137

def data3211601 : ℕ :=
  55305123982108118814066397145475764112107394387445959244160362039686233960185420492450564476709841499665717801981011678798022283712202722334344487269095677942600079331079937916183573985183698484133196015925448694193048453548450428630191591879776908097927311963122070098229364433818792332470217096874429515340160329818822901762405044877584165122393662808026215692756719179564209957154369242678108731994348519811930138996849189890517833932211933777099906369807484920299725470529933606010551674639801021230229364075888092366819423973651453268575807877723848388430864228945565370460747257633224678216898104553775338553625105911515905937575872543419448131898418533836765361588252374256308180764018189430038332442618379647438188580964692547683938803999429308368360733690712999797243689033055500717447340605717104483802847040691090651680210536423175384150155772829653520809398921852891451166655398274038488381018945882043576359671630047224473985394300607760191277949395644510735521140768947671192921359924606720059477132968798738433253739448647135808626936961258648521062231114253787387892739369889034648107852418578296379509352060006731682520507582578856614335495382176946052514814689842784534698150452983068926464441203485889411331557856864412903040297420713401274785654051650599267091468016449614105202865501997232930329215810964236048973594086806270528532241902195829646103850796818405639277668000055463376609141478062772663959785322151139420147936294836335325903830067885149551129001258951643664916865810606995367781958785439158620584972072270889568699255997001652280856121106776577140606504683293651164351249907624725668027204908249741639657350645961642541009407689668463407716969528521704576871250524797912099405101232682168863679252843610931026084407575922715175911283350493872853896883388295971777589302526155165102584848499289909082471685664466506067895012891643448439403617614541873560982342201897514404052457094439847983679587901362304686411912532892721636046280014463068986687826957160654099634357831683166394876603349021138202489780187720290089969357605634679868472621003549358915448062330605459653513890765568586175930493563170227803006923481492043459334641818121071346256956677553315611650833580120791306025961537741046598207005536529569773814697617381286501766282917040048268484741830918264709967849715865871461841870927675837305812527404436753899566436715332866464073220480970621648440696363019514677466637059190270877785167687401568663351871855496184570775202237170049763857680599154835994151377928612345713595435024581108325474732386041674576115148608299874169206867693632239158175558391226836843883956321236647412763937221756920432218548643315573384066379135155126931950171213213058671033322089235148313610354488197903235021789906903884467837516208931993929778260524880047715

theorem joint3211601 : recordAt 3211601 208867 216559 988 data3211601 10289 = true := by decide +kernel

theorem packet3211601 : block 3211601 208867 216559 988 data3211601 = true :=
  @passed 3211601 208867 216559 988 data3211601 10289 joint3211601

theorem stage3338065 : Prefix 3338065 216559 288878 :=
  count_next (i:=3211601) (k:=988) (c:=208867) (d:=216559) (g:=278589) (C:=data3211601) (v:=10289)
    (by decide) (by decide) (by decide) stage3211601 joint3211601

def data3338065 : ℕ :=
  55300474740817086103248024493783562296571841481356662618703134107806270482445797448757696748145941477228541748139551005711322442689888525920331668695263270673295170208539625187339623212146280651139560549044086125687736660974253196694423964237772546107986586367149052942300483242145748115808947212442623967411450956048073111311021147021036456635184007254917846897043822363471814270116091594088636059408090985168069576944260631006174294637406455862346057432672924157353316179897324264562467516195261906368661183323845296527266202251788820639458024591406983885396577471363290659100672527139946071364032306371980512369735597983377664925865485353087818666434590113957414184225799122431907594379829655746995445676576655995260666691666757098271872169764687175766989192123709604056584039381746064834895514027472620172851504747173667745476368181964545627647251127760624556359185867965473644877638589009907404518863994388913122253395978691633882685503173600154142705212903452573011944663863174075040049079359454438377395405536295099568115658875794121303227779743276850716401663825510781720823146501896034808693623237026145819158709462492240846335200112984890472174329594656743620711161728927939217378636325794851675000608373491146533676200230810811324377766650941347730445052862846847045945076771185371619706358349860531302019683615976685538857030408428021076989887244454084519186169049673794661527959400767284684475607014463967602819454360076255796654331067631881463742342451597704325729520838143516091359785667003613024179340233343537427762028628690578693255042882037405913069288671823286290209904383517468663434991143129518109334121559780780236222896113961596273942707475956811436979721750261795097559457714821453898357917086120354977482088239095062018109439734369792268210338755923185346001687249449887387088109225122746049659504892575055504262475746196682086791403352562996570935272694631060959569949161332065500371603711376640773400146919338288416751585063538009650941372464206806885583990442999719555689702621568128238400245796849650540257322735099636424475596047530700873771393525013583079864260071835220126305749679929421910114754643083547371909363432977571840608682312150099883832705747046097074146501238817276698793691898095903391623971141583376439155423244445348858951632572293619280399290943221192033530307999343300971528839387085553777322951526125273794284004828777134844091859042513623159321124323121518738376862184763050850056967363350777673809721219501253848676677423600866753818327397734267318160506624027981668625459535189802992787217685375444251972072897184995866143440062432949211461253474258586974600359408547457813084313939125672229929265272219943814219058092951409830386741110713034113625098773284191007424950371470416790136225312694560937806756486831244547952115205115432047

theorem joint3338065 : recordAt 3338065 216559 224269 988 data3338065 10386 = true := by decide +kernel

theorem packet3338065 : block 3338065 216559 224269 988 data3338065 = true :=
  @passed 3338065 216559 224269 988 data3338065 10386 joint3338065

theorem stage3464529 : Prefix 3464529 224269 299264 :=
  count_next (i:=3338065) (k:=988) (c:=216559) (d:=224269) (g:=288878) (C:=data3338065) (v:=10386)
    (by decide) (by decide) (by decide) stage3338065 joint3338065

def data3464529 : ℕ :=
  55297525492001767120267549342147795026987504141672126425353946813011697647440270110539385702912700866970007214741481253715348906228611582305336458933967830414778976454152598684170897317743200741837130133170267032752636115081853604020435487137822286123029180521148997002260133161491141016570381692213135889223804297738682226223625746547114708040524285417324347486298936957025638190702331538313844454955913260730263588289106651174853291188106378371090730315105539698108751009178507608855205592295004134200272658919226790984010065833403709669437867722012653098913609018957381201834452807137892083811155568610471223195481975670914230204674443518607423857517183423993627827423103260904462687980231721135488371735238566431092237817161698819513265166919854468464996334376532143918008097243372283452953222270653072974404852961276163559333836537274452722320612025503455869430080632022661437608318175007409139790129694691794760547079217503168976024484740402065275680020378875456412338578259436100342586243382998472354250852025810433668791430259419134970735538704769185929180422044820242107055537007040248063386324451759535662149448928968701337548264999149119531966658049109863985215769859110162437898203750142266643241645395648492260815118377979449444310359253550932740126409766696114139156571586714558677565510048190654275957760048565250632036036954485551217944034573086405838609806280408288694825411847094288612488814230364717864460660016984971227892567251365907842435337843639022389646859086525744514550473543131727981360611185156378140996039926077223947412540437965188167944381847543074131402363770830549762399839748933081953266630559438291416226436121814066701809813074651107456411464087074553922162677789987792080572361349938344108772931831381980382998446114513911133115293879886799116105058299038914762350727229705521369803649396283982976379100222360199515150039464337992917232667032941704151809211008033766426131331727323598423525598065748745056192032938411231685106303216648903707684649957141890608666950510002412786132506789015833368230316054449914368879859925822126803425492665971934858693561503081314463414376072600866100510727932600946462005481388286970730032434028709741757847786470809084350807070811428908216824187562570312512856063509498280833319149839204459075362105580452876598865527174305633262037544133284740764484390610360120348007825090479761765424717499650985093631383293848545270108520251504242625955462440296435971617843856909104844057144069551051917120746924624862542862681592937560610203582295389292373938938817946473755138102429441293121035331842511557839334741893577940184659423269098217460388256880262757718387070145498226556970789670703318746913120166132994930488256886948216124142011989772037077705297970831278387395097915850887470143043952495676212787352527119280781

theorem joint3464529 : recordAt 3464529 224269 232053 988 data3464529 10040 = true := by decide +kernel

theorem packet3464529 : block 3464529 224269 232053 988 data3464529 = true :=
  @passed 3464529 224269 232053 988 data3464529 10040 joint3464529

theorem stage3590993 : Prefix 3590993 232053 309304 :=
  count_next (i:=3464529) (k:=988) (c:=224269) (d:=232053) (g:=299264) (C:=data3464529) (v:=10040)
    (by decide) (by decide) (by decide) stage3464529 joint3464529

def data3590993 : ℕ :=
  55302173904397898419619430246160371044893938103865957597858237153025245108413808960172216413512266135258107317531091523048097053622633163201942617576378960343288024463913368814991451359215045696467666582722257649187573281865599864703905375703860660638737354964193525775126289046004210804559660578618525664149529620579509840124283698912406161542823478317091075004766717721404819130242959934008948545526263058689727102762273020859250360317581498257797827997931625726039981469447644886818467405808262347876775749943413404864037697648798874311006851670241407937218000661093367024655927011876090190614435309418009012775466360684951093625785234421893573010643337274756797052522990088677888602168486550340814450326273567968854072207423677716561976723459623525324351763337062073310328095433784231797671461300731134780199622499723162219873709672526974782032288267277976231947067275147105296198059118621604828847176479202723027513173520920439681129155742443640116616599284531920105687119621792990428474067983681040880757560023453637133050135229543101634878702957446488808196690231945647205606893245546102499371759917597728508243836742753430294343140888212590006313818087233114020394537963589175497786515961102781333545581692429468399415489676003598026928363176427600074502369506464780934302728479458233377514223986491137331949064881660095326403273722728588799166105408017148526584646426601083399426741268304375145971369355521188083439773175974766281738821350937219469534446728098115664168373620315127182720491795719571630355420384010869342755166740672010446226343199043995503355176419959451345111362709862932603194596587705018595005534098423464354596652276412360578441271920063280162706079376235846890417361045774965754511064406785773186345086151234580541643402213833805132266484584088927484608083456308169946543496862128001883973358168599983668708647229983507463535501707941845604824343178927096538708095462292781948643848839763776546153871855995928321048682902235521043913965436598308518047462957642612744002225645314021497435723187940623934059925326637260501248702958195601094985853502210333716679402870552236087922365959402042635046252483879053033667678133154228986130388771707250798991767020560116075779684557352887747405544325397315721171431198013141745002948829975413838450328319748319294252010302196659698639947118784668166775182203092829403504500731329283823881527720962572937684104147225248704207795019115865316122108519499891217986853719532968804731416978967637512906278088029967256698591696014200973152695720694922826910036670859900617884286454168137873874266572637840784558438101078905857724198191083643382036096611307268481041113265738160507942526766482870757107561872427884707911963008735372309978041250912971505926580813391230114209800750480825103337623552939842714483252975274002677

theorem joint3590993 : recordAt 3590993 232053 239626 988 data3590993 9828 = true := by decide +kernel

theorem packet3590993 : block 3590993 232053 239626 988 data3590993 = true :=
  @passed 3590993 232053 239626 988 data3590993 9828 joint3590993

theorem stage3717457 : Prefix 3717457 239626 319132 :=
  count_next (i:=3590993) (k:=988) (c:=232053) (d:=239626) (g:=309304) (C:=data3590993) (v:=9828)
    (by decide) (by decide) (by decide) stage3590993 joint3590993

def data3717457 : ℕ :=
  55299636697186624875101488534996835542568972171072879313253555296461361114406815171585423657073043804329450834067312948207924294815800834819585814913946542581598973799056401311305857567180112313090473919485705413027988610881640799996761561992193147426262908571526028092607613987961683778331104964013334206233357253220368195627560846977513499457296692853313497625140038046681970543438191301106019776864410985524156457869839847605369598399053179707658487571705157342693531337670257345349414060606553955772261156259259757293632611179783234752549303530537498937569237836205337408662928089899496588445057182116558094707220721874699076614819428210973090238543038295030458462409037967779426711925926803737181331876355818391162942073213974940345162438417458876540173794226520618367937303860802348174453506954086962603765885106470017633947658434282176996358088006301489015021402352734184838106364348893194884942607103817701617631376915434804033762767872860101045998297099636108622452881572432490328383210904237191731415512076192629140079982036440045578452906323867089166471790251211025252596718367619384025354329985735737651757565107269042600996266464730600622702103555995041958411061766123491335054056459188310002313368493731997134067028774069138663947379304087229618533244240708747424127348646453666272608075377155215178265862845230063085961553824657683024935994455875052676206259776836890037649268904252072150181004086144035855579866504260485565405195863199708147636468511787997188649474830709611912516442474891715206209617344030145987343434722606343646251694968107969969294668889077660093208564953035800748828617095920718171061509612814799675635303340144456200281913904162433102240212074520682521212897675903596080079487823496289451288884161128285417385916271512083681909129574420267921593876125587098018384654218843263284865897389480741404674102554807007418045471892358752542857842815025779271257749878317199907855105569150393035416165589291372893965073629310941407149182327569638444699709619362557033190589590078025501526981060797711641562820270640133874972332723013893200244310944334272982939608372591636790970097281833233525416202506698198069839682449737058691743099676469339822179310455319371663774730811129541059825708654263161741738352570970585901760558600726204691629245037725684898543685361062249613860311180239636614471673769281089903137858414913018925639380935794919761889752501570026467902060879168921570707456443055464488577502510049420245997136148740781757816505290063264838922284411186798100442945207002614799641496485174612180860347067735154641804558419947618238642619293530771517311044675200598859058015184172029723040015975663948529427111035807924543926325879409060236048456369936433210739965808818007252219516444223532420079512637972594930194543596547570422131867923113027210

theorem joint3717457 : recordAt 3717457 239626 247216 988 data3717457 10537 = true := by decide +kernel

theorem packet3717457 : block 3717457 239626 247216 988 data3717457 = true :=
  @passed 3717457 239626 247216 988 data3717457 10537 joint3717457

theorem stage3843921 : Prefix 3843921 247216 329669 :=
  count_next (i:=3717457) (k:=988) (c:=239626) (d:=247216) (g:=319132) (C:=data3717457) (v:=10537)
    (by decide) (by decide) (by decide) stage3717457 joint3717457

def data3843921 : ℕ :=
  55302590056573967567792707992077493417556687531538636034275154266427758627624741913426777645509655481975243100173389750178372784902472190569358305622986670128526382228366537333759872310414703682426544796638891323662718222470987634042640968494135393641449305425578298335466531272123222794381197451430397588753491469373054900270343563254645554790227645663181969496533257427890718612786988055925526997724095434165946436645585548960421951148421798949895951347686244174733612043937736139173853753762780425866902332149894554636975564396550094356283541418023190286531291098307092787790157635115968013741127390505362396458547082543842810219265162409335730476804389309743314510845519430778252835801452093448957459081343866844696839052104419901096419290504748039450868295310168769061453112714611646917820523792126623690477989658852124138450697070460195276323473022192852994442076378308742366399411659578795019370763966533081731209935024206788247817266087621938852450414029531668227413019658205183762750646903409544303832611040696319895010655631966351100550318162945776462047931176741671633901434657281265224106941667955502766760575210594772331101719591888685085209624016878050679555998736306861318494772382429481670022818785176408059425083588735112038558836008721811301752613761392150210329491817795228037424166609305011502751558804015200229647434314005783336847331294051958589837949559167928595129577897832267384079598213439589805820932375657803293831564854290424902620942765544179024520348985239243524359329523615901211219472069215063064676544240000496140005768765294520326519660745338446236092658804757082457614236036152532559732960194144382533383143874995844155228439283406986986628845422686468002242515266167667830641336909386098635318868329743821233823295501143856833378237191452718310130156199185596054951669619039392599210735447656241041556427373579223626245548777157294187445829802471615535081052224258451928362163692482160844906211591223784861446241477320762986126708971147107164621346072382587820605219116594836883634656773566247581035890642541879232528543780531078044342619244144332163838322508588794062689040727763385454506842310998480737095437371885222406278502391471187028822567345477705573738682105780010879294895509425957640543721232609452082234441341995819935235012656221528246581970801929871109836855362502586702439913162602918786243930045665387149229869682353818387934756239891016016579033666804224685009474521372309866985878198595732123363985696505080297330560367165681205118324487183573310667851487613378807053534867305591764871796040374753101724526054422182673240746955049972459201450039466455103764845276277030112324972683138804080582102812588022808057857479728534277440479765398455315512424529164567378131501214221072118825505238020561327704044477492758286129484584012989488

theorem joint3843921 : recordAt 3843921 247216 254831 988 data3843921 10264 = true := by decide +kernel

theorem packet3843921 : block 3843921 247216 254831 988 data3843921 = true :=
  @passed 3843921 247216 254831 988 data3843921 10264 joint3843921

theorem stage3970385 : Prefix 3970385 254831 339933 :=
  count_next (i:=3843921) (k:=988) (c:=247216) (d:=254831) (g:=329669) (C:=data3843921) (v:=10264)
    (by decide) (by decide) (by decide) stage3843921 joint3843921

def data3970385 : ℕ :=
  55299635868310627238634281042723802889819793603720539688859766741999799550204969264270435339506856128048044582687061517121875398393214228287623777666085131731877043190915990192885023652428436543258529546215580240471069636259435568780821277814041667957426461323337952603295129757315360552607099735378145307745957419405365635024204471653836312907225376431163457292071732349265278757729263652173211940779014238316470199192945844144758297729839737080796061345860489789168071878521898140088754464781854467396257618020970758924062268434709514180399795247189958685429928120025101620492131679081587942601278524823595119202260994046432424701305748326272172284630664898334313599655958664240829227868779107753884480882848554978350998305807463507268967871253339668386746760252414903361518535720972504220049169956124315276295941855753297942225382786979158877420556367951619675476822826586970553000723650791730225484891646975653253088132978402000517076243508150429447289113113164799475309836350049581908407939334862698273529836065562704959282926025947726050387914327596715106027313336399618963015690729090452623478492445505543534456210321574675642653778765435367402321776430375112988523936103737403496589705189979291219949496582540547017955951521704138826828203102814028148791751525700438735654639417694139787673830236218637248181614995182865251207681051235559665183059172957327977558264099772093436662853529005165093344541827521992743655710020132597659001830254075752891077726324514451627814252298039415650444275884434329571700940047898122575390280080066062212978209583129581381046342342531614422808436107532759621176660403891704229325458307291180359294305385308383336009072613599429931635555133358171670793226753175577318802218472886578309185161382733096590891364386170949410754296199844599206629899506517761607664707116842453007258719306627646774061183446455680080867100082613684287059652911633950870773951508855927687528049958296753275861377656589110682438227601125715864730364728212362125921595826292062932176182795938646805152230160113215146842096651441110282109100217736500014433974438901019623957649344562401920753256343219516518860371304750430151531131554462651927205212282016520826881255996910367989061403529432687653787339526187367479857809496937752964571074311397558873329930443690707745491124853997336697948761591959125994243761764410453176877706879191537120733821992875716057646595945458017989597738338208326680994133249612740304343721649870647212856731268953507788300062853284411311758907249604675808864049398293644462548829442529112276063054311871849972697236464692977806728981388192108724477486584719160607994692490043091378958111352578153784963463503059794385545443394258022294909628266117410763465319936917669384687330050321402523606228178214692096488809939976446815116035469778084335

theorem joint3970385 : recordAt 3970385 254831 262353 988 data3970385 10000 = true := by decide +kernel

theorem packet3970385 : block 3970385 254831 262353 988 data3970385 = true :=
  @passed 3970385 254831 262353 988 data3970385 10000 joint3970385

theorem stage4096849 : Prefix 4096849 262353 349933 :=
  count_next (i:=3970385) (k:=988) (c:=254831) (d:=262353) (g:=339933) (C:=data3970385) (v:=10000)
    (by decide) (by decide) (by decide) stage3970385 joint3970385

def data4096849 : ℕ :=
  55298789561781539938312132627674238016885076839603353958454762832218389758191720482694736681150127402792618515944978635578804946423153418674746180622765303469487333984217800092348655623009905968337683262636815302316085315544826133646823671624311715381093947691081828886524841990507818393319570535253906314844608379438838748997762504736832811095672941113731581376036152088538553681219206748192669562467401258059030477319165393252885497659621844156408373329163603860793324440006087300070546562661788472229459154850390587058009633923256053368548898120315380699857621660176037837637173580093528699879157484481155155188943797017396668450264195384177122550598657416291399935620455012324591948415835486895108819292493535004257127220273977590006062815325490287232343102924078118893235738046864107270781975390582464674615278471017841752635722415186723711142676424043623684992015609402195136807791125311678135472713804746033538944715351369366781623295277580653657469867631703941800033925722483063167685615444717528327404256968011286284198350588089500459778095988230461050408732024925046748261553484678354673167665747041689770847548020133263112949148778863477515910164160938308580579819422846771272690037544222962713414536251152456396028238450144458960384712115735330710290591490766310249900063606703279575517209178342162852588047504147505328721478525909569585520115702337763054173076043622597005799374379943843712049612667908341790448588250960178685510306436193783754837297778258765371788024422955313995748908718632722512490966218447583437430262106862475723283298955561662429822571141264858304954614724752490936885481516599229437434567975626281364975813125564080556147365045188296942572465045283507246876853330751089897256669200663206508205033185477897718866224710964535394443356858280568014350017609177473369747035650617579361179606911326213304929256781600311392487866869407188369465789130968484677943379442620600018222358040810228256013547314649864188390457563433494827875808150680096144861617291095643404180251561154258557110078365765302116313387713454242418205252196838601789372015229119489280304445182193178180744184933717327876716946953975177803574455602867671999124833412473652695364327707074136840578038341878506504837036894686424823533562197688649282975133061878044620128849297909732337007242279248972070625953121810526519060186142093499751245911389785887443576935805549811154729902553898545164266526010976165965359674398789619422174592388426851634220101001220466411332642820446927660798953516435303012655743526001623208589674467817151276720451874075725423884414327439575243245961997345476276715554545388851855742065476075797701061735912938053764222404646742509062749693815251645063445200545927578850575347576578896919207287492598776063382581605939492913594083249512651206749053900055379793

theorem joint4096849 : recordAt 4096849 262353 269896 988 data4096849 10292 = true := by decide +kernel

theorem packet4096849 : block 4096849 262353 269896 988 data4096849 = true :=
  @passed 4096849 262353 269896 988 data4096849 10292 joint4096849

theorem stage4223313 : Prefix 4223313 269896 360225 :=
  count_next (i:=4096849) (k:=988) (c:=262353) (d:=269896) (g:=349933) (C:=data4096849) (v:=10292)
    (by decide) (by decide) (by decide) stage4096849 joint4096849

def data4223313 : ℕ :=
  55301744585305255942747207692815969545061571628129053750820482064771472964336333647669148551689971497160336383366807662116475840727159919466538367636780505802473943861992147389367092203192461407206999662203731357843049115698562614809832804065485140901985286913201275651995157765816581275964123395316116351316544272375999449558080285952634536341764814779533626568047830450185312994655480457633091393910608525572236751665934699478835163294380123189787630849834748057691153925724427859120735410971714096065678805314153619635830420621038226509543353337866188939087122727528984409858152239422375742851452708132462708930357116019683422304061522597988454869570331722394649639664435673603831327005507236403065996012904042912076936397168938243625469779719185478870257760914929280796071081625439260153909575288911139399854710895020044802428867908214980356255118516143673472179009475268069156270601477409327522632589160874901122806960725921396070016392641145511767333132084108468523137055795693529208408380488303893033663169572321655162926761484285139156434821101575981446235247081223524577805500838298844286935349020030887380622804496255249610126679115830935133854229837348576328638922130275397908371115993321013897448619241154486163841938753159312340439653361818328874022876839664413477303873584042727514442504769260060136102073968293544259429708304093616597958620132213535574965952846999152482140002441701396639676550663386154720267377381998376954298787508440494394051650533778712976560676467971786894569113380001558084768305190306953053932922761142051170801389126792156627929944277269951266884236499948694904687182479199706215059601878524642200844411053571409591564408410599773215890987785852118839940510801948827346527594889214320528416173644264785893343009211993564459640639736450519973057194991124154166927417193133389853471743266969500868145991752072271309367799282506822237821246193057365299831055730016992073660841354904289639990854025888548422363465126220397637869009192437063893770294677645746571742790286241541706584996659591051874479153285137517956704612649705432448723581016938353011668855319523806851276834357238358482102696132086821919737750692053261919402066412808711401050492368141609846580234643403177066967087060696534766379489584749043756275461482523099406566775339252478128525295380416964431776693549852120499850447115225783180663550300326532277689783482307273754251271143616932649036390080861000882038922943721480293095049526893851088981237547882963886910681740600949454440582317260884227370816415795071262688103332551652617152787068509591259021472031769079626550797893176238190019754512519712648179877842558030607252743166433166948676001234368980949275174119781625840975497910054169718306032824929097847801657355536571324500331520990764962280674272602687177827996556447718600

theorem joint4223313 : recordAt 4223313 269896 277614 988 data4223313 9894 = true := by decide +kernel

theorem packet4223313 : block 4223313 269896 277614 988 data4223313 = true :=
  @passed 4223313 269896 277614 988 data4223313 9894 joint4223313

theorem stage4349777 : Prefix 4349777 277614 370119 :=
  count_next (i:=4223313) (k:=988) (c:=269896) (d:=277614) (g:=360225) (C:=data4223313) (v:=9894)
    (by decide) (by decide) (by decide) stage4223313 joint4223313

def data4349777 : ℕ :=
  55303008664729189392731660359491270724613004095799722032198479244414289600197038238731625477035614216637685773910544935218835558713530835484225100586044001205047965043270267153192237869592761325112483840665407830418834002416316233003576186545172599881389231601180197497871794086972239033305725030939955402716442077412248864435815967022998834011435681650524943066287193865742187264700064944587555513139192863307752569017461753976431750508979376036464815904617635324168929349652166300746076876735275849285588403392822138261227264407066994053449208865548919640387997681959627587188502168480573588049666683975087210080509507188558711205629555493440987008891062752044950497508043442406989945235121635606346656479076580184516330881981757697725247678716524365275841560124942379422227316216050937091596482147573815959131467447680558582599127820781137408467408263668665870811121750878820358149026917702668526788017882684488254657797680227503549483874974999233794514959343495012984050926155830773279604941264235101868768960141351662380946931392375232806663468837139049010057117472753636682421359203184211520110882369278948585877606153142395741347543308795721240097225758036813578953164525152602832685881757060413897280387573056823088334656914188828692119006640059770119846763761872018939547376427473057780290163912151853618000935932717677672857240096737092226935282292307551335126989569123134447539141237836494389407246641667629465400890527584916485906937805803742798518848199473871507671593437086135595063839825966068603002840742847319319746199782408097072889528886264807381590064620428426331047910597818158697060325576430146268596736405234886506487707689837016563723791597830399774658629020411724717766503343699024788842926555223488010873872491346808881123556080916452229372138828239185443676726036643360230158473413001555042533359181632814299363778097303507643574354269031732908897802057439836145473724144650567471605955076116690731435368940169555621329763687028594105559747100583316969930828558749894425208987149538751601074873166952816094839235646191728954847685112760331909912768711232782749487527714945519026186850070567469352891365541512047281924156417328837034834607770353587281922425620568318917028158862403710612729675358746762204420143464879300591824253078573024142093650733962344721471075195989818261096352314655983552604686583684330713955243825229551804834028780753532238312708491739087657298844371991820675103693382032408552938537295120255444520773350055487579309872294949720583016051341370807298577043065848205159089538335661024565435827200453157587303197314685360816688872655056994138259833578319444496888179481941458550295436858990072314999265564434383767375806693621678126830462627071362160482826610792164188210907676204922982737699280729039515160105830139627645285729236476508910

theorem joint4349777 : recordAt 4349777 277614 285142 988 data4349777 9843 = true := by decide +kernel

theorem packet4349777 : block 4349777 277614 285142 988 data4349777 = true :=
  @passed 4349777 277614 285142 988 data4349777 9843 joint4349777

theorem stage4476241 : Prefix 4476241 285142 379962 :=
  count_next (i:=4349777) (k:=988) (c:=277614) (d:=285142) (g:=370119) (C:=data4349777) (v:=9843)
    (by decide) (by decide) (by decide) stage4349777 joint4349777

def data4476241 : ℕ :=
  55302583465830604259489566078882410286254557454914701688327110457379277387865304700522291700831522086526521782712301965588282331234966408532590095687026713263684848193646215659917547231933616289392362039491389034750734599806486307274020320327576026499703914039167338984295457636587548875796468963013364285333458234921835743851613634685828026095469911705152175968294746328946499512150133895554803022544859162125491878693151772569983289642792556106359049155486507570094449961655600934767237475123879120629098693020568182052417750040714573455126767194778239520017786954385642152869447481337304436348074834402074827846793003855869006527907565175224383651687475225196755198739962374750177827933559526853361239051212802622615631061026511432800366946145451165176551290466618894351215991289471676035706377712687652953488400773315964624434600927279891849059886050697006034912616349369063370016857249527343789912779880029117927468846459896806239397232725781501198416517296726527442102429344147177936308329925044039601525034527383897378428300766838898526347778295330595248765857518771694159958315541629971078305614006842767406624306729947787710416573947090729311582891914362581069216580844267399507546093225588607638749164878666479746956358868572029354295228006693574718243853706839775833288159200007139810017390608961534050605828515511683838903933151164257347667494811155436809392053657280934801788965899006956789691894340785523843343880612397942749650703488759430954047011171652737238661971411937216769982267709159644826381300133719918614834835833571655306241168374285400056039300826879586199347681239677989155079112934949087186211284757577357803826872973000117049537367779928588267083465012976915930305958557597920286031618566755729453247045849969537407059625818547204801180124018798956536486116198032726897263190766202761619483325715590956208756512039417837664789167885984610850587419833068173854254675520819713606443811186591071655664361674382997418858347408209834762688671887685581754293510173032619655393336022923591243130668969747002728935255041271142266719445525292743439695130230763050473820058149177498952157426930851706592635981467522963676597098814706560947913601645780871230010712858299052613496882740477333018724839966547643524753981018716830089706577592770554240632108874897555956760339363770126486964183317311833585291726236056394513402644894719307018058506352435145773143462555426273863031682054832781829911300649460772694773940315139043998360426177283552040780331231058955117134408569538021511294815670017287222205599908172476360383030518180248947347415652289327019093860794342454330269571973243469775652870261547607268576658051845718455806339677819386470590507510941094122882333564279747979255717069963312589032758517519609035050735401198619183207829477662670698843103029297961046

theorem joint4476241 : recordAt 4476241 285142 292625 988 data4476241 9643 = true := by decide +kernel

theorem packet4476241 : block 4476241 285142 292625 988 data4476241 = true :=
  @passed 4476241 285142 292625 988 data4476241 9643 joint4476241

theorem stage4602705 : Prefix 4602705 292625 389605 :=
  count_next (i:=4476241) (k:=988) (c:=285142) (d:=292625) (g:=379962) (C:=data4476241) (v:=9643)
    (by decide) (by decide) (by decide) stage4476241 joint4476241

def data4602705 : ℕ :=
  55297951526226734563347005733761611918941240141140591278758956511751759988258825927513686219442293005458930265780684294498291484212589877645225577142327160536671838101271984501557647065536401068933433027131835215269292498134114147547845890883280462627559517233072251535647386804824070513157257897067100185156712667366800280449110668916489014275663665728086465715781521802290542602197287659375342172827885995083275486280331823818285231844701932607959837252459389255446093373051930122254106601024076228465664325800253607811651468283815440797395305728203785167496742203930115245869918722506503592188749620295342967665837565316896222417124111130048275629206801418031248294141096724097559652974787930944916958240076520111723759733725380933332526491441822516803833444958562579579554496831508712607540502597458077067881224839376817428680770658765582035428672177641675529114584547790471196675091075703296612338588466422182701749604297466604302981920984841916296893357105810077974882290994250026582168850248724068433263999245626412790005776329640035520599508327238975992808948574753181275512363182228937446605110194588414657129404994135868867542811830720732512355463024835490707214230962688588623006374291085606838807270979763896807031334991687845106816218200155173814797787684876376211209015989155342869933170312690621233548725726913706392576302947640664120710445920244707563989705515512190283498486148631612607607171129078718965659713042009360478415726314693036176229321918489181024498866959434582775332586987133117086243023219044020556099531046004507895953184909513037197756264516147449565275617696878090424710882963446786975671340524374795636176724331015718622416042311256776372556403776515528809320829988573040529737621578894433732001843312913723577053013530303937728139624190011575591178552407584504940606954543754908520957623696591344415075980501335096798351436497700972409582693905984636619489619676952030890104951886506160338027076459082208757782795149307691145374247855345153745018534969138842263815721016517574993228252188436775847419765155320815239687478228553929062634469034614370797611833765732046070822914224217373564335018303897147684305008461703434316618524911708509798640404256008990293046573687006030818717223783904834446452005728715982232294408615514013003983636465671325667547901742637534921865920686705418794803042724974493982966718991266027890885084916178753359397666250512238297814070985829149376544377711029427028321635711554695945042189277560502574005439771910124912379067767482783628763415050136042507744627545926088572126201491026275848148849306569559962970173063251028434362607993636679788967125379439627667115027312936120019786621429185533338520334472520977888878915529430998231162542891976440671691902741929902765260698444955613918513544867560922556092658484723873169

theorem joint4602705 : recordAt 4602705 292625 300137 988 data4602705 9884 = true := by decide +kernel

theorem packet4602705 : block 4602705 292625 300137 988 data4602705 = true :=
  @passed 4602705 292625 300137 988 data4602705 9884 joint4602705

theorem stage4729169 : Prefix 4729169 300137 399489 :=
  count_next (i:=4602705) (k:=988) (c:=292625) (d:=300137) (g:=389605) (C:=data4602705) (v:=9884)
    (by decide) (by decide) (by decide) stage4602705 joint4602705

def data4729169 : ℕ :=
  55300059422357955807448865455281181078415374124075119557285685590344744365168332076997990216760528402438716575902025317000196341778132389066617495253608677401788408101389316884703256324774738799041401208865358221957980451561786604092323198783712965878903115766900010783816546146238531535249926846572964702464701291575458535136530840484191308454123215452465913565994854270202113264760388773738658244498095113394845822288790173151670142585795767560029640332644595887826488759740601069540105880248313686007889784001295202324778777775556945910966846561013094940304614539639485668986048318984028945437852202031608963663789609849915958662666513576331151903358803551617844541751311011168753182279251097016604584084689414847588078838973988527469215488825514382687118668380362105300246063509469459847890752607644092222910456089938962320227626375438963236036221006612447954509389787957797769742507466695115385432665310055592495406390923514978968139098851839255949009842830355394321833313630883043628920048299441992881161298578866325544511985892754865417338781291516871852081388249978511228165687110689566445617533053531309024836250371819696746594814219435446907690568089869467005731661844242130509452081074252940893395328590866116364388323952730013688164078022641845519417399092521122215648512143537894050189619465180141471951829344495042916842154147893848423801480800022861429664203739692229687839038201727565769042301997596373228257925179417273820318794095609881297229216735527509346476378275902389521710709167762572727661812627998287090259661919556775205238098914435892904409390070078301598998063875059750271346123869135591657556160044228133315134198953590226701719611725718144485920908389359924311412290000297709489895125478612687968671253488949506908253105390976458976457788700897342347096424144492286560036610157747220771623416251343622800824751409101278229286763093402879592739777136582350767720391290165945115996841752207957995755308305721286403170901210609325642183743210474441916173335653503095849821714899397379738019401130244969717650821535264303941306232306475365186811007837587137794716166513221819801834159038306383815880536016476732770257469327407385620943996256714942964672421401531398835205548634931170912270996781640123721089496652381568550649182811607876468800130701199818175028673222551071714961606146585564311867186580872794577865049618176429872618917004842712295421924777654032052019083241500143104745983119480967123290815378168878332850822017511432793291933038067571025388371962726700925004238363070292380374298250733429475903336447985251703331924903136522185021791250425024784069733865034876536408239668808627053611123072947811743399610336331344108333182701261666143268554836005023210992835813513085183270712722732692971812749569743852720500588014210240035782250964455822057

theorem joint4729169 : recordAt 4729169 300137 307691 988 data4729169 10808 = true := by decide +kernel

theorem packet4729169 : block 4729169 300137 307691 988 data4729169 = true :=
  @passed 4729169 300137 307691 988 data4729169 10808 joint4729169

theorem stage4855633 : Prefix 4855633 307691 410297 :=
  count_next (i:=4729169) (k:=988) (c:=300137) (d:=307691) (g:=399489) (C:=data4729169) (v:=10808)
    (by decide) (by decide) (by decide) stage4729169 joint4729169

def data4855633 : ℕ :=
  55298788763485226352195196742884402137868381419988514482665688767992980884966907129029889305722481608302877156155560814315289573239367316811434937652531448333175010383800885269586210550584050783392066253984161016304558999464252138707827014786193308646414484156841185297648533573166375744391336989165867327585811440036649492280633739985167253300054267516603484385631170840042306507752255101715316267325800799025296503180347849823178948251808427942920869133195970597547263434132273532044821955753207739643150824876631168832265568606474066285431230631406996379250015760023112769214368994709285605980357503721544007146568580919936587073707643078331697277627623917868420279399627022366080400795100452633330939380929321220069608633558314582099291449774073840814998299619750749009942932363653877623551474894078700972879920144434223253134997190916104502401873651257871700816512755312990804887088474926503360270950005909729814332911893471288931213147319417131810881491670518344409496761559955215439727240452964119657437401601951569601479317020615245990876752474973807075026618296680504912619389892341351643076431427013637633556267406364152659187633991709743337902341088741130164684558431850306630138279265145169308602634592741765867648136307941994509282916340076105195515485684578321163178275841631381039998819885999307780459889110244195507308952298827134219118609517464332392760418399335453655325670815531487524072688605409262481213107179850651645925251987212434435154589295683585080554295725755778891418069359102629031479650264363745200872996115894357733869051780061657819365917521141430063363763147815630547489999236839497953493128490212242899104151305285868096622275098237558440529100110666972822271350148267883649358098048072557281089040716166292585875990280841386513163161354649937679744950246087791430668194018146356918927280058514082495321117868499168159093443302019905678364461798057215036769620239011326731751748829622425296707215917288502625490001048202344990432536002648865158489564376248930003402649687192892115226714161037430691770766766644478169246786846280257719955946439296620197414739255146634836086040850656290906912644899420713038697832731414793157299898638317333849225439543259231382704333783108779560916063764824458411718020610570313140529139547747264611714346173726423125253483921761739356449152052294889299500638371099969295831181198757195912170472022342747829457091001118818186604415271947798489253781343144244843787784899686713940309060415953123441460110383124359343778492054761742711741049447922383151915056373900515384031815100385837870954723837450841244043500466163384314414583106673281580423634827058759540288249609060543360759085175788652484780448711215099838354826279570007805400097627102173597309226781438441505968823232628419400133311218882417395281486688823849067

theorem joint4855633 : recordAt 4855633 307691 315057 988 data4855633 9775 = true := by decide +kernel

theorem packet4855633 : block 4855633 307691 315057 988 data4855633 = true :=
  @passed 4855633 307691 315057 988 data4855633 9775 joint4855633

theorem stage4982097 : Prefix 4982097 315057 420072 :=
  count_next (i:=4855633) (k:=988) (c:=307691) (d:=315057) (g:=410297) (C:=data4855633) (v:=9775)
    (by decide) (by decide) (by decide) stage4855633 joint4855633

def data4982097 : ℕ :=
  55303431394732006553199129022087271390345496686519798457881533235919368038957387097722476386248360638422888878877171185407498028593305347256141874649814630230466242607279058555529433782079232554360218888525144204541430023258994787979365912091461700277689775344999214608139232965469162765617441829243596459455955195201978377366834449513059252057546457905164407944254124064345946979429448794159647079969932575746380544131258186730991738587937640660812257205895619433629475958292993020633048564435057987775680442483243687029277336293694845092689341942910477888977010586991513975400525607401966837751606254706259751042326932369179152609958964537782305402529956754816257673177053462072188699456970427156798970869004024984766435852945764576061816280107721193174171470555681705226424361591600183102724105370154415384295897406293237144965519876371834329971748892217553886933599736720708719354830781234014730405054193412720164778720580154196251603611084365572011513830224027560476161094291807906819613584199231203403870218784247035111855366825462461340875874341101705643423501227050245752822931423018671103424620507549949978503505267703250096872488017495019530759075758011158087747818184410962757209793173495135821175062499469013917952294410851721035657031129644009349333857285053526399196827595184486755089075864724768245148538142816361351453359163313754479539053470508775767332722825912662176961762121037873573108659032673293996766703366946130310213022824917229450385874977052546923728039364724275774979171149530516742497210425952328736886447160699390860531716207050799053787589337281791890654307217122472896420790768290056378938496682353958722843982874089679539024935732298542564367249455767708572660816148257911672172705202381588830911228576695235421070663678406869999222671721428678607470093065987918210722614761791478479504784384078952632689384734220084352433600833462098386273448784213624137618385989033483328734612545765419327364808497660581871796539080288020629699360960224222340041441564418444952702348929125743707871833055394364572851343254376475325521987411820514279810469436440411179595025505616800053309633295026356451473425068576731846339355569442078700848516431371991374276669067279181175995815760627802936292570257436860468826364131389434815450012541953696819690739892710776322881600919110482993976309372569733596383531612034467047394383961415348088144951519804496351436853062359570154788770231208750167366349772513571410209013473953620382638460736330504976357621271103547052147743026702944569683372539035836810444252805201085739272924055980040572950938591100830356053723284413005682788487333430843940072278777808080659674987913440129015926670308246998134362527402199511199296967020996042877377507624718309136859376128772197042093409717805183876565844730442920750288578933741112625

theorem joint4982097 : recordAt 4982097 315057 322505 988 data4982097 10515 = true := by decide +kernel

theorem packet4982097 : block 4982097 315057 322505 988 data4982097 = true :=
  @passed 4982097 315057 322505 988 data4982097 10515 joint4982097

theorem stage5108561 : Prefix 5108561 322505 430587 :=
  count_next (i:=4982097) (k:=988) (c:=315057) (d:=322505) (g:=420072) (C:=data4982097) (v:=10515)
    (by decide) (by decide) (by decide) stage4982097 joint4982097

def data5108561 : ℕ :=
  55300485442094702540711247209159013414331510984744083987026087864301565979718864375605083394793673811727653864752739402572572641782994954635960986611609639213404308262921827529377161366694909720478578223482406724938974039839249398431848314364541089027188509105913869318371647042957843206633958636800370104150478296924045700892300071229335491532461387713274961596065784577950612790668828349452868155140552695277601161322500683151689682278489702862894568975125534229534451918064975318104241399788576637442658088893762100440639017112855897843704913739393607283920519279589830304621095385156571756461831855927208923814700624673565170251569369968534597957512768816907329662264065313627531446322982912346051744419168883848762614169520197497281485728780957266621363186139873281979457000671366446555105156225351818201376768016337178506763613527476088779332841650089938062505326914456874507090664518929547314992787796388267652652797900695750435298980154796775332901361929320351060366869078065284210103995434499372551800340842005237753695463174994187965898572096442556204367897981734335669080110761226487200126888161641909070444484913569686451731971313336005826681919163760014695413912299704662587503776145678097683661453680571022621096759018688558743353815190849853250183635719224087401740898173560539269124928928776531008067829653646452295028347893816853761210362459066041441262508133477427804584632129667112397259533587917514645820582139532340706963019729163510307542463868692062877152154508308953861335743224865061658933040085554145391939647869990597569927699198851655703738148903807622408639089417181830614849345677986511138300491504601293037288296633544163053516800780358993727961002740385197115080555728538347312794083406108323021077345641775130049728882433491127463719245425698598837916767722429351639072869504879676063774628299756596896877814913958517819934165098596521412193902202889121350569019419944290115718217026938634369559846488383991880258206314416752388414256280673242222751081552557679080975029965830174079381255976185917915837596990816519183265794318097700447982476979479986113517567862448832030497239168500145514113123412735556781139270753611318790555318921455525019875290660376636974002250624761024660577534632236724577257725211500977674637906239909324067317180885748304451056520051663490744783221698684165988226166175316518038033800434003447617575655977171929236844797243438734412240836871178234383718330245911035935263153827918201518011002879963388139924216673052064393483172911309078030017789391181950795471521167305530341397993009458956168368358747328619516212384763205261616635965743528484493512822964457134595501078994748640169977607595770661018325738915116422742325916858816422092669207197765115723433132696370021203880561400026218284793266450009270864112587178308332105

theorem joint5108561 : recordAt 5108561 322505 330062 988 data5108561 9755 = true := by decide +kernel

theorem packet5108561 : block 5108561 322505 330062 988 data5108561 = true :=
  @passed 5108561 322505 330062 988 data5108561 9755 joint5108561

theorem stage5235025 : Prefix 5235025 330062 440342 :=
  count_next (i:=5108561) (k:=988) (c:=322505) (d:=330062) (g:=430587) (C:=data5108561) (v:=9755)
    (by decide) (by decide) (by decide) stage5108561 joint5108561

def data5235025 : ℕ :=
  55299211487018767283884493986824766112060745045899997895019271102477181903596562083489564338389267071059303147756591589607955317836073027470463074120326066096473784560734731809211453109897974372386473686974548250605583146763478578773236184085193853824685488744868480205225341483742251768219930493530691159534152131124277294491795815105289303191033573037134758084150154219191669883948241918938945386180990847331312749703648619933275967806829477270668478413049417782335079780058766024110748528049527182915396812731125039399124039075045927481953267329245892410858207634833230323034453622527396915961741412268308291342796528101277214087505105397839653264267855721935879151906588750875774738335423718953082091894366649294458184994750531502743974937660468895842694715943622551193842989184028497123998733313383811732680738135213954086952505415677519532555387856801382877889174594839167842414423758489838265850023968590075046264980652989557000033328978973348557869733558955875077955174885717844793219702445129260730682538378231125451469603497902003909191244572029254169763456113111600224169174573001278608361448382876872834966525031085831105227901552491732517145625182529870785426628335624126484005130356516664063288103019094947233610547839839035134222727857758724246636067299377007318234174665877986257248494763958397363670621874764236838600883378562657713432992451201815950298494478092331529952125904418348389495527194127761424130080738019309958332790773386493986967059914737057018718255221312681233380689000364488890262987925062486767533297344322761936071696255522714487165085845156675344702461062918083503970649616129504684400622380057189702154197862168832300115534377892196176173475567844184094553272812675337491720840549352541933048690730042760069238955724502055948916886746150773956049658757680054863082684728214244718802893774403424464277289401105413595599517751269348920702699583359262627537608919611372601116479093919964483169319553608198472058158553441048169473221225693385092264662704175752011530416232416921791686732989009786337050418674480256455927479928507338710726685898220787839487848029842663331768330661505337246992336435984605811168273591403428719120643799034737427580974648896502430592654185689530962525410623401816946932808446348202068356207343700673710293091859740484254386487739435547380821111023172342314351695067435308302589806737002151317398613075706661561275933527337213698919031167864538605227439728146187939629235532745388156272977347683867743877531357249107154243159673426439746758273933502957093606299722857542234747057652216693325865025412514256266644085977140781185382395117984862492389984608012393981968735042034878181789317783999875390998628320260156554513059802901339804077153964213407320856334428719644275401807668177836128132712802239622335355459829198292942

theorem joint5235025 : recordAt 5235025 330062 337580 988 data5235025 9984 = true := by decide +kernel

theorem packet5235025 : block 5235025 330062 337580 988 data5235025 = true :=
  @passed 5235025 330062 337580 988 data5235025 9984 joint5235025

theorem stage5361489 : Prefix 5361489 337580 450326 :=
  count_next (i:=5235025) (k:=988) (c:=330062) (d:=337580) (g:=440342) (C:=data5235025) (v:=9984)
    (by decide) (by decide) (by decide) stage5235025 joint5235025

def data5361489 : ℕ :=
  55298363529191194397172847977688091250420550976499150025264132880804542123187044587155749643782429140241624153612265481199789694479767716212107891904806653645352465651034763501997255176878294574670888073425860816116576252983046410089248396261361774731662831144881795391652992851513907249221056750375365691654471547621166119268981621313471122638853806036870219340475952812737343299027457015799175613912378551561370210118056837713951460128730877264582743161099372364162506240533059104804880320240048592045085711111212084051849109419970401454041295369678961507875540872967253435157602261982601034499325702314736001482199524836832308328079753838601277505684382795174134858112905320252888187951860035275931037574222010690729256021477190759853727852057464522119107923720898022022499543879153596213387018049079311955668061556911371930177261410056327910631056354046329990539857337332078509753217453228566164310282642462439553931372979688476424404433988578279297198879995545040535661394504808867408708601153479425802673375473005441689734193295723906843084632502965501840623509975527433165461586117026254078362211471235483945387405036087953769259334789257319267187796213365321099473532574128207520812199659278586270419168608083892136794879638983187460192997743531805362208648172068570205559012050734076263097779078617545949645565356561594812555749673147978027167890627401474287428851832221195033327252341166224084902021665320790034678608481728899110995986794313908582003684452896382671133264873076758318083169784715799959229640082494220683096290052676929024778691446976346099634716356792282155473313290414815314711316698750252334182368247226526548095894326627415426540287441371447736135085780661252219676493059590928954358034564612708287412417786761512091495768031160294067941506587173569900960043220887605046321654603802034862599099788604368480722281491185053591308961386814102493922195283323377564831231200341559375353443439225626999331580029968586926989579759306682243142080258020458782480658320284948599420360944211465528321003695415921168622992530108243725544732287372834900886836654651119751478212954779982679600748797607175920701546878147448897196747392391504804766283492254598074451025516301575222239839331458562336540156757204209778140777069437711302371039342946324557588725560720831899779019247637162885510151804505536912351783254115355462237504550160248589509280268332641217912060190497056338123984228140609649863062049663385216200976732666653356591668817192170090354117025509118058122649082928069554139481827352031688709046364552521780151011048699038716956256844358601353779994312063188853642957828242251394003603695010341813667027365152777966975881328527922147731270385168529106719748641406410403709437100286048596782971848894115065708136462518994136628551583684967774865187642119890220

theorem joint5361489 : recordAt 5361489 337580 345017 988 data5361489 9879 = true := by decide +kernel

theorem packet5361489 : block 5361489 337580 345017 988 data5361489 = true :=
  @passed 5361489 337580 345017 988 data5361489 9879 joint5361489

theorem stage5487953 : Prefix 5487953 345017 460205 :=
  count_next (i:=5361489) (k:=988) (c:=337580) (d:=345017) (g:=450326) (C:=data5361489) (v:=9879)
    (by decide) (by decide) (by decide) stage5361489 joint5361489

def data5487953 : ℕ :=
  55299212303022280768624926582131713749186160961765610376603905133042567852228674990651275447739586936574879191262299725500335069385370491969830566376851626306958100532371822806711787487010152834230145484212670627046717656109012396925288425916314657131712609823199818215229399119335720287402495111796355280353391906321986067345157708169470315781848398661954539740218880427862227080735949574665828308638599641403542196807848846357201447782519607652868397839026882952174446996179396832445915624174932606557546815013917872980532148350328268842787508993393079655620860911369364973467802388537193872400703946715313468782308104284718453508353968770261591307483994793940611104401106136400435751173769160413363388940616324896247083803861803052702329733706928627646478522977885733206367777322406622253118736573705641205386909061991419589207675388018802548919377776424678219824469570566001411728052780599987294445157866455883099096754831591992968921544561611950539107276574968932907763108930382579662850989252850827004105453277689396517595096848838804314989853303007367758922042665766980208197312604576985352457352485973986436595554663562311715842182296436550801911570929627099902714062997160582960784001394428191924300113933698408618393176722927470008024849727047937964155096281492128745270377757938660024544542999007801390577986198889398820526228517646180877936262171798237453402592732261463863740754775990004239846286449361782029879906684402218315992953679512268605054364972197279738688688355003927960838030826238361515040280679550452273755025389306828168913157318144834151550575216536315803114044226427540185830809665218099277198329764342341059548800272503884748665699630365053050580374357622480662006382222853310185002294059173857457537732192710775593341506796513529177496560342178533952535073846563847568371169627302227156280585345531206107230284749734029755059305146770381164546410834612104608589763864634276850104918953157593635928506073399209493803966305795225196949502379277955354556906302465978712500973243213116706973111888301162989514942219431334355630113607406221721274884525952416713289676868900370422909628555451477058798439835141797474346127740644240767045800783769666318490364188609593486532397614856889109233007662079650275501981756577145278444898754145694170010568539608128050718746529599905797624002024712231220351647317316913791711800137751376267208797989807885691044847826110016937833577178823995580084491362384778302715037639905116498653829381105905337648912202526974521469752734273033134456750199646990689485782793021496187385593813420386123123724478081251860652491407165114341759405823725081911429815424378513400694093815927788668221582136019119870526670634310756542261450941378073341404515399221427615888329096972203240818817450460645355693572700542060236476771559877722681

theorem joint5487953 : recordAt 5487953 345017 352512 988 data5487953 9975 = true := by decide +kernel

theorem packet5487953 : block 5487953 345017 352512 988 data5487953 = true :=
  @passed 5487953 345017 352512 988 data5487953 9975 joint5487953

theorem stage5614417 : Prefix 5614417 352512 470180 :=
  count_next (i:=5487953) (k:=988) (c:=345017) (d:=352512) (g:=460205) (C:=data5487953) (v:=9975)
    (by decide) (by decide) (by decide) stage5487953 joint5487953

def data5614417 : ℕ :=
  55301320195950393642678023711716807659988189653723341466125397127219138030437675979079584794143942424544077295499810134166530145403927937177464650544226806127018025370628480279860305376189647389793349617837651772152421172044887634174382368026664413609347699234908135308326779162172788256368351503143957601301688206496920405304533962804535959123259715122554939634896053244671649162808261135117037914728571061519202969473517711067104210593110060593449752123275455123768722319557921587359171117355583925149532762573930684847821748017594045715351765318797279383636301292744989530330599319056166150555030774076685847156569456373210161878412150490048788380062575752951530170755648134050078291060373495003079845652904389216794886015491864611203892605938005463455272086898226896141647475374761918442752402382052644609593888204285528562916247485719712675205239235798448869708595707547613662525593211242643369232845939931273494919106832434232435307134570327940503353052759851860832711334172335493153041084730415991774985004600986502305877141232112473847228478801294214760217044970744752112680549964908317318692304827289099638348462694354109611643713441730256653638589671497094311322179224874438334595796600618791196806117811794497476860313616058548211026766520408186105784367338310327652402660463777985280625200990464099360497162799232930123720045277478537016219427319283992044440538461399089702354183230745969702012238782862454641121242171736199583896647494624526274583702267261349154998349765005703442837662149298540812361492127685032002954085910098126387401924969590795331440202901681924955057584477887876060719496678057338298909644825782667248430369715954699821134079121175735551872300964008979538444006160779886547749995320876058678791509502672166288726530773319574385120810055230725916874673367687139512173233179767893265945611002246120490768840920172397015730682325497476197076191298552023106256641876549374575460912581153199423323170606260405634533143430720288656295634412137029061808213239053165946324118593106233587549881842533902910044043794054966825754284599678418126055070249168361338155695381042683788030898088802614102325583006545667418010350826968278298395660379623001451100834162350694118192864978632149730817330151971170949234893046031866700637713890215225632843175095663045847610290920606682889544012895383514828234720815259325176383822081217686283217734392791757253899457182230905084855005633937867319535432735062123315941065190206240641641285434916346411821323555040204339535889705100130764152737036261230049041622926662631459625903571500371148617044425372170928772379910979984879273021287945476453984966220700688828407737603842914227412044164938200284383612001377208113640786436328433023187239901249552572452918017376790308707873672155544822927471483393181516576839767917158272

theorem joint5614417 : recordAt 5614417 352512 359952 988 data5614417 9384 = true := by decide +kernel

theorem packet5614417 : block 5614417 352512 359952 988 data5614417 = true :=
  @passed 5614417 352512 359952 988 data5614417 9384 joint5614417

theorem stage5740881 : Prefix 5740881 359952 479564 :=
  count_next (i:=5614417) (k:=988) (c:=352512) (d:=359952) (g:=470180) (C:=data5614417) (v:=9384)
    (by decide) (by decide) (by decide) stage5614417 joint5614417

def data5740881 : ℕ :=
  55300059427198927577157370099524183458899251941848769841666702755559218895241493192259707875392540408774674927622746755700156173881586266257055514701715982491314290217284487576334504888780753369108422531195716254054823766093358177985567482117344582362997238509589128603375773163173520952972627517023551868897944502003672819329862035564719349978549471332751183630785082226817559140261182743203188147842305861067453511382850525371363680181071551953918440749498847916122698045892070212555765948143839466962991725336359710884396369010531830436802342362090169988561506427449724399080928908764740813939132343302055168334563038106891027147694631604828206785800879881981290147412944795290412534268850057145220645073295264075188839652422169004766328323493007946896000229722029947753911169106903244854537598317161070184767665581413450968305303620132531875062488230738970437793707571064789938877194532140545224508848436535353652830270201934287871590238674063990465881964755224602873992453813152317951272507516746495632242113519285962677232771224965104317315771978946325729236087681834679349299955323297551031548535050457251780343056961316572984541853272256689196341295469137297488036333801075634858165776414700693989757117710812369350668982637277000530798255066433127717748882686757617328220294851128038378118850037435276668631929325660999624905346190453040620909990457473035300120641118195126638331596877929063866015171710436017885291772626825669377997541673399908420131116655495597305174002882173061947379242388478332311043803705647465630382824741245904963133244577730552141176038472792922165372420248095920659763853111823487682651600537868066839977554814505945318042218777970022437423730113300246780645270456300743930164505378698767567464897335811895895786756081664658623089649549354395188309214335854409634989067605473224236944654058704238942064991212012153629582332571248545069278637693453662016352190625283082786604098535228091889691922759709909965109202861632463858967921172291328251014930719728266419435308365447847090802695583633790775098277059636652785956489141648831181071287288442744945908824297426651597813904809310294176991284208937451099938534195054727379887071651263870181236470074545147811357057159893219528466035782386108609550997256161873369950184804782389618969308954569287534368008133363170964305233456738747636362903174218687129013722009396734732121962648523560245657670518972910881310172850917647409610533171339181482664158828108544024196321545339090909110331979768174589290889011969168966241432520273364642403713308547603249455469133591647425912614350165607767569487520997055859976044452720061274681022680159204652224048050447028621583695318360650945919899275659349689722631809708387687423787212294960339298546691392464846574048467468226632950338158573800114481059755900370064

theorem joint5740881 : recordAt 5740881 359952 367459 988 data5740881 9384 = true := by decide +kernel

theorem packet5740881 : block 5740881 359952 367459 988 data5740881 = true :=
  @passed 5740881 359952 367459 988 data5740881 9384 joint5740881

theorem stage5867345 : Prefix 5867345 367459 488948 :=
  count_next (i:=5740881) (k:=988) (c:=359952) (d:=367459) (g:=479564) (C:=data5740881) (v:=9384)
    (by decide) (by decide) (by decide) stage5740881 joint5740881

def data5867345 : ℕ :=
  55300057767824890390876882920834155420173371542658952813568890631717582902846123019937643970818587805283858843723640383736957112733974595918802312237336282042996029666216403533602852697672209483173612373135400973239757062525423650777746509117267791688052597349231614072358307367004573892513429022804001923160458048472108702974444016630993582431024723012545122804828751680866315898792215978575585396472635945567305333502788655041425863077315984744813813232169255606403463122053051778399893731460353293751731515961537874510011214974052023837288399824168084223130634996418092558650442984944281143486298540788576617004539065724577148261860310683288221017804284617633622018537115275254868409952074369987560587140305367446367078280698546671495862026614825033565909050820348126057133542527199999774508395260505321919354993324198867314666258168373587918032486064337719327015325366386331115994850615667444771306842064711786285456780805673345117470308915791302980663854397351051211508432170565803835233991383637216455484590177723305369787292382149197111890094460276024840540426502094708522894990484431914604516334839422667997879371524214693741445068241007945650860172339524442296088283549685689200128451343345399149719691978272041102241235727269801098297085684414636668527178733275489439817045932942919716274500558841361243907528234291394019247899847289455556420001159230167817136649056203108690297401915966674346798378437445712776992412397083159403633136815080409970348287456373744791791723309505803929016070751714606247063862438755739746465140395497788061678398719748959844089656006388809722391955950150450297788087814734862174918316978896930510719853961066716886396229077013848854376226755300548939600259301340480064354279010095575049841970561160626619511035771863369146884447960622883580027565732051429271702446673515188074761745467329468541389194407532610158290490086674110211913690971322505630189305340238107921988623351177142346518847513293303160382877447921188585396420320247706153687521495337909143757071324410492707816384655906626909083381108929870367771771137247958614385110191283992333884730834319123414449581745854141664551249363101025585208314736534079217957875303665943360721150195207230200788865920828726246028590900978908556207128526819947267149128550201308916993229690151463450012854350849233626309603098564541662741102568779582488609817295986323726002438840397963731742064739489591235775439548809624421808563406055231499069100798985150291212230873906609051585265561446257658831538250022807811230421016995125282221898347679988710204247526502756328386729193323012689920766132872173470824580079562833033705961581798879877454806590802860452945086639067267231048042048351559761323198682997705407408363731889716124110616847774120732292732896731050595947060729938102798980384979541137891

theorem joint5867345 : recordAt 5867345 367459 374845 988 data5867345 9972 = true := by decide +kernel

theorem packet5867345 : block 5867345 367459 374845 988 data5867345 = true :=
  @passed 5867345 367459 374845 988 data5867345 9972 joint5867345

theorem stage5993809 : Prefix 5993809 374845 498920 :=
  count_next (i:=5867345) (k:=988) (c:=367459) (d:=374845) (g:=488948) (C:=data5867345) (v:=9972)
    (by decide) (by decide) (by decide) stage5867345 joint5867345

def data5993809 : ℕ :=
  55299213130276254862705098557871907806942862783530146642359368977491359254867452089118698766197606922885441799735090524204632836411068588511782855114087219498820738684701342627892371098394161346736057839362861593907943281426526825605264070985659796550511715257454491414494115739287838758636013519153899113660536408967400897055573740955890093149595156480403382334303928736650781585002982911249596336809330632237971241743193407170345980049251514335705504906959309752202273918318808208335653833553668345338250732328062343248633524255697063896954206445312289070621405628849105033416264325230865546392067544578918704580147104529329499317391224880259345281991198281107145782709929956563007122010341688996042157404184931667595517479470507319378446776934273787883312400499457017631961322224379812420265681865453369285873607045129472700109964865199772900508971957192573794004428666849604178606104041374604962043116890872362800863921785925052041505182075387833696368931832590869935602415968400734058302291678696036265548829183584697481854112213356651973823395440729377947944183649369595949882800107161057218991857975778266455244626910002969662783066100013664788251333860046988473885112610701684717249233959210707426070286668545721524901796514522242475796910805532564554185628777154179035866336574284173125343328878640502302273504911936092073023222595825295311206551374836642695510339814248050248583514513820086019949675112922561266575873454621120690855860929526813844313625958442902758558261818716909946737628622361731183890442468267309868552177311970853119131769909196601057873799249977123339504971221217717238359647106614774432370703943104186239797389704347309424089962256067651179123295170530744841836080988504548770222578163397845065122091108713533551255873381908778339487650326449304749392366688665781124364402516315349242157847880021945258989459420872133399052310942956547312871039130200992017401241041628312517369693558792807429379429158557889104107467022918480238977559382870562055847583638189413852191836202275983654302748507386409442616441703015287729427934225570528253290195520713884277211097249182671072018979933155470267909588143733555016442958111962614370684092482901169239181392024350392939395236904573245379380052753136225487200997862446217081629316682406567711199498325118577785198045763348562863794649269653671326961213705783755415373625958627462732052636217763076344223882199536128401825794658539466558992414687916803317709276503097591178249996458886382273401241999242417300105393283435865455249410231249965493313081356868762702408489613857064808571476260329922928378547121369933384087169690805932729408917542354581229351763542229925871899417794237337647753696061233848186671362456308162620798399975649753288527819920295519058694882634618445410776222142291526639944851613898094269

theorem joint5993809 : recordAt 5993809 374845 382230 988 data5993809 9362 = true := by decide +kernel

theorem packet5993809 : block 5993809 374845 382230 988 data5993809 = true :=
  @passed 5993809 374845 382230 988 data5993809 9362 joint5993809

theorem stage6120273 : Prefix 6120273 382230 508282 :=
  count_next (i:=5993809) (k:=988) (c:=374845) (d:=382230) (g:=498920) (C:=data5993809) (v:=9362)
    (by decide) (by decide) (by decide) stage5993809 joint5993809

def data6120273 : ℕ :=
  55299637501911386440236726095691509275889019804159451695049308624413388736112287401989842653532932235827768729290261608431550642970033107152116994298545073120036577482672976837602055434063527508450442753584898722814662013874035046195041639976199291120391238616868339580374140160342564509235232968842822550002498266077364483346760103741056068685308518736003700567362194261511324790913692960068361139169361039164852778181653827703936736409813224634425071911470176330535897129505338685650986530269930029885851190438518677213705410528967920341018549312036246000685712025796680334043937878867092475401983135865494813715547767819983899561933046011720833115213670834826122619728483239331975850857063460841676979903060182379234059802452158082274256759595522292892844503931289163439173335228536334634095035131677393994764497953682124194189077500128388662772004098125587479401571932988385525810573514624824142263372402444183719197836011704392521702621931742333946911736058267427446777040208077746479434814716529341529983410184031958804805446146626727907973214181996145263264936557250387903922163158006250807798355896030055151800515221409790491200523786663663874709196036124097798368478504630812541517790040716511750106375695611071556053603206418896218454822590855260699558560626983461589799509656838658509098140683127538055381136740170980545820815795967661153568172516875384584548985455161374022912500666929367782590214080869568450359257120011053749472385925119174593677570050120804392322899291219043657218852161488619083978630888114943607052542199171072917997478953005772231364680522243556429343309230100469563226683976286464993821613951576809866759637094530562312679577269492474562295789302400567646980200252291324608225043244554809832496281215059974953919491846124951308514758169261458133307418535406216341630822724338396852445681159965920264493599520478771272342637485818828102577569869697531919457787260026604635382794895963157307779145048144335575626886098563358979291214085786552490004435029689517419024563423250549326018228284724424751518082921304339446977634469054697826053301196777143348863262156776647952312264604091982251526408382568472466353604843487977156575538167768897667442662442102504756642913433512357155804559010518462048002012835904592925090376571111629332588745757701629953462660242385591341776653600745180347326015986431317717957084999092310150739010769405898511081212449674686921795175330556549070395312905771629191536772151518757070072502483043108875913503200477467846728358950129235207179242257067251650187342010428454826357182714497077943435280971098235096157810451816896236183041190682712979696260657208670534773492668605110565173750865589903708021474283258166368316747260448045390685046195739519759570145883375641410127857203391016820890808203617226192750843514666210198

theorem joint6120273 : recordAt 6120273 382230 389724 988 data6120273 10068 = true := by decide +kernel

theorem packet6120273 : block 6120273 382230 389724 988 data6120273 = true :=
  @passed 6120273 382230 389724 988 data6120273 10068 joint6120273

theorem stage6246737 : Prefix 6246737 389724 518350 :=
  count_next (i:=6120273) (k:=988) (c:=382230) (d:=389724) (g:=508282) (C:=data6120273) (v:=10068)
    (by decide) (by decide) (by decide) stage6120273 joint6120273

def data6246737 : ℕ :=
  55298787094457548856359916231988407221196494909788506345412174015770697527032150089650883030785921516093613897510683035050391164019332368661419077566471471485903761835129929471661494877564717980927856994451757136204169577818714759451988885555956823307476122253991276382653025707416660391554335242583030293512893034407984992428649099039661801050172483021909886951070547953653616305208993231183614801207877374423932937158234562793438263874092845057802367283422192324281161520158317308509248950898020902784898121435215096785445945250778362595136875846076263317903112762704494742419801429551777492250614222192614729779680956717734099111277437231380490022920548121072667876222626766401650750340344506380349129956302949899142958320051273200966750887076373302696827940579936995811845788846667052807567037833938507647716390378458049017321853466127994354610470411497734153840992489310416107502652961965854611908860611743254837268784299525366780022703523543329577100666525087973633728056937508736737029786101470786409566561904465976033871618038402434466512222060885457816200954148131192684597965166442254852113438302789275336152564611637921371832273680202138886798499728832748977481113225570112981196488728503284627559392309938364513396178162856444494221728148465309186658802647589847038474939416392221861460699847573697745408524164838659810266783195490416252956313823264024915961947780783172838841978857070437371617743672380054988863087210057683031531323997981762197621599489189702292737877451974228553897952537506399262599655913376797921930217857822174469136238730978561936463583341712120689970922798590331556254792444156992656335526445388244632021053595642750431250871951152720333397143898704891334003488435956936865759931229870715969465851687680295286094061258331748554853163999051219122625806493453230654926108110366973068938390612086227158438615931845092432063265498758612723088464345037117766513859985956566297042982847860639326645933343180031955901454431946239641391085902927854629132492009981585185624961692816077948362527949283553365598118813475738623875945827070600931253036438250046713414297505235650893716371514870680359919870238283377154623060004447878619457606239991240028397193674490634506687865713997183920257601698346820765742787592634234806618492926478110229974682761911709700929657438686866895750206328571531535811016764311083775656069260172247440174825275428086179603691431314932165966740206122426996127536278562320943692749703173966307635463298911779162528080198076564076809543887236415000536393825608568477357649258010393053257443115745696612965889163247030223936783341853301026136533240366542271901488310005227525472809327773464474083972225722809839363770386079763851411318110853951870386795871592631201556354818571155753460774964630195589735332461365136085920009687408177372

theorem joint6246737 : recordAt 6246737 389724 397098 988 data6246737 10142 = true := by decide +kernel

theorem packet6246737 : block 6246737 389724 397098 988 data6246737 = true :=
  @passed 6246737 389724 397098 988 data6246737 10142 joint6246737

theorem stage6373201 : Prefix 6373201 397098 528492 :=
  count_next (i:=6246737) (k:=988) (c:=389724) (d:=397098) (g:=518350) (C:=data6246737) (v:=10142)
    (by decide) (by decide) (by decide) stage6246737 joint6246737

def data6373201 : ℕ :=
  55300905711220794322960654874161827056136422322422288728456166335395201232921715116755990004071581076246086003462225966537472157962837705977927896847257232174282563661018276477338309251778778488205856855665182895137924100785526006483046994706694224529123347396927602601339496744121705542354495556260286078032616577842746807974281983236548605477284768843122678995785412901548716930103817218135710039640724453268467695773512257103879055333943659654054679205036436078821963488233227269485660840103992234864681470523337430185716337440363705183924874574562872595712929096101119598430438015866083566505256598811849591553478028515002532821966477140554720290292963646105110409133159038142684918102436614676265443872279449681867878728891357319675695304378708069132120526504975536832195356906282343291402774314128020010537820449013571011764439624002011918504508808825652095410097572527009187527888549976342891862570260618380307634179043173028458155702472817339443560361064264394758421304366712242120939491565228995055092058804502964969577272976204189738996695471280540968333034258373700936610729097208504779400010184240181084318960229162116536373636412495852763978500044180399028956561305016345285373929363810090910942797663484977202472655713502187565446501527123474614175102460948492470041149004879139191096281801133808413876477751994983617226713635263230628469789808633225194341957026611847631394807533611861614743130371786076101987454363060813924073676333866142142638261480016319867467114153481605242704899665547284062913505173656337611178974403471797178700831597398186936614168941070066412467688143836775436312187179590353911078576430383872642104291267374599448413881289074159452877950397451368143904418100123454465574245339606443766584025892202988435038255396552381360780106780390345625811496854088440311467825802517240608104596622946603511168154836226408577334043449071965016436423724673797326685693817874463398496315339023434081591569857172851932805469582372129626181339360548719382757877822940504521293210195687641548395989621557430366763900736413194945983077823984693993039594042538049950902157184461445878309152620665079354638425799227008688254268179272380915543297336900028414759313079580001135031712963473662768588692804756240998815092664779399842832448452482718304032842064591246050752134744954605198239391884318499829418442292178073227533650147277915796177045515240740900650634608865490259819730263302055626000807686311213864276105635746251353566422293920745557282959220178915438704817175208439955818100245124953042812593472697170633295082826671778872191686278742531576897174949712649465241812070071727640439585395793131800841323239881798050321377533222183874399997607206325065948229355810696089774539896284932208777919817598868803628694306023550887490675941701161768873082383382220202

theorem joint6373201 : recordAt 6373201 397098 404469 988 data6373201 9534 = true := by decide +kernel

theorem packet6373201 : block 6373201 397098 404469 988 data6373201 = true :=
  @passed 6373201 397098 404469 988 data6373201 9534 joint6373201

theorem stage6499665 : Prefix 6499665 404469 538026 :=
  count_next (i:=6373201) (k:=988) (c:=397098) (d:=404469) (g:=528492) (C:=data6373201) (v:=9534)
    (by decide) (by decide) (by decide) stage6373201 joint6373201

def data6499665 : ℕ :=
  55300904072791692349458845657138658739182223474489292401287064861532937217275134253696576540420229495670288661477195745832907169558931509073788114462545759401180136325622451705228400480508700870053584112636201134063815534426393219987640912884070161436932487157676348358887073156465367794145145613017699288176190937054050510747745565787767001241310954511377575321633100433893784903208974228760414349168543104160087488708886394321090379047825275303161180915751485937031481027356366667888990637627971747747759805214618135708636541553023120906535973658499714957577060726473103982409916303140538814811917124380659615315449332672864037975576108350491269980299350796973106328675832896522824072906451535199348757667366807748332650952174416135503187875267483514148995742713071880317530833053798525317947356847082732035264740293426707297854699252706611136707317237549171039985685306938741259228660543050438054293516199973895978275922452527332745864485773091769727422882633730494197923877549046927562912921970383992045560392911735228228067851271864994987944029129100511559430575990786459687890193300277703827816344579990562991449225797404244012706766185106355658468774063589643826805325889475236870048320983163853644949920300175986126401357525678877247551127441235929069713721101357904155120976477378761832540131220377613807230262511675646529226387286927991525967656719556851557915354070283336879337738301687058289551263313430867621848327401885157528974868714254515189497204033793791385707167252374312053417952387077243692966417753270542582901061936760133230448440956399213711753220695542893428557149290571453486499112954314861160667036155141587900384573297535261337316225325215861715712056051942730825397493083922507701164236630781037090744721174568066579630537840607132899922004899680696263778738528447572805319611842605349559552244892090395141725052850304182554380524024529925214249855023432170083936416746342332332301035412641787537555147925223705144355518643427598995688179358837621706095420249244533346314830680298525347384917345987817616214707885467179667795651363532366074384624088281442847864816358129505097614430867460201433557792285030722170657961896961594338381416191001880905548139585600093925376846190731474789936726559189397027422275377627620379208831503957841291824770914869057329098390994678405394017276873489138951976944523884707521888917674122555530945721397262700279547882987388603509040150915280991717870564246241804236964331395788840132129004463669389525282284299831103987980590542165962478831611371446203661243501796301741078714343774762778310063530483668574112210199431999954376253181440561373964562725757813124453311767571243452563566757074858831913833996473782663772435058525947575851488383565972936148010568527326419538525089328832093084465910682274271963687955125217143413

theorem joint6499665 : recordAt 6499665 404469 411743 988 data6499665 10228 = true := by decide +kernel

theorem packet6499665 : block 6499665 404469 411743 988 data6499665 = true :=
  @passed 6499665 404469 411743 988 data6499665 10228 joint6499665

theorem stage6626129 : Prefix 6626129 411743 548254 :=
  count_next (i:=6499665) (k:=988) (c:=404469) (d:=411743) (g:=538026) (C:=data6499665) (v:=10228)
    (by decide) (by decide) (by decide) stage6499665 joint6499665

def data6626129 : ℕ :=
  55299214792831475799836608251673217030330180366338668330669366266028443824442722524032534655504531391374314316362362818320964773601060586666203591505174351572196732237853313422610678407746795725458932376195620393094498654050754195158261971884456147872209191636932233198096573099115045601784186774766897770972435819553102839166589641751796280082155043782537519791555856410400567448394731708955979767743011804203791121384177205125163445129097928956905052246111352385760977466299250604558245017338154599172401318471088267718916903990612718365682445817220473277927141628473391352746980747283367334726021109065644843929011815539581074114241990400877543405269200307335421809615449255982192056314542951631654125388759022162793382884284904961017851535994032148044043447598023116982892549855713579282326909934984183293782304067990228371510477040364326096948756681560596377736522736354679755675764439754457326565174607211920739212811477235527217886536189914962514830867211721123087920515440004427248559339615447383940840725076306856977493454939495855177266606239296315825868492965256409533665830874325633359426345031296329214702250770405484613160074823039958893197160454736228784943171123774280150139930448390008419253053459698132140509117561829048622216060615959171031551248830941063308178035005601591656998255925529081491320149409057634743104108298980905330907151377349435276135930690737002764691047898865957346311868293425185301625114148481219426578043336573265343199794886119474515114797769871010250561736461120964837761067936902121433617574732891907336513951214108893204720766027672959299980903553052974601534358746213368534252940114579461049607160575613297968968854406767208130513862126772773152243950550474140893545329331591737678564904901376979568834682353802899024751391571661223959813913894964632020719304588227652252576387289486943458607814209120557861219154476782309580747122050927467133285027573640321204795759061736936356628087872591637809674999102784552320962719276475604481387254777317517503075760427221270762716152261803426594507235593023531900181972681939786140836804277283981797707553206505331289865182427574220627740271836714369665513328448751803553830675340754329431923308713970688618121458546693710950661131952023445099625805937636222827359331371426477329358510008696639381494653591262056316275635552150212700593831610985526056358309856338425816660801747241817423901402370152746956497455954197598408412051561663873267949682336233547792035330009310700988317950120284404719683491366970812620379704452946453040293868601442416994388015474731212238872018994308922804415672426522471668913986841815979228085737776910603324909618714650354488285273790692118212784595893756723641995691682241897665451185191331425363131535326523644638031545210061799359727696074949181438824952605651125983

theorem joint6626129 : recordAt 6626129 411743 419066 988 data6626129 9445 = true := by decide +kernel

theorem packet6626129 : block 6626129 411743 419066 988 data6626129 = true :=
  @passed 6626129 411743 419066 988 data6626129 9445 joint6626129

theorem stage6752593 : Prefix 6752593 419066 557699 :=
  count_next (i:=6626129) (k:=988) (c:=411743) (d:=419066) (g:=548254) (C:=data6626129) (v:=9445)
    (by decide) (by decide) (by decide) stage6626129 joint6626129

def data6752593 : ℕ :=
  55302162374272594074972009844337308799348403425200027438336153722880371172850682609674001121198486968537077176160886707054577003839808712824207849225136996723942823497878168167142152353631722549989789910923007564788727137301485148137896044501839952792807618395180670946777539520966214812188832627442114017990615937844528323293843021920691710120592525171674507972335502723713393103274095208809963625764718519044240180556025075306269905084066180707218366953969369491568278981645790878994776036249911472176854558254036627693085119699753124355323113889740228888702818077291340592425085665832158278917601638106212184272457144044826259306251978915319094509822029333172671370972492856552877389200424403316153685669543858150265337954029604097058653746614674779973364895055699868924603757516784775331751783704057485823353559150775594778203261391182064728528632323604326472870568097535363436151046154678696282002105083426605388106348208979896919942156367690292173715962165037758486295444595265535805692678938179155232667384199270316659309248163929990672884013157138890390435762088732608263335422957481155224429080514596247972956852302963923471429775171086231843562017434244790531137222840352076931695889612481784440432179618195528486588517918438223070357415546373709022652230525755879343353049521693409586898049377425942574586044533649873114085367352754071733064652988947693985399232541960288482114838160940403871430010546311403824957323151616674779472352750866906855608511384164981630785424216084962271464537335525179623971742286401816791846675595674913735504087238333689142194813127179240319298349674431167688728808357983043206325574828541168509145812197042579854236570709785153445292520263256719358413170165667458649355306534830386427521225244094303586203223731606262003108989974949095694716865529029105198203103893702074308150676413550460632150069667721023905003018836226183170202350866358808520145085738381583332023687448931262006480026330828307879417529963168541998518297918591904074903076414123531947880427609082278650928142074286139977231246966345238115635405444068107179385914614524770424384654296937217212534016199126404455072700216606068581332629972596622157782407654836215850143098013603348639820320943400892327919278137168508122543628517475706291436747646894962808392159293903392326688242405953091087811922207280928027300389983423539723779848691383085370232452517668392332937019635645601255339124063084364145949638135812163338572446456620663504355189143896521179224804838689653012328129475403328057617365407071739972512918082854220615131589694112166205857579403663221974115008236204978628433546866417787521215415616257419873466042182452669394785833280912556140282505234066756429481862359865860781923292595357447624343347032317836245018999271684705841495995273917145889612556673693934458

theorem joint6752593 : recordAt 6752593 419066 426432 988 data6752593 9567 = true := by decide +kernel

theorem packet6752593 : block 6752593 419066 426432 988 data6752593 = true :=
  @passed 6752593 419066 426432 988 data6752593 9567 joint6752593

theorem stage6879057 : Prefix 6879057 426432 567266 :=
  count_next (i:=6752593) (k:=988) (c:=419066) (d:=426432) (g:=557699) (C:=data6752593) (v:=9567)
    (by decide) (by decide) (by decide) stage6752593 joint6752593

def data6879057 : ℕ :=
  55303431389900508081669273252288087466607743053456074753597010399694987943279389942904036638367043664143896566890284073480945408767418862039027147576515506060792610410490778616650757243070691238738048408211622222044980911350517657757752559024926627784743607584025857375747397887155024867573217405338707379094473543393012343226445330837413559390754855737228577307962465509461478858519790361650719460455487440170652933774147303946700416358262263368288312805735897188044806090893915192068050769673801186676025779849765747606426133645140776947072898040155087167884544342809518551630330801887036332374481290021498301272860847453446970890669058833429144960707662142434397143628380752040380201931667894645098069950350000360997412086879891649868684412425800060382449613297066270944851675868331927345784136462915063262987060658630907627768720784753495012331239001378000698997526500660630277681364878605653483918927645526214617243649917119577823738934882376472647349157154276486338090841713764666758506145032714193371032576231237688607170872315721366857210784396276312653669631455182639154854859913470538165695596647669043941661177775000830060676412742063310033190900060773253973489749277141250701301107332724309825060092096143308837683343988819153715120154831483656308768762058023549077536042759705325009261236597876150384791485987089870627680903049828054066449734119232318747985487166689038930681091735748689737905965048364067197301576874484880792581659336161994382811939383651685901420444068928672303580470137092315669546173225749906119714462152639733635302723293953000747245962808484528827723756901283313814690578904491505845301748919389250073013029155329337619237107216642946672353712965686103501046715681488544948568689650378531496093698865954122739021078347713445480611213838449317480255965164081739079774741845185869100787555632194287467202084950965447323606545184513994781753074208721457294945503354637512187746217501530096911332601951162954477966439773956881269972884662090212820473844692706829007239223192968728294484267254128367841959435716737013201277601377528851516914574365626089176327595674127773241785207196723301787130762401486628844420789815615216606002300451176082002430848556246937861068015569709653468538646453305956129098326149915552088026657428298585329343258179282245340364612919554644481624867131856291461488303700622205508626433614804856824013168832422194182815705647030374475876767795768662227765467928890976770893104126487356738776470471592831831908322402988777707429449130987540709257311164645352416766056824342333298015097742103951866662133811625223538729145779940434309313057670843621811347182455409266056137534741275274815866365011249451122086729933802767436978783763071119459239603312050567056458185350664872174136211408628718114307626656276512498544313877268955200

theorem joint6879057 : recordAt 6879057 426432 433757 988 data6879057 10587 = true := by decide +kernel

theorem packet6879057 : block 6879057 426432 433757 988 data6879057 = true :=
  @passed 6879057 426432 433757 988 data6879057 10587 joint6879057

theorem stage7005521 : Prefix 7005521 433757 577853 :=
  count_next (i:=6879057) (k:=988) (c:=426432) (d:=433757) (g:=567266) (C:=data6879057) (v:=10587)
    (by decide) (by decide) (by decide) stage6879057 joint6879057

def data7005521 : ℕ :=
  55300056121395661817105050488673455697455333726864096040646445188228411917539841181485679606728557311514308276171980639608342848315130468163595792322704334787503063052530378564393405749468945492134995588002258332692138327510073247903810016095569832879225603486314217783959750993782664785624544088351244684347660523107591094497579407129736119468134752271563529107805953550568247381449387922051645407852097206539021688933717694261667248769800932395572262087819839418800834166703091930608138147474283906443400109566452250075869280384170470698133661686173605271722783464578242086513053024449117838802599295230019569199675460735989114927968821682538220612505522421823848237433958487092778803792814573780111373306015364405793880956026770365989050558750182395764001634459922773190642645140383850526853613477266694213548732946458578743840781807585648059900742815247026968915034807295948581201179186676557658873263752752088956730978373068324516671501893621794930861137819774124863941568032918414574065585000610962047794784509494130363474234675684213034594421944933487394560873750836429824625053962949842603452509266737875773604821185549789403239813209725978080957468397856488246417849153331172349416210911832628261869723267567536417230843925477215171362399835510819214268030171308032245075906185773403476544680106896286144263547065240978154480755361141755430947979016294649692917968880503298320509213905731327476213828585285653389907838840725604353425656981783225297665808116028448479205010166296370343705695723699882519838157601091520187269391617230662098404486348841145657935792405920015022331940939527516715264193376235601328224510879195335272760834230324078595061035474081207047961328208579730652150454999304887771393946908512783502675245167713961517074863305416649549773700965645037478827525535108421355079428771329561488604806044306174725752486033617447027360000730060122829277456634103663254014069520533916585309835733214505056701711983786542670027857154264174432399559344160501246435672332559282340468668736812916569467817121743313220485627262190645386688398131137037364112384941825848640553897729814658288077786558971064734978975805982175721098351966270542763872379904466315660316072089349322288142014157541574489321570685887303032205377206642361319879318343078700515871345889288073956346162390561187328205183021132544302336597449099142743996025630046075580892189706430216398995844179450573626646713976245440951834840585809102565031947461675241668780870842022480049128857848201654096481786891695693674382398630292397850461302925602122975202134160105238632638624642719814706533990655501531026015307100993074166091830538439786845489221435713378229438924554484396322102077120690828098511629095288285377185914304368995850056921329398299884794342427597004113747898322179976160230911334260579549

theorem joint7005521 : recordAt 7005521 433757 441067 988 data7005521 9721 = true := by decide +kernel

theorem packet7005521 : block 7005521 433757 441067 988 data7005521 = true :=
  @passed 7005521 433757 441067 988 data7005521 9721 joint7005521

theorem stage7131985 : Prefix 7131985 441067 587574 :=
  count_next (i:=7005521) (k:=988) (c:=433757) (d:=441067) (g:=577853) (C:=data7005521) (v:=9721)
    (by decide) (by decide) (by decide) stage7005521 joint7005521

def data7131985 : ℕ :=
  55300479673802112089130069718077020335796665276366575418981409190240339076207805338015304570637606602448549577943856824394153587573657725530927035131874961450966760527686314154249434977583250835719560924790148432524676377182903669615804046692660633129181634205218677207050973940018303060774706637106115189590390505014129556882537207355466434883179942827272082690713861927541887071983328231472739808717010051669862042210917684060869754760571447247352123317329368008041080754302696913703442019034675655467814984574324568179858614903252642323843435349549931322661535974904668442464517491523372174678824122290111349067577279725820271314365175158248480187147557203286356335345385445296931284733034373100953319549529879685445180038934698793095557995804480347470364199314591583460593118412833745831193409207783160491916090496638848519904453709882184672660520421689178114356541115107056227728787845274361835798030491594251305121656249896493458225260358168124164656172694414255722915412384801333828479697985574817302002870953301936465967784613008063960936507893969008747761723521868564439525434442534296665255658365491783736315658211472998175978861186550293077779952416824565080870724365166953632927416092578586629719033377762990324716819494295552220228083367356217377634001898410135913566380152263664174682176780153028653575974929453091846007804374652951559037484465443331143783461467394888251936510428902385982987784024563330539323826380816759060078250362714571640089234459117601876003825299758859228210911249120228277490017063740358061963517294611224144281621342779659139025713600391887288782828386664290814992081327539875441792394474893912235065180355573303094408536032458169333464742037988550826730259135959601104406356419470098826246821051025651685510585121027367997719124691314253254220042795634899018837491722124005337638162685856130909305778832570467079185980966087008982342020603107325374854255190808839927247229903543663312200686025654028444930796219517131992312317038855803548879759665045237206380365084485794473416728611205895387425834616849796791531716170185340694947670087312222530593050646699696657909828281904872066273042713439218515085079013924749256317780377649827797666295013144769986207723880517679408824207595593911635212801134943363171405223191881868162009828619347898024956623496368826294969207741266269113648992096469820261957931165952613248928344405066479434616846983971906045272978674652919160484615270975636709540668779197819412597330789993846359843049015754667791794644759431117432167039964444626918908529587554406022032901995742256308256691787046414929792156600100132044609387438705843194025869411447936379900087974099738443556356880636120437648299891217980592258927410553113062043558039922514159745656015640616051463806703538660533835802794872969906331823939116251499

theorem joint7131985 : recordAt 7131985 441067 448458 988 data7131985 9406 = true := by decide +kernel

theorem packet7131985 : block 7131985 441067 448458 988 data7131985 = true :=
  @passed 7131985 441067 448458 988 data7131985 9406 joint7131985

theorem stage7258449 : Prefix 7258449 448458 596980 :=
  count_next (i:=7131985) (k:=988) (c:=441067) (d:=448458) (g:=587574) (C:=data7131985) (v:=9406)
    (by decide) (by decide) (by decide) stage7131985 joint7131985

def data7258449 : ℕ :=
  55301317735123927027342999720182204097423724425181972416806618561081745139714808181041761375495400319699689349718375685176511754952578464218428196011916792344062076423103019324530150114250367425316124947543089616513681571461129224218839841504004641552038856154960153331598016025432149916905975722300547714270599312770594048749934193428530729956749887641907221432864237675694117939446090660391008174560939595430147038290972640381260444559660762308608811799979342061710423314810199318484371437402091610983450150084841196916045522410056220095702273329095968340787411946759144900425852301995898188964224827213724125745873834994616795897200903551535906580161441810557733234749554744554605247976663062536382314763952168881161434122147342293703651638900373463806717870347784201885720805066246860249727481628150219886861546952756663279819979659256774291937687715796686716379526462328231633540960360272548005206509504810068019492647498213873262390758582157659851694408268119540299921407024632349543616370569490660473563853375456893304766194976195790850006210441178686276105961987747418596030223929592449558972906069105966369473502630418606455309902459396464708258908790240722164375717819033033526763343668439198122221984602036863161385909264892811496628562373501437592286059063047880312285423412244234590611053806246292232448897340480803504696916954060757022119621755063820999292558031729689530387690868972939020445896512609208145072861392037016227885589694598393183873544280568755047397292610074138634426273698052514215080667221566157799852920132486010070387422481206563312503960598627796695966577240344529578071448211175064666417421057283626623824282019568820059871910933798520566625495654776220546573531598589721732468852676328553046829410494151125457339802953798874318437585728196271931755503999354520963799398455513782545658058828290726656336554712968813568027342834214340609750976676285026887029002881137269934225121287704190931143597388014676370622442618159474408503730346969161475721423125038252256294358384451200389784293589251256776099540147520503621510477624884227949397980772521318395653776403398710745004346812736816412750946302449580470644964302415292935115987717572088741976298513930989125980651860040169305504686344022873386508522810140889815720478716250285956571195507857978990944129806590351752523741141860794033131803493369796816472556366621273439910690091956778204634974890062439964591012556333276917465575318586338927974729448015284866428101402373068311341760721942685196083133425478408941650149311146399143557684266778695336442775565426495594312374055678117714027372993749085728673686363846789530602382935947229856976911052881390005195346052767947165306392351613072963438232719675129998156585980429808252219005473118416144101570835897059990370456731298741940782002339078133322

theorem joint7258449 : recordAt 7258449 448458 455780 988 data7258449 10110 = true := by decide +kernel

theorem packet7258449 : block 7258449 448458 455780 988 data7258449 = true :=
  @passed 7258449 448458 455780 988 data7258449 10110 joint7258449

theorem stage7384913 : Prefix 7384913 455780 607090 :=
  count_next (i:=7258449) (k:=988) (c:=448458) (d:=455780) (g:=596980) (C:=data7258449) (v:=10110)
    (by decide) (by decide) (by decide) stage7258449 joint7258449

def data7384913 : ℕ :=
  55301325149874024987648167933906775045195575928560866860811258819004380265206228450469894173514899108960304375026648068888694012448240081493699399845747976333186524992245543361754163493765227613717226489652785815365413412016243861641977897612701084125813782503520417440924950903043423175588416860678766553902744272595153163371558223862914278497363995605529698898437712241203603360224402243031166921327089167033925161236438050416463486604426391605786776297730647709473426303527974080945703410764003126014290391446731540558594491781815238911781398730460560270509339350505639812656014161048685774314753548577270891825462928669041337034545179252091934126617348785728806678819824694970439196193028596267414478910134885979452929553424695080114497714239307449029846578123512905318290811447643406374290459590389454825906102154283418689606855629104385507428791850720906682101941159025992339897907641608930883423665524808341082249263910174220487344858527608246258349735365727737137660253952408803965414864991333121425844487850948760074526208218057136528982936929846622790585307145543245163288062786410626365544148074443157703376008370710381932355629886412569558686680968732894070404444790577037947316014851296723039406814975849852150588505781701563133033544930830196979244114752387378607104986327521461755607440961615457385220782537287763073829849203159656790036889703427263768366646382872776189815518234099872205270430894923593046540706165586494837660915368074304300002957612112899992278630846414003383695425018222012358819534032246136002234120225216285728272080134406499214355086994479851923225156107604506219666148498399080367514376877044030160541448473879954200127041214971871210304852742610532925029505507924899823996332798182894280069018451126255989964043582853345403826515298208712559585017270069741298784429971803054650276511371293474603783000279346356616838464827984914954371417472172461221935727559192118976923736922561451425853734825569108108639940795257347839340780818385931974445642752305189583335456893061878287582818946921292350807907577501766213194156569202831668509944293979101960996833177278042500152465479707614443441571731561800995236261324525804886128247051835746042424477722455909551561160285770750066614050400025094148928729586403891259680549004341590872840514040829608939200383824925302489748679916759426591173839583174406365327098329624227231636580268027722205661271764715674365442296105459025341418136120592977484100155852714898919353395552866911361519218593542979286113498087383264976920577868374704285635304681589562218356284520941415704024939829713028895730015769977700790509843506782264044444182904388256379225299985228018569098042907904570219266829841378269154414775041649748439738511646785179444973107221954225222231773752790729994106871888924819752557938951990997732

theorem joint7384913 : recordAt 7384913 455780 463119 988 data7384913 10654 = true := by decide +kernel

theorem packet7384913 : block 7384913 455780 463119 988 data7384913 = true :=
  @passed 7384913 455780 463119 988 data7384913 10654 joint7384913

theorem stage7511377 : Prefix 7511377 463119 617744 :=
  count_next (i:=7384913) (k:=988) (c:=455780) (d:=463119) (g:=607090) (C:=data7384913) (v:=10654)
    (by decide) (by decide) (by decide) stage7384913 joint7384913

def data7511377 : ℕ :=
  55300055310217365959019917719488191073399150595548989797196836363638932537540078050280520316935975723617446856477722521683296822108290932630795852108191112284075385093196660963087092096440763697343190857823425927410534798437446058562678264530963539993700012189277752967650633904831963698766334489487997805773345031038532675867889761805538168589362077905331553325413039385916646885912290781129854080734535712013336304193110968825304026742097652440313049205941058606279957061121265775502881360201098125855942144668433942626161169940612897309479488687938191581270018977211666781206039151575445125339493166809381054961652947367600412673916120530481936745219482113893936350507679153020974313754213195123735065493768083985626330007658860154375364635728091364721648705401893593843686525285217630444757682693450462534754364207936797012271321114470816772961278549617490081899666176665466590170559685642547506993731223071288036495413071382947855977603989063995965783953333786693172608119965679355234921527351444082150897342277954923131397021295691328107883777147566840519087984086310043557429487059974936047184975557219231265670669350597292492102293240092456075101340973643131900884579760055686616545213154348744037610329533156830349101418336974024335302550723923538642895112255561777274651837843656904981565127772923476867893866786080499990521667118567427353291252002626645138577906025465384189525849924546923860566213180704196860550654826937090386899642871923584317762241356034059650004476061066020231649095157748400269530191883086473342876809989571656702556464772766752374526086995521957274385188069768070301889817841874961341609432828011785340612265781335976302931880156975774370808618643040068600311223010146208098172174852396680888884942576798175766944445068773280059673718742460662584907202398669014681160960793481426008006799106994385165801899489000984185457410807958615760692609912829724062231553419955802672630196027335582865129205574817503234968720357672163438384481257996069460577954988218345937805041183199401101635125161412777161330155975009422110851613713518941433327912610424479571296594367054109548257591009935886777684395354856529004799223368285940043167533494597226266802347547572200477654196754424574857435103855878555624227498763967307163267360863106062135965395274608321597558607764898182186307780430209295889150316173227858711743487797735651819131158889486363707488516551004512569931213349944353563122646121173809311796950103418149007656294795564769993841221007209448308260892549284061763243041404979909452809094148657832151368589831811565903821668318479278310547503370958466957125831704469337706547483780227139716932407617459986290224173788112203197917847647629345838978611098661829460126873426273264863495523578544190143245815465989637660753421958770524454996761525756563343

theorem joint7511377 : recordAt 7511377 463119 470413 988 data7511377 9971 = true := by decide +kernel

theorem packet7511377 : block 7511377 463119 470413 988 data7511377 = true :=
  @passed 7511377 463119 470413 988 data7511377 9971 joint7511377

theorem stage7637841 : Prefix 7637841 470413 627715 :=
  count_next (i:=7511377) (k:=988) (c:=463119) (d:=470413) (g:=617744) (C:=data7511377) (v:=9971)
    (by decide) (by decide) (by decide) stage7511377 joint7511377

def data7637841 : ℕ :=
  55299213959136541273502019800678419732081583993761991067428661890622923880234195027266184308411399443531939811911054999673402532675663021520558805322838281050783921016007900813829603366871529698809281268323238491955575616407432948748029891304347657387937147179016122129704250940001208958750177762357024668602045835578356700507905722867684577120627240168500970007060063391783880431133454660431535970003845980438541263150338136232633066495292423363783295410258271042014811486735031686551958284224344191557113247614310875167342473027689674957353359240114578685442490043709802804593213374695884998964417864416029810434871575879197609050082806061003236859655139315863436899103919160037979526799585544796307145252034595660925967935698727687832443372891810882692131078282574948990590439468112037048317194027846340648060251114461353271169270718851122632879181842477728830258573180909020534779124481014701844172251050838613141380793942547683545101752154185031108717034834630635299022430117714900733275865573006232044339033027698433120484551278520216788468434116580273015008392805509650827291991058114255035369590749919413993006037019795676326495931439120972653790080475460974784171819190960503652273905376793648922332627428431723731912503535708300111097126296141256574118579878550078796384412049975622023321386830014169350937887234440257725748584885348823656496233379466694769631168533274282202850379803367614342977374811485107529129147099087714607652607923569213522885158382427398934398434862110731234593642772133244634088230797910095249707630830249274590216757107063075698832456239706605285437018472717180394529207162225151744139208873003168763044225480448840594100833143286896898983107330856918542745190569756823693993926853268437338429798716011826696323305208845148463005480426022296100662636415077166176159069233390010376627124026612242020763330040682849436175232871605763488307928956771258896369165692221494555669565874744334437150532442174713891014792698455290331854585779240068529783948114087002321583325897903038745911646041305353997729783528818406025653669222271431601093168312580294342694813148328681079185117240963845481588792511475760090715805893913349520030061337306912723922570096788717620105675993346331788848178275458962264483166570549265055131487095813078665233911343735102644288445778882984839598466875132166751720500488934130588470330106754087501888082941208995442175039308435591622435217908966119697442708744003902676315430386372348754760492555881351490043349622675272613543685258427105065832707105185760451106792463838042647472553148710598928750647566526566983726310901506763060244817757137401159262709845108971212501041953415683845220692928243195828711780555651937726501027112144184490462933270749887731022153356000260224154731125901563692356095951402633246980631456083553293

theorem joint7637841 : recordAt 7637841 470413 477699 988 data7637841 9696 = true := by decide +kernel

theorem packet7637841 : block 7637841 470413 477699 988 data7637841 = true :=
  @passed 7637841 470413 477699 988 data7637841 9696 joint7637841

theorem stage7764305 : Prefix 7764305 477699 637411 :=
  count_next (i:=7637841) (k:=988) (c:=470413) (d:=477699) (g:=627715) (C:=data7637841) (v:=9696)
    (by decide) (by decide) (by decide) stage7637841 joint7637841

def data7764305 : ℕ :=
  55301322689041338995063899060286070586155408083851565869603847621725924403227837499136615194756736856679322769278043868158245535000729082887969873578955126643010537658744170819775731891236099708232599584398699097121478076203184466675340445804194317465396605552735743101728073598724596251557751515756672706758384391897059448915478265831091523710335380204819955345260877565004823597486977561915842655689213648788492657611997157940391681741141113784215443263322819560482298547392911434392465918422838906698273528577518230576570733109235294833844899806019301172172213298614117387777568216405612928265856765552424993698402283686421732647950809760420524818539139481611807870682974324898847852043161710326632467369672686619946443425139032070577335293631493357631751090572217467749003538005532887244877864743658487246214608898948244777934872351995841872115394758822611124143734573132228657032040601545186698796076279281590943943215084548127404604059837600841452218460205246789042199458309928982459955237953745567383612683121128973980239292549888896128630921822150837543009444350918609246394681328637905651769756636438573973663499744277832851932235170947729534485817404571069438780155327922457808756301803843937772912838644884096166560297672382331678280735354293209416549814977304614678271355451221244300801538383737375209129142716527870735536111643964034916325446396313072842592134204717330916524005740723684984215449648910254645387107927382771297268752532548016777908456682142742075050202196997224392285307332617573062917838468563873837941059620876826062429572132163353313971998809120703691017117720870719374051273177995435210470308697520457275128378514964319839906350585400779335638274810162333075733005842227754658990171189308932622913733661440421935104930168965269594344329022357003412152313076587485790674947504061523906086086945705994978016354705090061628644013470239454071055318551178155011335168759030913825192497830382638095534381183671430324375174531406899552124402754806345561099903596156444868196678535773421708573966657043678930521689672387685339699650983883139623827546007381186710906577613671297234769436677370495894345688684341140518162314697677083012082269714923582215269156362813816983140536761277046124142139184969203878575440804778911103527489915346079934249911459864412577318823398071650336781956241934138762688694612639115101610007313427773803934011532921056039859990858865573477635788190492782019722967315887193787420393608816362172012309864290423083629472080137886406879096007604949341605381628953955296090047318019407882329176319201734365555122203577889961511418534978843153532499078718834966327675934270166779302185868195222753870474993042218623029410184793155931778739672657531548464528286311905800206140457551747310176699003394675717264520872301764078658218727087491203

theorem joint7764305 : recordAt 7764305 477699 484990 988 data7764305 10242 = true := by decide +kernel

theorem packet7764305 : block 7764305 477699 484990 988 data7764305 = true :=
  @passed 7764305 477699 484990 988 data7764305 10242 joint7764305

theorem stage7890769 : Prefix 7890769 484990 647653 :=
  count_next (i:=7764305) (k:=988) (c:=477699) (d:=484990) (g:=637411) (C:=data7764305) (v:=10242)
    (by decide) (by decide) (by decide) stage7764305 joint7764305

def data7890769 : ℕ :=
  55302587579615240179213603370066377490662149205309447734251630340917470362947830215250506266311723624679693501956238154181801602525048280292071304756452616342022710982048521173721598501528901897577683422817307917203237993821104704456044171400187807488083822308813545426052586450677609874502045116756866498724893138592188275717642994458358069583964193232652274222240494651357699477974425567942509686870438219013779652812721172680437642312078507979494542978811154328275869809470757424238061816405060564227893862168021831952632284871743057145195782668036173440344996372571336694778383572776383204892147011119003259090436893139329831726114839417946241855378162312879937195612632653783526592439939119945593908811725828928508185506313269357257552994777772562893970734648825941559737011980243092764449752859764289568844342666355611773319690697836083322115585117256510679136929010765607151406990373607868213418128571850748614551734215453807832255610769621625473353747130896364428282632029126041249846936833972385833334807564715318474003383077675246339364176038208617491273774464053734962679376696804351932764003946858617926091390840570163655618703952243861751189179336240717166237442817046666737986342101643791111071063017921774944657284431407892478336133534937691108740104650152342823594072623050407223472610804049814471252707792709349569070500290167966805314083372266134725083172416593677621201792627835579871110321434953189551278054338751878312299955198290384888758478403937077184105604110278500470446184189845536112951520086068576474114225027397550224929090134590925485773299568497211898261758979847136298428585161498177640151948901828477364122888680939825815050082936154734964292778788898971447742802076907946676533986896788363097307463682849994537935772624228270440517645770430360526594529941571119216475886189924676630204174523148103438338892336961396343191518918112606585135546739630429363099790008161836851036886036682682811175246524985186338857545312623363796264426227554094990967452541501389033405351093387502416314945088455636927744444810762609786648127632780774459314211333799517062059939958716569678014481665708285552617558351864828975926402196659051194585444954307370159156540481637499171630968203100474246650548652535226350438025361431698657904892775278477943373384718502718131116046563684777054111127179658472011755768068647388612185596872985141493609032836183880774182787595586775147734315198961959225598732224489140739870244749693742786690434049840138352439115877898627521964514355919428650745543015528245757094450008115670562204643881461214854773979105034288201172931486960602542353800660100422924195658286298600960970625033860177481444027267191569463372367055445718586333077894299849127523940934247392755647171340838339514160163123449766008422780747974073253787137618761704702

theorem joint7890769 : recordAt 7890769 484990 492348 988 data7890769 9652 = true := by decide +kernel

theorem packet7890769 : block 7890769 484990 492348 988 data7890769 = true :=
  @passed 7890769 484990 492348 988 data7890769 9652 joint7890769

theorem stage8017233 : Prefix 8017233 492348 657305 :=
  count_next (i:=7890769) (k:=988) (c:=484990) (d:=492348) (g:=647653) (C:=data7890769) (v:=9652)
    (by decide) (by decide) (by decide) stage7890769 joint7890769

def data8017233 : ℕ :=
  55299633392986540182770119761151120663546770200614540122377901738818857353043679031156011789702949633985162371048859042482612462938598113737688886585243304257738460772818743601497871520609537123251525970540632092478666336460392140451482155228428100162762663378441897608748410699155682628519124623524296282126298048589704436062032445055806824334422538464359205067616596744023808114281846659243414529821337075130389819766493214440679950762726070137007766192915284241943560240414438102500907143861056837658716839209148397118145756348579335083819936683960631817790529699118823977138088649564404692448981876828635995987778350737252841563165387633349766626056993084878714787300751249611165207098283950025011422140283900095277557134774951484937034729023778871382442809870911986560421220371902540641285395374423320466900353753351137185004430045880535970409704810406628757804599568334069769906052119790723225652842894661819865124722230075485116045782864852659983245866656902714551388701288583376990579960213092464489522651765711456379193944295913563525987463482782724755098270869511948847221820835918415713201037046255737363322574015941307879165008306430562474754424810704639594883660751604734274042554630664044425836082679777903500268930121334245951629578917196605927700431408432965586751602896634621898163265149618319192088320437939924722886200662979718165747885875387079689847340156199494875872105778401025414863001218883981213707214798825202823176821380578764989692281758186566841171424416935546603048287339333767214050041038198090126636904142069238259343020832835637145929607764792327051056189189455480480538176455087717584763365994669222753101949277695842221653490991686337484173369305489344363356191063683523240050246249034827234703127136605159944335811723636523398900184202773872178156324318478974301177790077531226269923779881159947557660263850554517325176577448057084971848471018388609220046326236891707691591390719129906370247108661776768201280704246569782338575296301468459986884650001437487394176715185203717460887000502856372615130646520971574844015219388344444875721347962873685188667826760529664631397668496334441707928121212932610795690333841514518744636516404419330838449848263836702272639698174739986733059445959295678641757432395588940218301253172814652175844246877814239058460049794582272778159102130442110782998718287423648995985766458504838266450212737998590496909430735513478155687699635972957684636106921489160460455996262671357939645800982762972008566811008522951227589114102278824711807870474721017145949672211991812790155700597347686158416669057551820095512692921135148803662567923697803972202486047054058606715122873986514905467446633589889106448325345163190108164792013419090511668022240763909496599017826257961960745199254903258019110561402407509584322872134209077692

theorem joint8017233 : recordAt 8017233 492348 499654 988 data8017233 9281 = true := by decide +kernel

theorem packet8017233 : block 8017233 492348 499654 988 data8017233 = true :=
  @passed 8017233 492348 499654 988 data8017233 9281 joint8017233

theorem stage8143697 : Prefix 8143697 499654 666586 :=
  count_next (i:=8017233) (k:=988) (c:=492348) (d:=499654) (g:=657305) (C:=data8017233) (v:=9281)
    (by decide) (by decide) (by decide) stage8017233 joint8017233

def data8143697 : ℕ :=
  55301741290761856674721794589253430047494367618862742396115577791361849836176098993848544956361927346917715012524509962457072060617390983805060461522964101890929073782021824950140678227174481504179518859254353358159479510389710954794507960566904734057906437774713785860798592071108503944200101077812814013515787734183425647910001094304447823485017619433884412100953626231834530341472367522376234774393078343780970106181655177498132932752903847711663255486240692193327790733282369370443174061027996340371428730513301574322131388950931941894839405972010971106581468462714730020068498052716540490627349307537033201410239763841074526780041554127009590162962131648383370672929506186654679687882490151481541260815964807691780567281755844412582754482955580880774926305680671616810847132834640028352388507524142171718011075148294390227971361434521715206649476721505044573385741532616894681837195193023344608895320414485041633232050842853040011235686123198571878958094553539697723621516827543054263047458044686314762767033127620785642400456760692314868333426308825960567216712274049650819736515993627253000934078310576164460552016468824163776791262330436452991539447582089856717684887662738574876609752401344606424832675087246910288933494211030614170440130622260913538968095290016090259555214522398375790131225775937970702874081970921754546791420133435237661044364947678806945342599047855612912657173846578423485657003553949901173105288246608754062414699721294553746716337110269552057953186813302295078660371942531691161603030780821479669528665487956969613091431517084897425517184041703028401611914335808031103550265209670233289052413325503443160712904518292363515744255572091970685053388907498264234390032951141470555491516421059369331372899234509401470109032955299562633053656026665622636188442810991275561632999100794258317790393000886840400985975531320051061048682057362984563591717700989191343806859143800677060223428825454488536755687684394090229159272984849263323258404731734552810175464561594915283061378355659066105942395546738842398336101374677519229133844796666743714842850614616181036750152163258142467945677649282053381050336508845054906930250330453037736289799261233988412638352007419369023313449124770468395029147490782144230684930556840546350292221498167400149234836182586025403787501855463693909777355973416114759015032359615995774416805845082667341965737632607889984279673888695395610938759254459681352600673174066699516390794214717004464659528892062076028890778375573069640786202959785312214183609067776569975664143906944495596253818078377817874993878259965269006123378263799136694718572989611129066934299318282636314274539634965424427867603394173932927313379393113220332752922585602924974282154227589077972953025327912326425220545693283360129542430112831793010068375707754929734

theorem joint8143697 : recordAt 8143697 499654 506210 900 data8143697 7898 = true := by decide +kernel

theorem packet8143697 : block 8143697 499654 506210 900 data8143697 = true :=
  @passed 8143697 499654 506210 900 data8143697 7898 joint8143697

theorem stage8258897 : Prefix 8258897 506210 674484 :=
  count_next (i:=8143697) (k:=900) (c:=499654) (d:=506210) (g:=666586) (C:=data8143697) (v:=7898)
    (by decide) (by decide) (by decide) stage8143697 joint8143697

def data8258897 : ℕ :=
  55299634212208934371605578566489108330045602516324639391002221808755111594557144417723672456230505491219814501661300655636715254422947718753455287580766468548016184348492764551298887802266953164390371712457100758773312382239011969440723499451316939136619942402565790784438346278066852839147060247272021488213349120216836192776950876202015609541666197477119743768060638505609440168840336591301751225518538357568031723633322044263607582692514300759873387411978453194989285360847620173486807105611120007064523904387116926191094674283285396953258051221577559841296903339126814612652499282672184883284561692717920530308376759295669084937882247563956825692656382368161596967430574084599481590088058759229989444193531237302787378937898511672212850168373865362796949377177808951666936342763557072772347072818180802156370436882190115690602663137878165755349884788218017157189856489056371090286560070716453071464435345690666876961009664696983076412497294811930101670555087850053207564593708622222411956168541675529821468298289908870343315347735388849898436902409760798160199112682103435693337909273531601461272666392673339965571177957166232620392545386521587311313786553434604315382200038672110750318482440183879452873134900911813840213862267801003661845164610691291203435164608405098620157276583732343221247987047805585737435399636498830499096701698927857467557178292540670929613359300734054143063698940047118670162271099743343209171906749474489699186496388648919324253573523663224848854398629207987450728502310238967171380919319121216831480789967156650003277861242643186744979316448333661191494169552793816771107206566315736518543402830698226438921822842008361868131299007892869515483704905515550593220722806102884361172514491282579532419029836244040084838312401947178245031104705798836906911350872767357291007824537566753188393236229566788226575089165119521020500937524040309367830127372855197831176103465856760439623786046474348349991281301154791272048278858075798891660420763353464303038104130045845438267287232344762257519565001596213652368858172193673963143245669830512810578053434533491110724727108657251815972002621798153675418669576590376801064603474183433957916807716040553063387444094394869492505985554484214768840153796179878251732516578603298484138776988999692914264163177378512525252774801113138394447372337597982351041631609425502406685980730297944904485234371125969535542034936240022841382023199168610853604144218234593436072260547635161600688076205767298119059095622827371886833072315733759189684997939025252469774533965934545960959782764415157446633752011890348721664372739056752627406501325335359183668458615661963695660934864914918062245778599383273895658510188860234237731495707452004906333156915518389464190105754858745764786722479230796328768528814643905151985907204579899362

theorem joint8258897 : recordAt 8258897 506210 513516 988 data8258897 9419 = true := by decide +kernel

theorem packet8258897 : block 8258897 506210 513516 988 data8258897 = true :=
  @passed 8258897 506210 513516 988 data8258897 9419 joint8258897

theorem stage8385361 : Prefix 8385361 513516 683903 :=
  count_next (i:=8258897) (k:=988) (c:=506210) (d:=513516) (g:=674484) (C:=data8258897) (v:=9419)
    (by decide) (by decide) (by decide) stage8258897 joint8258897

theorem finish : Verified 8385361 513516 := stage8385361.1

theorem through_pow23 {n : ℕ} (hl : 53 ≤ n) (hu : n ≤ 8389969) : 1 < a n :=
  finish.2 n hl hu

end A239428.Batch

namespace A239428.Seg
open OMA.S_oeis_a239428

theorem through_million {n : ℕ} (hl : 53 ≤ n) (hu : n ≤ 1000001) : 1 < a n :=
  Batch.through_pow23 hl (by omega)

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

namespace A239428.Triple
open A239428.Sift
open Nat hiding log
open Finset
open Real (log)

noncomputable def unitFactor (p : ℕ) : ℝ := 1-(p:ℝ)⁻¹
noncomputable def base (K : ℕ) := ∏ p ∈ K.primesLE, unitFactor p

theorem unit_pos {p : ℕ} (hp : p.Prime) : 0 < unitFactor p :=
  sub_pos.mpr (inv_lt_one_of_one_lt₀ (by exact_mod_cast hp.one_lt))

theorem base_pos (K : ℕ) : 0 < base K := prod_pos fun _ h => unit_pos (mem_primesLE.mp h).2

theorem base_sq (K : ℕ) : base K ^ 2 = factor K := by
  rw [base,← prod_pow]; rfl

theorem base_lower {K : ℕ} (hk : 8 ≤ K) :
    base 8 ≤ 4 * (1+10*log K) * base K := by
  have hh := factor_lower hk
  rw [← base_sq,← base_sq] at hh
  have h₁ := base_pos K
  have h₂ := Real.log_natCast_nonneg K
  have h₃ : 0 ≤ 4 * (1+10*log K) * base K := by positivity
  nlinarith only [hh,h₃]

noncomputable def v3 (p : ℕ) : ℝ := 3/((p:ℝ)-3)

theorem v3_bounds {p : ℕ} (hp : 9 ≤ p) :
    0 < v3 p ∧ v3 p ≤ 1 := by
  have h : (9:ℝ) ≤ p := by exact_mod_cast hp
  unfold v3
  exact ⟨div_pos (by norm_num) (by linarith),
    (div_le_one (by linarith : (0:ℝ) < p-3)).mpr (by linarith)⟩

theorem euler3 {p : ℕ} (hp : 9 ≤ p) : 1 ≤ (1+v3 p) * unitFactor p ^ 3 := by
  have h : (9:ℝ) ≤ p := by exact_mod_cast hp
  have h' : (0:ℝ) < p-3 := by linarith
  unfold v3 unitFactor
  field_simp
  nlinarith

theorem removed_from_weight {D : Finset ℕ} (hp : ∀ p ∈ D, p.Prime)
    (hr : ∑ p ∈ D, 4/(p:ℝ) ≤ 1/2) :
    1/2 ≤ ∏ p ∈ D, unitFactor p := by
  have he := euler_drop hp
  have hu : (∏ p ∈ D, euler p^2) ≤ ∏ p ∈ D, unitFactor p := by
    apply prod_le_prod (fun _ _ => sq_nonneg _)
    intro p h
    have hl := (unit_pos (hp p h)).le
    have hh : unitFactor p ≤ 1 := sub_le_self _ (by positivity)
    change (unitFactor p ^ 2)^2 ≤ _
    exact (pow_le_of_le_one (sq_nonneg _) (pow_le_one₀ hl hh) (by decide : 2 ≠ 0)).trans
      (pow_le_of_le_one hl hh (by decide : 2 ≠ 0))
  exact le_trans (by linarith only [hr] : (1:ℝ)/2 ≤ 1-∑ p ∈ D, 4/(p:ℝ)) (he.trans hu)

theorem removed {K Y : ℕ} {P : Finset ℕ} (hk : 8 ≤ K)
    (hc : 8*(primes K Y \ P).card ≤ K) :
    1/2 ≤ ∏ p ∈ primes K Y \ P, unitFactor p := by
  let D := primes K Y \ P
  have hb : (8:ℝ) * D.card ≤ K := by exact_mod_cast hc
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
  exact removed_from_weight hp hr
end A239428.Triple

namespace A239428.Triple
open A239428.Sift
open Nat hiding log
open Finset
open Real (log)

theorem base_log (Y : ℕ) (hy : 1 ≤ Y) :
    base Y * log Y ≤ 1 := by
  have he := product_bound Y hy
  rw [show (∏ p ∈ Y.primesLE, euler p) = base Y^2 from (base_sq Y).symm] at he
  have hd : (base Y * log Y)^2 ≤ 1 := by rw [mul_pow,mul_comm]; exact he
  nlinarith only [hd]

theorem euler_retained {K Y : ℕ} {P : Finset ℕ} (hk : 8 ≤ K) (hy : K ≤ Y)
    (hs : P ⊆ primes K Y) (hc : 8*(primes K Y \ P).card ≤ K) :
    (base K * log Y)^3 ≤ 8 * ∏ p ∈ P, (1+v3 p) := by
  have hp (p) (h : p ∈ P) : 9 ≤ p := by
    have := (prime_info.mp (hs h)).2.1
    omega
  have h₀ : 0 ≤ ∏ p ∈ P, (1+v3 p) := prod_nonneg fun p h =>
    add_nonneg zero_le_one (v3_bounds (hp p h)).1.le
  have h₁ : 1 ≤ (∏ p ∈ P, (1+v3 p)) * (∏ p ∈ P, unitFactor p)^3 := by
    rw [← prod_pow,← prod_mul_distrib]
    exact one_le_prod fun p h => euler3 (hp p h)
  have h₂ := removed hk hc
  have h₃ := base_log Y (by omega)
  have ht : base Y = (∏ p ∈ primes K Y \ P, unitFactor p) *
      (∏ p ∈ P, unitFactor p) * base K := by
    rw [prod_sdiff hs]
    exact (prod_sdiff (primesLE_mono hy) (f := unitFactor)).symm
  have hu := base_pos K
  have hv : 0 ≤ ∏ p ∈ P, unitFactor p :=
    prod_nonneg fun _ h => (unit_pos (prime_info.mp (hs h)).1).le
  have hl := Real.log_natCast_nonneg Y
  have he : (base K * log Y) * (∏ p ∈ P, unitFactor p) ≤ 2 := by
    rw [ht] at h₃
    linarith only [h₃,mul_le_mul_of_nonneg_right h₂
      (show 0 ≤ (∏ p ∈ P, unitFactor p) * base K * log Y by positivity)]
  have hh := pow_le_pow_left₀ (by positivity) he 3
  rw [mul_pow (base K * _)] at hh
  linarith only [mul_le_mul_of_nonneg_left hh h₀,mul_le_mul_of_nonneg_left h₁
    (show 0 ≤ (base K * log Y)^3 by positivity)]

theorem retained3 {K Y : ℕ} {P : Finset ℕ} (hk : 8 ≤ K) (hy : K ≤ Y)
    (hs : P ⊆ primes K Y) (hb : 8*(primes K Y \ P).card ≤ K) :
    (base K * log Y)^3 ≤ 16 * total v3 P (Y^2) := by
  let F := ∏ p ∈ P, (1+v3 p)
  have hp (p) (h : p ∈ P) : 9 ≤ p := by
    have := (prime_info.mp (hs h)).2.1
    omega
  have hF : 0 ≤ F := prod_nonneg fun p h => add_nonneg zero_le_one (v3_bounds (hp p h)).1.le
  have hl : 0 < log Y := Real.log_pos (by exact_mod_cast (show 1 < Y by omega))
  have hv : 20 * log Y * F ≤
      (∑ D ∈ P.powerset, mass v3 D * log (modulus D)) +
        20 * log Y * total v3 P (Y^2) := by
    have hh : F = ∑ D ∈ P.powerset, mass v3 D := prod_one_add _
    rw [hh,total,small,sum_filter,mul_sum,mul_sum,← sum_add_distrib]
    apply sum_le_sum
    intro D hd
    have hn : 0 ≤ mass v3 D := prod_nonneg fun p h =>
      (v3_bounds (hp p (mem_powerset.mp hd h))).1.le
    split
    · exact le_add_of_nonneg_left (mul_nonneg hn (Real.log_natCast_nonneg _))
    · rename_i h
      have hY : 0 < Y := by omega
      have hb := Real.log_le_log (show 0 < (↑((Y^2)^10 : ℕ):ℝ) by positivity)
        (show (↑((Y^2)^10 : ℕ):ℝ) ≤ modulus D by exact_mod_cast (le_of_not_ge h))
      rw [Nat.cast_pow,Nat.cast_pow,Real.log_pow,Real.log_pow] at hb
      norm_num at hb
      linarith only [mul_le_mul_of_nonneg_left hb hn]
  rw [weighted_sum v3 P (fun p h => ⟨(v3_bounds (hp p h)).1,by have := hp p h;omega⟩)] at hv
  have hc : (∑ p ∈ P, (v3 p / (1+v3 p)) * log p) ≤ 10*log Y := by
    calc
      _ = ∑ p ∈ P, 3*(log p/p) := by
        apply sum_congr rfl
        intro p h
        have ha : (9:ℝ) ≤ p := by exact_mod_cast hp p h
        have h' : (0:ℝ) < p-3 := by linarith
        unfold v3
        field_simp
        ring
      _ ≤ _ := by
        rw [← mul_sum]
        have ht : ∑ p ∈ P, log p/p ≤ 2*log Y :=
          le_trans (sum_le_sum_of_subset_of_nonneg (hs.trans sdiff_subset)
            (fun p _ _ => div_nonneg (Real.log_natCast_nonneg _) (by positivity)))
            (prime_log_bound Y (by omega))
        linarith
  refine (euler_retained hk hy hs hb).trans ?_
  apply le_of_mul_le_mul_left _ hl
  have hh := mul_le_mul_of_nonneg_left hc hF
  unfold F at *
  linarith only [hv,hh]

theorem sieve3 {K Y X : ℕ} {P A : Finset ℕ} (hk : 8 ≤ K) (hy : K ≤ Y)
    (hs : P ⊆ primes K Y) (hb : 8*(primes K Y \ P).card ≤ K)
    (hx : Y^80 ≤ X) (hA : A ⊆ range X)
    (ha : ∀ p ∈ P, (support A p).card + 3 ≤ p) :
    A.card * ((base K * log Y)^3) ≤ 32*X := by
  have hp (p) (h : p ∈ P) : 9 ≤ p := by
    have := (prime_info.mp (hs h)).2.1
    omega
  have ht : Tests v3 P (test v3 A) := by
    apply admissible_aux (fun _ h => (prime_info.mp (hs h)).1) (fun _ h => v3_bounds (hp _ h))
    intro p h
    apply cost_aux (v3_bounds (hp p h)).1 (by have := ha p h;omega)
    have hl : (9:ℝ) ≤ p := by exact_mod_cast hp p h
    have hu : ((support A p).card:ℝ)+3 ≤ p := by exact_mod_cast ha p h
    rw [v3, div_mul_eq_mul_div,div_le_iff₀ (by linarith : (0:ℝ) < p-3)]
    nlinarith
  have hd := sieve_bound ht (Y := Y^2) (Nat.one_le_pow 2 Y (by omega))
    (by rwa [← pow_mul]) hA (by intro x h p _;exact if_pos (mem_image.mpr ⟨x,h,rfl⟩))
  linarith only [hd,mul_le_mul_of_nonneg_left (retained3 hk hy hs hb)
    (Nat.cast_nonneg (α := ℝ) A.card)]

theorem sieve_three {K Y X : ℕ} {P A : Finset ℕ} (hk : 8 ≤ K) (hy : K ≤ Y)
    (hs : P ⊆ primes K Y) (hb : 8*(primes K Y \ P).card ≤ K)
    (hx : Y^80 ≤ X) (hA : A ⊆ range X)
    (ha : ∀ p ∈ P, (support A p).card + 3 ≤ p) :
    A.card * (base 8 * log Y)^3 ≤ 2048 * X * (1+10*log K)^3 := by
  have ht := sieve3 hk hy hs hb hx hA ha
  have hl := Real.log_natCast_nonneg K
  have h := pow_le_pow_left₀ (mul_nonneg (base_pos 8).le (Real.log_natCast_nonneg Y))
    (mul_le_mul_of_nonneg_right (base_lower hk) (Real.log_natCast_nonneg Y)) 3
  linarith only [mul_le_mul_of_nonneg_left h (Nat.cast_nonneg (α := ℝ) A.card),
    mul_le_mul_of_nonneg_right ht (show 0 ≤ (1+10*log K)^3 by positivity)]
end A239428.Triple

namespace A239428.Triple
open A239428.Sift A239428.Residues
open Nat hiding log
open Finset
open Real (log)

theorem support_three {A : Finset ℕ} {p a b c : ℕ}
    (ha : a < p) (hb : b < p) (hc : c < p) (hab : a ≠ b)
    (hac : a ≠ c) (hbc : b ≠ c)
    (h : ∀ x ∈ A, x%p ≠ a ∧ x%p ≠ b ∧ x%p ≠ c) :
    (support A p).card + 3 ≤ p := by
  have he : a ∉ support A p ∧ b ∉ support A p ∧ c ∉ support A p := by
    simp only [support,mem_image,not_exists,not_and]
    exact ⟨fun x hx => (h x hx).1,fun x hx => (h x hx).2.1,fun x hx => (h x hx).2.2⟩
  have hh : insert a (insert b (insert c (support A p))) ⊆ range p := by
    intro i hi
    simp only [mem_insert,support,mem_image] at hi
    rcases hi with rfl|rfl|rfl|⟨x,_,rfl⟩
    · exact mem_range.mpr ha
    · exact mem_range.mpr hb
    · exact mem_range.mpr hc
    · exact mem_range.mpr (Nat.mod_lt _ (by omega))
  have ht := card_le_card hh
  rw [card_insert_of_notMem (by simp [hab,hac,he.1]),
    card_insert_of_notMem (by simp [hbc,he.2.1]),card_insert_of_notMem he.2.2,card_range] at ht
  exact ht

def moduli (K Y t j : ℕ) := pairPrimes K Y t ∩ pairPrimes K Y (t+j)

theorem moduli_sub (K Y t j : ℕ) : moduli K Y t j ⊆ primes K Y :=
  inter_subset_left.trans (filter_subset ..)

theorem few_removed {K Y t j : ℕ} (hk : 8 ≤ K) (ht : 2 ≤ t) :
    (primes K Y \ moduli K Y t j).card ≤
      Nat.log 2 (discriminant t) + Nat.log 2 (discriminant (t+j)) := by
  have h : primes K Y \ moduli K Y t j ⊆
      (discriminant t).primeFactors ∪ (discriminant (t+j)).primeFactors := by
    intro p hp
    obtain ⟨hp,hn⟩ := mem_sdiff.mp hp
    by_cases hv : p ∈ pairPrimes K Y t
    · exact mem_union_right _ (omitted_subset hk (by omega : 2 ≤ t+j)
        (mem_sdiff.mpr ⟨hp,fun h => hn (mem_inter.mpr ⟨hv,h⟩)⟩))
    · exact mem_union_left _ (omitted_subset hk ht (mem_sdiff.mpr ⟨hp,hv⟩))
  exact (card_le_card h).trans ((card_union_le ..).trans
    (Nat.add_le_add (primes_card_log (discr_pos ht))
      (primes_card_log (discr_pos (by omega : 2 ≤ t+j)))))

def candidates (Y t j : ℕ) (a b c : Bool) :=
  (Sift.pairs Y t a c).filter (gateAt j b)

theorem roots {K Y t j p : ℕ} (hk : 8 ≤ K) (hj : 0 < j)
    (hK : 2*j+1 ≤ K) (hp : p ∈ moduli K Y t j) (a b c : Bool) :
    (support (candidates Y t j a b c) p).card + 3 ≤ p := by
  obtain ⟨hpp,hl,hu⟩ := prime_info.mp (moduli_sub _ _ _ _ hp)
  obtain ⟨hp₁,hp₂⟩ := mem_inter.mp hp
  have ht := (mem_filter.mp hp₁).2
  have ht' := (mem_filter.mp hp₂).2
  have h₀ := Nat.mod_lt t hpp.pos
  have h₁ := rootAt_lt (by omega : 2 < p) a
  have h₂ := rootAt_lt (by omega : 2 < p) b
  have h₃ := rootAt_lt (by omega : 2 < p) c
  let v := back p (rootAt p b) j
  let w := back p (t%p) (rootAt p c)
  have hv : v < p := Nat.mod_lt _ hpp.pos
  have hw : w < p := Nat.mod_lt _ hpp.pos
  have hv' : j+v ≡ rootAt p b [MOD p] :=
    (back_add h₂ (by omega : j < p)).trans (Nat.mod_eq_of_lt h₂).symm
  have hw' : rootAt p c + w ≡ t [MOD p] := back_add h₀ h₃
  apply support_three h₁ hv hw
  · intro he
    rw [← he] at hv'
    have h : j + rootAt p a < p := by unfold rootAt;split <;> omega
    have hx := hv'.eq_of_lt_of_lt h h₂
    unfold rootAt at hx
    split_ifs at hx <;> omega
  · intro he
    apply ht a c
    rw [he,add_comm]
    exact hw'.symm
  · intro he
    apply ht' b c
    have h := hw'.symm.add (Nat.ModEq.refl j)
    rw [← he,show rootAt p c + v + j = j + v + rootAt p c by omega] at h
    exact h.trans (hv'.add (Nat.ModEq.refl _))
  intro x hx
  obtain ⟨hx,hb⟩ := mem_filter.mp hx
  obtain ⟨hx,hxl,hyl,ha,hc⟩ := mem_filter.mp hx
  have he := mem_range.mp hx
  refine ⟨rootAt_avoid hpp (by omega) (by omega) ha,?_,?_⟩
  · intro h
    apply rootAt_avoid (b := b) hpp (by omega) (by omega : p < x+j)
      (show gateAt 0 b (x+j) from hb)
    rw [add_comm,Nat.add_mod, Nat.mod_eq_of_lt (by omega : j < p),h]
    exact back_add h₂ (by omega)
  · intro h
    have hh : rootAt p c + x%p ≡ t-x + x%p [MOD p] := by
      unfold Nat.ModEq
      rw [Nat.add_mod_mod (t-x),Nat.sub_add_cancel (by omega),h]
      exact hw'
    have hg := Nat.ModEq.add_right_cancel' _ hh
    exact rootAt_avoid hpp (by omega) (by omega) hc
      ((show (t-x)%p = rootAt p c % p from hg.symm).trans (Nat.mod_eq_of_lt h₃))
end A239428.Triple

namespace A239428.Triple
open OMA.S_oeis_a239428 A239428.Sift A239428.Edge A239428.Lag
open Nat hiding log
open Finset
open Real (log)

theorem disc_mono {u v : ℕ} (huv : u ≤ v) : discriminant u ≤ discriminant v := by
  unfold discriminant
  exact Nat.mul_le_mul (Nat.mul_le_mul (by omega) (by omega)) (by omega)

structure Settings (K Y X h : ℕ) : Prop where
  hk : 8 ≤ K
  hy : K ≤ Y
  hx : Y^80 ≤ X
  hl : 16 * Nat.log 2 (discriminant (2*X)) ≤ K
  hh : 4*h+1 ≤ K

noncomputable def error (K Y X : ℕ) : ℝ :=
  2048 * X * (1+10*log K)^3 / (base 8 * log Y)^3

theorem error_nonneg (K Y X : ℕ) : 0 ≤ error K Y X := by
  have := Real.log_natCast_nonneg K
  have := Real.log_natCast_nonneg Y
  have := base_pos 8
  unfold error
  positivity

theorem candidate_bound {K Y X h t j : ℕ} (s : Settings K Y X h)
    (ht : 2 ≤ t) (ht' : t < X) (hj : 1 ≤ j) (hj' : j ≤ 2*h)
    (hz : t+j ≤ 2*X) (a b c : Bool) :
    ((candidates Y t j a b c).card:ℝ) ≤ error K Y X := by
  have hb : 8*(primes K Y \ moduli K Y t j).card ≤ K := by
    have h₀ := few_removed (Y := Y) (j := j) s.hk ht
    have h₁ := Nat.log_mono_right (b := 2) (disc_mono hz)
    have h₂ := Nat.log_mono_right (b := 2) (disc_mono (by omega : t ≤ 2*X))
    have := s.hl
    omega
  have hA : candidates Y t j a b c ⊆ range X :=
    (filter_subset ..).trans ((filter_subset ..).trans (range_mono ht'))
  have hl := Real.log_pos (by exact_mod_cast (show 1 < Y from
      lt_of_lt_of_le (by have := s.hk;omega) s.hy) : (1:ℝ) < Y)
  have := base_pos 8
  apply (le_div_iff₀ (by positivity : (0:ℝ) < (base 8 * log Y)^3)).mpr
  exact sieve_three s.hk s.hy (moduli_sub K Y t j) hb s.hx hA
    (fun _ h => roots s.hk hj (by have := s.hh;omega) h a b c)

abbrev Index := ℕ × ℕ × ℕ × Bool × Bool × Bool
def indices (d : ℕ) : Finset Index :=
  range d ×ˢ range d ×ˢ range d ×ˢ (univ : Finset (Bool × Bool × Bool))
def piece (Y m : ℕ) (i : Index) :=
  let (a,b,c,p,q,r) := i
  (candidates Y (m-a+(c+1)) (a+(b+1)) p q r).image (·+a)
def exceptions (Y m d : ℕ) := (indices d).biUnion (piece Y m)

theorem index_card (d : ℕ) : (indices d).card = 8*d^3 := by
  simp [indices]
  ring

theorem count_exceptions {K Y X h m d : ℕ} (s : Settings K Y X h)
    (hd : d ≤ h) (hm : d ≤ m) (hx : m+d < X) :
    ((exceptions Y m d).card:ℝ) ≤ 8*(d:ℝ)^3 * error K Y X := by
  have hh : ∀ i ∈ indices d, ((piece Y m i).card:ℝ) ≤ error K Y X := by
    rintro ⟨a,b,c,p,q,r⟩ hi
    simp only [indices,mem_product,mem_range] at hi
    have ht := candidate_bound (t := m-a+(c+1)) (j := a+(b+1))
      s (by omega) (by omega) (by omega) (by omega) (by omega) p q r
    exact le_trans (Nat.cast_le.mpr card_image_le) ht
  calc
    _ ≤ ((∑ i ∈ indices d, (piece Y m i).card : ℕ):ℝ) := by
      exact_mod_cast card_biUnion_le
    _ ≤ _ := by
      rw [Nat.cast_sum]
      have ht := sum_le_card_nsmul (indices d) _ _ hh
      rw [nsmul_eq_mul,index_card,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat] at ht
      exact ht
end A239428.Triple

namespace A239428.Triple
open OMA.S_oeis_a239428 A239428.Sift A239428.Edge A239428.Lag
open Nat hiding log
open Finset
open Real (log)

theorem transition {b t : ℕ} (h : b ≤ t)
    (h' : ¬ ((intervalCount b).Prime ↔ (intervalCount t).Prime)) :
    ∃ u, b < u ∧ u ≤ t ∧ ∃ a : Bool, gateAt 0 a u := by
  induction t, h using Nat.le_induction with
  | base => exact False.elim (h' Iff.rfl)
  | succ t ht ih =>
    by_cases he : (intervalCount t).Prime ↔ (intervalCount (t+1)).Prime
    · obtain ⟨u,hb,hu,hg⟩ := ih (fun h => h' (h.trans he))
      exact ⟨u,hb,by omega,hg⟩
    have hh : event (t+1) := by
      rw [reversal]
      simp only [rise,fall,Nat.add_sub_cancel]
      tauto
    rcases event_choice hh with hh | hh
    · exact ⟨_,by omega,le_rfl,false,hh⟩
    · exact ⟨_,by omega,le_rfl,true,hh⟩

theorem exception_of_mixed {m d x Y : ℕ} (hx : x ∈ opposite m d)
    (hl : Y+d < x) (hu : Y < m-x) (he : m-x ∉ ordered (m+d)) :
    x ∈ exceptions Y m d := by
  obtain ⟨_,⟨ha,hb⟩,hc,hd⟩ := mem_filter.mp hx
  rw [show m+d-x-d = m-x by omega] at hc
  have h₀ : ¬ (intervalCount (x+d)).Prime := by
    intro hp
    apply he
    exact mem_ordered.mpr ⟨hc,by rwa [show m+d-(m-x)=x+d by omega]⟩
  obtain ⟨u,hu₁,hu₂,p,hp⟩ := transition (by omega : x-d ≤ x) (by tauto)
  obtain ⟨v,hv₁,hv₂,q,hq⟩ := transition (by omega : x ≤ x+d) (by tauto)
  obtain ⟨w,hw₁,hw₂,r,hr⟩ := transition (by omega : m-x ≤ m+d-x) (by tauto)
  let a := x-u
  let b := v-x-1
  let c := w-(m-x)-1
  have h₁ : a < d := by unfold a;omega
  have h₂ : b < d := by unfold b;omega
  have h₃ : c < d := by unfold c;omega
  have ht : m-a+(c+1)-u = w := by unfold a c;omega
  have hj : u+(a+(b+1))=v := by unfold a b;omega
  have ht' : gateAt (a+(b+1)) q u := by
    change gateAt 0 q (u+(a+(b+1)))
    rwa [hj]
  refine mem_biUnion.mpr ⟨(a,b,c,p,q,r),by simp [indices,h₁,h₂,h₃],?_⟩
  apply mem_image.mpr
  refine ⟨u,?_,by unfold a;omega⟩
  refine mem_filter.mpr ⟨mem_filter.mpr ⟨mem_range.mpr ?_,?_,?_,hp,?_⟩,ht'⟩
  · omega
  · omega
  · omega
  · rwa [ht]

theorem mixed_card (Y m d : ℕ) :
    (opposite m d).card ≤ (ordered (m+d)).card + (Y+d+1) + (Y+1) + (exceptions Y m d).card := by
  let A := (ordered (m+d)).image (fun y => m-y)
  let L := range (Y+d+1)
  let R := (range (Y+1)).image (fun y => m-y)
  have hs : opposite m d ⊆ A ∪ L ∪ R ∪ exceptions Y m d := by
    intro x hx
    by_cases h : x ≤ Y+d
    · exact mem_union_left _ (mem_union_left _ (mem_union_right _ (mem_range.mpr (by omega))))
    have h₀ : x ≤ m := by
      have hh := pos_of_good (mem_filter.mp hx).2.2.1
      omega
    by_cases h' : m-x ≤ Y
    · exact mem_union_left _ (mem_union_right _ (mem_image.mpr
        ⟨m-x,mem_range.mpr (by omega),by omega⟩))
    by_cases he : m-x ∈ ordered (m+d)
    · exact mem_union_left _ (mem_union_left _ (mem_union_left _
        (mem_image.mpr ⟨m-x,he,by omega⟩)))
    exact mem_union_right _ (exception_of_mixed hx (by omega) (by omega) he)
  have h₁ : A.card ≤ (ordered (m+d)).card := card_image_le
  have h₂ : L.card = Y+d+1 := card_range _
  have h₃ : R.card ≤ Y+1 := card_image_le.trans_eq (card_range _)
  have h₄ := card_le_card hs
  have h₅ := card_union_le A L
  have h₆ := card_union_le (A ∪ L) R
  have h₇ := card_union_le (A ∪ L ∪ R) (exceptions Y m d)
  omega

theorem growth {K Y X h m d : ℕ} (s : Settings K Y X h)
    (hd : d ≤ h) (hm : d ≤ m) (hx : m+d < X) :
    2*((ordered m).card:ℝ) ≤ (ordered (m-d)).card + 3*((ordered (m+d)).card:ℝ) +
      4*Y + 2*d + 4 + 16*(d:ℝ)^3 * error K Y X := by
  have ht := Lag.lag_diff hm
  have hs := mixed_card Y m d
  have hg : 2*(ordered m).card ≤ (ordered (m-d)).card + 3*(ordered (m+d)).card +
      4*Y + 2*d + 4 + 2*(exceptions Y m d).card := by omega
  have hl := Nat.cast_le (α := ℝ) |>.mpr hg
  push_cast at hl
  linarith only [hl,count_exceptions s hd hm hx]
end A239428.Triple

namespace A239428.Triple
open OMA.S_oeis_a239428 A239428.Sift A239428.Edge A239428.Lag
open Nat hiding log
open Finset
open Real (log)

def skin (Y m h : ℕ) :=
  range (Y+h+1) ∪ (range (Y+1)).image (fun y => m-y) ∪ exceptions Y m h

noncomputable def budget (K Y X h : ℕ) : ℝ :=
  2*Y+h+2+8*(h:ℝ)^3 * error K Y X

theorem skin_bound {K Y X h m : ℕ} (s : Settings K Y X h)
    (hm : h ≤ m) (hx : m+h < X) :
    ((skin Y m h).card:ℝ) ≤ budget K Y X h := by
  let L := range (Y+h+1)
  let R := (range (Y+1)).image (fun y => m-y)
  have hl : L.card = Y+h+1 := card_range _
  have hr : R.card ≤ Y+1 := card_image_le.trans_eq (card_range _)
  have hg : (skin Y m h).card ≤ 2*Y+h+2+(exceptions Y m h).card := by
    have h₁ := card_union_le L R
    have h₂ := card_union_le (L ∪ R) (exceptions Y m h)
    change (L ∪ R ∪ exceptions Y m h).card ≤ _
    omega
  have ha := Nat.cast_le (α := ℝ) |>.mpr hg
  push_cast at ha
  unfold budget
  linarith only [ha,count_exceptions s le_rfl hm hx]

def carried (n d : ℕ) := (ordered n).image (fun y => n-d-y)

theorem short_run {n d e h x Y : ℕ} (hx : x ∈ ordered (n-d)) (hd : d ≤ h) (he : e ≤ h)
    (hn : d+e ≤ n) (h₁ : x ∉ ordered n)
    (h₂ : ¬ ((intervalCount (x-e)).Prime ∧ (intervalCount (n-d-x)).Prime)) :
    x ∈ carried n d ∪ skin Y (n-d) h := by
  have hdx := pos_of_good (mem_ordered.mp hx).2
  by_cases hmem : n-d-x ∈ ordered n
  · exact mem_union_left _ (mem_image.mpr ⟨_,hmem,by omega⟩)
  apply mem_union_right
  by_cases hl : x ≤ Y+h
  · exact mem_union_left _ (mem_union_left _ (mem_range.mpr (by omega)))
  by_cases hu : n-d-x ≤ Y
  · exact mem_union_left _ (mem_union_right _ (mem_image.mpr
      ⟨n-d-x,mem_range.mpr (by omega),by omega⟩))
  apply mem_union_right
  obtain ⟨hb,hc⟩ := mem_ordered.mp hx
  have ha : ¬ (intervalCount (x-e)).Prime := fun ht => h₂ ⟨ht,hc⟩
  have hd' : ¬ (intervalCount (n-d+d-x)).Prime := by
    rw [Nat.sub_add_cancel (by omega)]
    exact fun ht => h₁ (mem_ordered.mpr ⟨hb,ht⟩)
  have h₀ : ¬ (intervalCount (x+d)).Prime := by
    intro hp
    apply hmem
    exact mem_ordered.mpr ⟨hc,by rwa [show n-(n-d-x)=x+d by omega]⟩
  obtain ⟨u,hu₁,hu₂,p,hp⟩ := transition (by omega : x-e ≤ x) (by tauto)
  obtain ⟨v,hv₁,hv₂,q,hq⟩ := transition (by omega : x ≤ x+d) (by tauto)
  obtain ⟨w,hw₁,hw₂,r,hr⟩ := transition (by omega : n-d-x ≤ n-d+d-x) (by tauto)
  let a := x-u
  let b := v-x-1
  let c := w-(n-d-x)-1
  have h₃ : a < h := by unfold a;omega
  have h₄ : b < h := by unfold b;omega
  have h₅ : c < h := by unfold c;omega
  have ht : n-d-a+(c+1)-u = w := by unfold a c;omega
  have hj : u+(a+(b+1))=v := by unfold a b;omega
  have ht' : gateAt (a+(b+1)) q u := by
    change gateAt 0 q (u+(a+(b+1)))
    rwa [hj]
  refine mem_biUnion.mpr ⟨(a,b,c,p,q,r),by simp [indices,h₃,h₄,h₅],?_⟩
  apply mem_image.mpr
  refine ⟨u,?_,by unfold a;omega⟩
  refine mem_filter.mpr ⟨mem_filter.mpr ⟨mem_range.mpr ?_,?_,?_,hp,?_⟩,ht'⟩
  · omega
  · omega
  · omega
  · rwa [ht]
end A239428.Triple

namespace A239428.Triple
open OMA.S_oeis_a239428 A239428.Sift A239428.Edge A239428.Lag
open Nat hiding log
open Finset
open Real (log)

def reflectAt (n : ℕ) (A : Finset ℕ) := A.image (fun x => n-x)
def oppositeEnd (n d e : ℕ) := (ordered (n-d-e)).image (·+e)
def spill (n d Y h : ℕ) := carried n d ∪ skin Y (n-d) h

theorem spill_card (n d Y h : ℕ) :
    (spill n d Y h).card ≤ (ordered n).card + (skin Y (n-d) h).card :=
  (card_union_le ..).trans (Nat.add_le_add_right card_image_le _)

theorem one_side {n d e h x Y : ℕ} (hx : x ∈ ordered (n-d)) (hd : d ≤ h) (he : e ≤ h)
    (hn : d+e ≤ n) (h₁ : x ∉ ordered n) (h₂ : x ∉ oppositeEnd n d e) :
    x ∈ spill n d Y h := by
  apply short_run hx hd he hn h₁
  rintro ⟨ht,hy⟩
  have := pos_of_good ht
  apply h₂
  refine mem_image.mpr ⟨x-e,mem_ordered.mpr ⟨ht,?_⟩,by omega⟩
  rwa [show n-d-e-(x-e) = n-d-x by omega]

theorem reflected_card {n e : ℕ} :
    (reflectAt n (ordered (n-e))).card = (ordered (n-e)).card := by
  apply Finset.card_image_of_injOn
  intro x hx y hy he
  have h₁ := pos_of_good (mem_ordered.mp hx).2
  have h₂ := pos_of_good (mem_ordered.mp hy).2
  change n-x = n-y at he
  omega

theorem meet (n d e : ℕ) :
    ordered (n-d) ∩ reflectAt n (ordered (n-e)) ⊆ ordered n := by
  intro x hx
  obtain ⟨hx,hyimp⟩ := mem_inter.mp hx
  obtain ⟨y,hy,rfl⟩ := mem_image.mp hyimp
  have := pos_of_good (mem_ordered.mp hy).2
  exact mem_ordered.mpr ⟨(mem_ordered.mp hx).1,
    by rw [show n-(n-y)=y by omega];exact (mem_ordered.mp hy).1⟩

theorem cover {n d e h : ℕ} (Y : ℕ) (hd : d ≤ h) (he : e ≤ h) (hn : d+e ≤ n) :
    ordered (n-d) ∪ reflectAt n (ordered (n-e)) ⊆
      ordered n ∪ oppositeEnd n d e ∪ spill n d Y h ∪ reflectAt n (spill n e Y h) := by
  intro x hx
  by_cases ha : x ∈ ordered n
  · exact mem_union_left _ (mem_union_left _ (mem_union_left _ ha))
  by_cases hb : x ∈ oppositeEnd n d e
  · exact mem_union_left _ (mem_union_left _ (mem_union_right _ hb))
  rcases mem_union.mp hx with ha'|hb'
  · exact mem_union_left _ (mem_union_right _ (one_side ha' hd he hn ha hb))
  obtain ⟨y,hy,rfl⟩ := mem_image.mp hb'
  apply mem_union_right
  refine mem_image.mpr ⟨y,one_side hy he hd (by omega) (fun h => ha (swap h)) ?_,rfl⟩
  intro hh
  obtain ⟨z,hz,rfl⟩ := mem_image.mp hh
  have := pos_of_good (mem_ordered.mp hz).2
  apply hb
  refine mem_image.mpr ⟨n-e-d-z,?_,by omega⟩
  rw [show n-d-e=n-e-d by omega]
  exact swap hz

theorem adjacent_nat {n d e h : ℕ} (Y : ℕ) (hd : d ≤ h) (he : e ≤ h) (hn : d+e ≤ n) :
    (ordered (n-d)).card + (ordered (n-e)).card ≤
      (ordered (n-d-e)).card + 4*(ordered n).card +
        (skin Y (n-d) h).card + (skin Y (n-e) h).card := by
  let A := ordered n
  let B := oppositeEnd n d e
  let L := spill n d Y h
  let R := reflectAt n (spill n e Y h)
  have h₁ : B.card ≤ (ordered (n-d-e)).card := card_image_le
  have h₂ : L.card ≤ (ordered n).card + (skin Y (n-d) h).card := spill_card ..
  have h₃ : R.card ≤ (ordered n).card + (skin Y (n-e) h).card :=
    card_image_le.trans (spill_card ..)
  have hu := card_le_card (cover Y hd he hn)
  have hi := card_le_card (meet n d e)
  have hh := card_union_add_card_inter (ordered (n-d)) (reflectAt n (ordered (n-e)))
  rw [reflected_card] at hh
  have h₄ := card_union_le A B
  have h₅ := card_union_le (A ∪ B) L
  have h₆ := card_union_le (A ∪ B ∪ L) R
  change _ ≤ (A ∪ B ∪ L ∪ R).card at hu
  unfold A at *
  omega

noncomputable def count (n : ℕ) : ℝ := (ordered n).card

theorem adjacent {K Y X h n d e : ℕ} (s : Settings K Y X h)
    (hn : 2*h ≤ n) (hx : n+h < X) (hd : d ≤ h) (he : e ≤ h) :
    count (n-d) + count (n-e) ≤ count (n-(d+e)) + 4*count n + 2*budget K Y X h := by
  have hv := Nat.cast_le (α := ℝ) |>.mpr (adjacent_nat (n := n) Y hd he (by omega))
  push_cast at hv
  unfold count
  rw [show n-(d+e)=n-d-e by omega]
  linarith only [hv,skin_bound s (by omega : h ≤ n-d) (by omega),
    skin_bound s (by omega : h ≤ n-e) (by omega)]
end A239428.Triple

namespace A239428.Triple
open OMA.S_oeis_a239428 A239428.Sift
open Finset
open Real (log)

noncomputable def window (n h : ℕ) := ∑ i ∈ range h, count (n-i)

theorem window_even_odd (n h : ℕ) :
    window n (2*h) = ∑ i ∈ range h, (count (n-(i+i))+count (n-(i+(i+1)))) := by
  induction h with
  | zero => simp [window]
  | succ h ih =>
    unfold window at *
    rw [show 2*(h+1)=2*h+1+1 by omega,sum_range_succ,sum_range_succ,ih,sum_range_succ,
      show 2*h = h+h by omega,show h+(h+1)=h+h+1 by omega,add_assoc]

theorem near_sum (n h : ℕ) :
    (∑ i ∈ range h, (count (n-i)+count (n-i)+(count (n-i)+count (n-(i+1))))) =
      4 * window n h - count n + count (n-h) := by
  have he := sum_range_succ' (fun i => count (n-i)) h
  rw [sum_range_succ,Nat.sub_zero] at he
  unfold window
  simp only [sum_add_distrib]
  linarith

theorem window_growth {K Y X h n : ℕ} (s : Settings K Y X h)
    (hn : 2*h ≤ n) (hx : n+h < X) :
    4 * window n h + count (n-h) ≤ window n (2*h) + (8*h+1) * count n +
      4*h*budget K Y X h := by
  have he (i : ℕ) (hi : i ∈ range h) :
      count (n-i)+count (n-i)+(count (n-i)+count (n-(i+1))) ≤
        count (n-(i+i))+count (n-(i+(i+1))) + (8*count n+4*budget K Y X h) := by
    have hh := mem_range.mp hi
    linarith only [adjacent s hn hx hh.le hh.le,adjacent s hn hx hh.le (Nat.succ_le_of_lt hh)]
  have hh := sum_le_sum he
  rw [near_sum,sum_add_distrib,← window_even_odd,sum_const,card_range,nsmul_eq_mul] at hh
  linarith only [hh]

theorem missing_window {K Y X h n : ℕ} (s : Settings K Y X h)
    (hn : 2*h ≤ n) (hx : n+h < X) (ha : a n ≤ 1) :
    4 * window n h ≤ window n (2*h) + 16*h + 2 + 4*h*budget K Y X h := by
  have hc : count n ≤ 2 := by unfold count;exact_mod_cast ordered_small ha
  have ht : 0 ≤ count (n-h) := Nat.cast_nonneg _
  linarith only [window_growth s hn hx,ht,
    mul_le_mul_of_nonneg_left hc (by positivity : (0:ℝ) ≤ 8*h+1)]

theorem window_suffices {K Y X h n : ℕ} (s : Settings K Y X h)
    (hn : 2*h ≤ n) (hx : n+h < X)
    (hl : 16*h + 2 + 4*h*budget K Y X h < window n h)
    (hu : window n (2*h) ≤ 3 * window n h) : 1 < a n := by
  by_contra! ha
  linarith only [missing_window s hn hx ha,hl,hu]

theorem of_windows (B : ℕ) (hb : ∀ n : ℕ, 53 ≤ n → n ≤ B → 1 < a n)
    (h : ∀ n > B, ∃ K Y X d : ℕ, Settings K Y X d ∧
    2*d ≤ n ∧ n+d < X ∧ 16*d + 2 + 4*d*budget K Y X d < window n d ∧
    window n (2*d) ≤ 3 * window n d) :
    (∀ n : ℕ, 9 < n → 0 < a n) ∧
    (∀ n : ℕ, 1 ≤ n → (a n = 1 ↔ n ∈ ([8, 10, 11, 26, 33, 50, 52] : List ℕ))) := by
  apply reduction.mpr
  intro n hn
  rcases le_or_gt n B with h₁|h₁
  · exact hb n hn h₁
  obtain ⟨K,Y,X,d,s,h₂,h₃,h₄,h₅⟩ := h n h₁
  exact window_suffices s h₂ h₃ h₄ h₅
end A239428.Triple

namespace A239428.Triple
open OMA.S_oeis_a239428 A239428.Sift
open Filter Finset
open Real (log)

def order (n : ℕ) := Nat.log 2 n
def large (k : ℕ) := 256*k
def depth (k : ℕ) := 2^(k/80)

theorem order_tends : Tendsto order atTop atTop := by
  apply tendsto_atTop.mpr
  intro a
  filter_upwards [eventually_ge_atTop (2^a)] with n hn
  exact Nat.le_log_of_pow_le (by decide : 1 < 2) hn

theorem large_tends : Tendsto large atTop atTop := by
  apply tendsto_atTop.mpr
  intro a
  filter_upwards [eventually_ge_atTop a] with n hn
  unfold large
  omega

theorem deep_enough {k : ℕ} (hk : 1600 ≤ k) : large k ≤ depth k := by
  have hh : ∀ t : ℕ, 20 ≤ t → 20480*(t+1) ≤ 2^t := by
    intro t ht
    induction t, ht using Nat.le_induction with
    | base => decide
    | succ t _ ih => rw [pow_succ];omega
  unfold large depth
  have := hh (k/80) (by omega)
  omega

theorem depth_log {k : ℕ} (hk : 1600 ≤ k) :
    (k:ℝ) ≤ 320 * log (depth k) := by
  rw [depth,Nat.cast_pow,Real.log_pow,Nat.cast_ofNat]
  have hx : (k:ℝ) ≤ 160 * ((k/80:ℕ):ℝ) :=
    by exact_mod_cast (show k ≤ 160*(k/80) by omega)
  linarith only [hx,mul_le_mul_of_nonneg_left Real.log_two_gt_d9.le
    (Nat.cast_nonneg (α := ℝ) (k/80))]

theorem depth_pow {n : ℕ} (hn : 0 < n) : depth (order n)^80 ≤ n := by
  unfold depth order
  rw [← pow_mul]
  exact (Nat.pow_le_pow_right (by decide : 0 < 2) (show Nat.log 2 n / 80 * 80 ≤ Nat.log 2 n by omega)).trans
    (Nat.pow_log_le_self 2 hn.ne')

theorem disc_log (n : ℕ) : Nat.log 2 (discriminant (2*(4*n))) ≤ 3*(order n+5) := by
  have hn := Nat.lt_pow_succ_log_self (by decide : 1 < 2) n
  have hh : 2*(2*(4*n)) ≤ 2^(order n+5) := by
    rw [show order n+5=(Nat.log 2 n).succ+4 by unfold order;omega,pow_add]
    norm_num
    omega
  have hb : discriminant (2*(4*n)) ≤ 2^(3*(order n+5)) := by
    rw [mul_comm 3, pow_mul,pow_succ,pow_two]
    unfold discriminant
    exact Nat.mul_le_mul (Nat.mul_le_mul hh (by omega)) (by omega)
  exact (Nat.log_mono_right (b := 2) hb).trans_eq (Nat.log_pow (by decide) _)

theorem radius_le {k h : ℕ} (hh : h^4 ≤ k) : h ≤ k :=
  (Nat.le_self_pow (by decide : 4 ≠ 0) h).trans hh

theorem canonical {n h : ℕ} (hk : 1600 ≤ order n) (hh : h^4 ≤ order n) :
    Settings (large (order n)) (depth (order n)) (4*n) h ∧ 2*h ≤ n ∧ n+h < 4*n := by
  have hl := radius_le hh
  have ho : order n ≤ n := Nat.log_le_self _ _
  have hp := depth_pow (by omega : 0 < n)
  have hd := deep_enough hk
  have hm := (Nat.le_self_pow (by decide : 80 ≠ 0) (depth (order n))).trans hp
  have he := disc_log n
  refine ⟨⟨?_,hd,by omega,?_,?_⟩,?_,?_⟩ <;> unfold large at * <;> omega
end A239428.Triple

namespace A239428.Triple
open OMA.S_oeis_a239428 A239428.Sift
open Filter Finset
open Real (log)

theorem log_coeff {B : ℝ} (hb : 0 < B) :
    ∀ᶠ k : ℕ in atTop, B * (1+10*log (large k))^12 ≤ k := by
  have he : (0:ℝ) < 1 / (256 * B * 11^12) := by positivity
  have ht := large_tends.eventually (Sharp.pow_log_small 12 he)
  have hh := (Real.tendsto_log_atTop.comp
    ((tendsto_natCast_atTop_atTop (R := ℝ)).comp large_tends))
  filter_upwards [ht,hh.eventually (eventually_ge_atTop 1)] with k hk h₁
  change 1 ≤ log (large k) at h₁
  have h₂ := pow_le_pow_left₀ (by linarith : 0 ≤ 1+10*log (large k))
    (show 1+10*log (large k) ≤ 11*log (large k) by linarith) 12
  rw [div_mul_eq_mul_div,le_div_iff₀ (by positivity : (0:ℝ)<256*B*11^12)] at hk
  rw [show (large k:ℝ) = 256*(k:ℝ) by simp [large]] at hk h₂ ⊢
  linarith only [hk,mul_le_mul_of_nonneg_left h₂ hb.le]

theorem coeff_small {B : ℝ} (hb : 0 < B) :
    ∀ᶠ k : ℕ in atTop, ∀ h : ℕ, h^4 ≤ k →
      B * (h:ℝ)^3 * (1+10*log (large k))^3 ≤ k := by
  filter_upwards [log_coeff (pow_pos hb 4)] with k hk
  intro h hh
  have hh' : (h:ℝ)^4 ≤ k := by exact_mod_cast hh
  have h₁ := pow_le_pow_left₀ (by positivity) hh' 3
  apply le_of_pow_le_pow_left₀ (by decide : 4 ≠ 0) (by positivity)
  have ht := mul_le_mul hk h₁ (by positivity)
    (by positivity : (0:ℝ) ≤ k)
  linarith only [ht]

theorem plain_small {A : ℝ} (ha : 0 < A) :
    ∀ᶠ n : ℕ in atTop, ∀ h : ℕ, h^4 ≤ order n →
      A * (order n:ℝ)^2 * (24+2*(depth (order n):ℝ)+h) ≤ n := by
  filter_upwards [order_tends.eventually (eventually_ge_atTop 1600),
    ((tendsto_natCast_atTop_atTop (R := ℝ)).comp order_tends).eventually
      (eventually_ge_atTop (4*A))] with n hk hA
  intro h hh
  have hd := deep_enough hk
  unfold large at hd
  have hl := radius_le hh
  have ho : order n ≤ n := Nat.log_le_self _ _
  have hp := depth_pow (by omega : 0 < n)
  have h₀ : 1 ≤ depth (order n) := by omega
  have hx := (Nat.pow_le_pow_right h₀ (by decide : 4 ≤ 80)).trans hp
  have hy : (depth (order n):ℝ)^4 ≤ n := by exact_mod_cast hx
  have h₁ : (order n:ℝ) ≤ depth (order n) := by
    exact_mod_cast (by omega : order n ≤ depth (order n))
  have h₂ : 24+2*(depth (order n):ℝ)+h ≤ 4*(depth (order n):ℝ) := by
    exact_mod_cast (by omega : 24+2*depth (order n)+h ≤ 4*depth (order n))
  change 4*A ≤ (order n:ℝ) at hA
  calc
    _ ≤ A * (depth (order n):ℝ)^2 * (4 * depth (order n)) := by gcongr
    _ ≤ _ := by
      linarith only [hy,mul_le_mul_of_nonneg_right (hA.trans h₁)
        (show 0 ≤ (depth (order n):ℝ)^3 by positivity)]
end A239428.Triple

namespace A239428.Triple
open OMA.S_oeis_a239428 A239428.Sift
open Filter Finset
open Real (log)

theorem sieve_error {A : ℝ} (ha : 0 < A) :
    ∀ᶠ n : ℕ in atTop, ∀ h : ℕ, h^4 ≤ order n →
      A * (order n:ℝ)^2 * (8*(h:ℝ)^3 *
        error (large (order n)) (depth (order n)) (4*n)) ≤ n := by
  have hb := base_pos 8
  let B := A*8*2048*4*320^3 / (base 8)^3
  have hB : 0 < B := by unfold B;positivity
  filter_upwards [order_tends.eventually (eventually_ge_atTop 1600),
    order_tends.eventually (coeff_small hB)] with n hk he
  intro h hh
  let k := order n
  have hg : B*h^3*(1+10*log (large k))^3 ≤ (k:ℝ) := he h hh
  unfold B at hg
  rw [div_mul_eq_mul_div,div_mul_eq_mul_div,div_le_iff₀ (by positivity : (0:ℝ) < base 8^3)] at hg
  have hd := depth_log (k := k) hk
  have hk' : 0 < k := by unfold k; omega
  have hl : 0 < log (depth k) :=
    by linarith only [hd,show (0:ℝ) < k by positivity]
  have ht := pow_le_pow_left₀ (by positivity) hd 3
  change A * (k:ℝ)^2 * (8*(h:ℝ)^3 * error (large k) (depth k) (4*n)) ≤ n
  rw [error,← mul_div_assoc,← mul_div_assoc,div_le_iff₀ (by positivity)]
  push_cast
  have h₁ := mul_le_mul_of_nonneg_right hg (show 0 ≤ (k:ℝ)^2 * n by positivity)
  have h₂ := mul_le_mul_of_nonneg_right ht (show 0 ≤ (base 8)^3 * n by positivity)
  linarith only [h₁,h₂]

noncomputable def remainder (n h : ℕ) : ℝ :=
  budget (large (order n)) (depth (order n)) (4*n) h

theorem remainder_pos (n h : ℕ) : 0 < remainder n h := by
  unfold remainder budget
  have := error_nonneg (large (order n)) (depth (order n)) (4*n)
  positivity

theorem remainder_small {A : ℝ} (ha : 0 < A) :
    ∀ᶠ n : ℕ in atTop, ∀ h : ℕ, h^4 ≤ order n →
      A * (order n:ℝ)^2 * (22 + remainder n h) ≤ n := by
  filter_upwards [plain_small (by positivity : 0 < 2*A),
    sieve_error (by positivity : 0 < 2*A)] with n hp he
  intro h hh
  unfold remainder budget
  linarith only [hp h hh,he h hh]

theorem almost_superadditive {A : ℝ} (ha : 0 < A) :
    ∀ᶠ n : ℕ in atTop, a n ≤ 1 → ∀ d e : ℕ, (d+e)^4 ≤ order n →
      A * (order n:ℝ)^2 * (count (n-d)+count (n-e)-count (n-(d+e))) ≤ n := by
  filter_upwards [order_tends.eventually (eventually_ge_atTop 1600),
    remainder_small (by positivity : 0 < 2*A)] with n hk hr
  intro hc d e he
  obtain ⟨s,h₁,h₂⟩ := canonical hk he
  have ht := adjacent (d := d) (e := e) s h₁ h₂ (by omega) (by omega)
  have hc' : count n ≤ 2 := by unfold count;exact_mod_cast ordered_small hc
  have hv : count (n-d)+count (n-e)-count (n-(d+e)) ≤ 2*(22+remainder n (d+e)) := by
    unfold remainder
    linarith
  linarith only [hr _ he,mul_le_mul_of_nonneg_left hv
    (show 0 ≤ A*(order n:ℝ)^2 by positivity)]
end A239428.Triple

namespace A239428.Triple
open OMA.S_oeis_a239428 A239428.Sift
open Filter Finset
open Real (log)

theorem between_exceptions {A : ℝ} (ha : 0 < A) :
    ∀ᶠ n : ℕ in atTop, a n ≤ 1 → ∀ h : ℕ, h^4 ≤ order n → a (n-h) ≤ 1 →
      ∀ i ≤ h, A*(order n:ℝ)^2 * count (n-i) ≤ n := by
  filter_upwards [order_tends.eventually (eventually_ge_atTop 1600),
    remainder_small (by positivity : 0 < 2*A)] with n hk hr
  intro hc h hh hc' i hi
  obtain ⟨s,h₁,h₂⟩ := canonical hk hh
  have ht := adjacent (d := i) (e := h-i) s h₁ h₂ hi (by omega)
  rw [Nat.add_sub_of_le hi] at ht
  have ca : count n ≤ 2 := by unfold count;exact_mod_cast ordered_small hc
  have cb : count (n-h) ≤ 2 := by unfold count;exact_mod_cast ordered_small hc'
  have cg : 0 ≤ count (n-(h-i)) := Nat.cast_nonneg _
  have hv : count (n-i) ≤ 2*(22+remainder n h) := by
    unfold remainder
    linarith
  linarith only [hr h hh,mul_le_mul_of_nonneg_left hv
    (show 0 ≤ A*(order n:ℝ)^2 by positivity)]

theorem obstruction_short {A : ℝ} (ha : 0 < A) :
    ∀ᶠ n : ℕ in atTop, a n ≤ 1 → ∀ h : ℕ, 1 ≤ h → h^4 ≤ order n →
      A * (order n:ℝ)^2 * (4*window n h-window n (2*h)) ≤ (n:ℝ)*h := by
  filter_upwards [order_tends.eventually (eventually_ge_atTop 1600),
    remainder_small (by positivity : 0 < 4*A)] with n hk hr
  intro hc h hl hh
  obtain ⟨s,h₁,h₂⟩ := canonical hk hh
  have ht := missing_window s h₁ h₂ hc
  have ht' : (1:ℝ) ≤ h := by exact_mod_cast hl
  have hv : 4*window n h-window n (2*h) ≤ 4*(22+remainder n h)*h := by
    unfold remainder
    linarith only [ht,ht']
  linarith only [mul_le_mul_of_nonneg_right (hr h hh) (Nat.cast_nonneg (α := ℝ) h),
    mul_le_mul_of_nonneg_left hv (show 0 ≤ A*(order n:ℝ)^2 by positivity)]

theorem eventual_of_windows {A : ℝ} (ha : 0 < A)
    (hw : ∀ᶠ n : ℕ in atTop, ∃ h : ℕ, 1 ≤ h ∧ h^4 ≤ order n ∧
      (n:ℝ)*h ≤ A * (order n:ℝ)^2 * window n h ∧ window n (2*h) ≤ 3*window n h) :
    ∀ᶠ n : ℕ in atTop, 1 < a n := by
  filter_upwards [hw,obstruction_short (by positivity : 0 < 2*A),
    eventually_gt_atTop 0] with n hw ho hn
  obtain ⟨h,hl,hu,h₁,h₂⟩ := hw
  by_contra! hc
  have hp : 0 < (n:ℝ)*h := by positivity
  linarith only [hp,h₁,ho hc h hl hu,
    mul_le_mul_of_nonneg_left h₂ (show 0 ≤ A*(order n:ℝ)^2 by positivity)]
end A239428.Triple

namespace A239428.Four
open OMA.S_oeis_a239428 A239428.Sift A239428.Residues
open Nat hiding log
open Finset
open Real (log)

def allowed (K Y t j k : ℕ) :=
  Triple.moduli K Y t j ∩ Triple.moduli K Y (t+k) j

theorem allowed_sub (K Y t j k : ℕ) : allowed K Y t j k ⊆ primes K Y :=
  inter_subset_left.trans (Triple.moduli_sub ..)

theorem omitted_card {K Y t j k X : ℕ} (hk : 8 ≤ K) (ht : 2 ≤ t)
    (hx : t+k+j ≤ 2*X) (hd : 32 * Nat.log 2 (discriminant (2*X)) ≤ K) :
    8*(primes K Y \ allowed K Y t j k).card ≤ K := by
  have hs : primes K Y \ allowed K Y t j k ⊆
      (primes K Y \ Triple.moduli K Y t j) ∪ (primes K Y \ Triple.moduli K Y (t+k) j) := by
    intro p hp
    simp only [allowed,mem_sdiff,mem_union,mem_inter] at *
    tauto
  have h₀ := (card_le_card hs).trans (card_union_le ..)
  have h₁ := Triple.few_removed (j := j) (Y := Y) hk ht
  have h₂ := Triple.few_removed (j := j) (Y := Y) hk (by omega : 2 ≤ t+k)
  have h₃ := Nat.log_mono_right (b := 2) (Triple.disc_mono hx)
  have h₄ := Nat.log_mono_right (b := 2) (Triple.disc_mono (by omega : t ≤ 2*X))
  have h₅ := Nat.log_mono_right (b := 2) (Triple.disc_mono (by omega : t+j ≤ 2*X))
  have h₆ := Nat.log_mono_right (b := 2) (Triple.disc_mono (by omega : t+k ≤ 2*X))
  omega

theorem reciprocal_bound {K : ℕ} {D : Finset ℕ} (hk : 8 ≤ K) (hc : 8*D.card ≤ K)
    (hs : ∀ p ∈ D, K ≤ p) : ∑ p ∈ D, 4/(p:ℝ) ≤ 1/2 := by
  have hb : (8:ℝ) * D.card ≤ K := by exact_mod_cast hc
  have hK : (0:ℝ) < K := by exact_mod_cast (show 0 < K by omega)
  calc
    _ ≤ ∑ _ ∈ D, 4/(K:ℝ) := by
      apply sum_le_sum
      intro p hp
      exact div_le_div_of_nonneg_left (by norm_num) hK (by exact_mod_cast hs p hp)
    _ ≤ _ := by
      rw [sum_const,nsmul_eq_mul,← mul_div_assoc,div_le_iff₀ hK]
      linarith

theorem support_four {A : Finset ℕ} {p a b c d : ℕ}
    (ha : a < p) (hb : b < p) (hc : c < p) (hd : d < p)
    (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d) (hbc : b ≠ c) (hbd : b ≠ d) (hcd : c ≠ d)
    (h : ∀ x ∈ A, x%p ≠ a ∧ x%p ≠ b ∧ x%p ≠ c ∧ x%p ≠ d) :
    (support A p).card + 4 ≤ p := by
  have ht := Triple.support_three (A := insert d A) ha hb hc hab hac hbc (by
    intro x hx
    rcases mem_insert.mp hx with rfl | h'
    · rw [Nat.mod_eq_of_lt hd]
      exact ⟨had.symm,hbd.symm,hcd.symm⟩
    · exact ⟨(h x h').1,(h x h').2.1,(h x h').2.2.1⟩)
  have he : d ∉ support A p := by
    intro hh
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hh
    exact (h x hx).2.2.2 rfl
  unfold support at he
  rw [support,image_insert,Nat.mod_eq_of_lt hd,card_insert_of_notMem he] at ht
  exact ht

theorem separated {j p : ℕ} (hj : 0 < j) (hl : 2*j+1 < p)
    (a b : Bool) : ¬ (j + rootAt p a ≡ rootAt p b [MOD p]) := by
  intro he
  have h : j + rootAt p a < p := by unfold rootAt;split <;> omega
  have hx := he.eq_of_lt_of_lt h (rootAt_lt (by omega) b)
  unfold rootAt at hx
  split_ifs at hx <;> omega

theorem cross_neq {K Y t j p v : ℕ} (hp : p ∈ Triple.moduli K Y t j)
    {a b : Bool} (hv : j+v ≡ rootAt p b [MOD p])
    (c : Bool) :
    rootAt p a ≠ back p (t%p) (rootAt p c) ∧
      v ≠ back p (t%p) (rootAt p c) := by
  obtain ⟨hpp,hl,hu⟩ := prime_info.mp (Triple.moduli_sub _ _ _ _ hp)
  obtain ⟨hp₁,hp₂⟩ := mem_inter.mp hp
  have ht := (mem_filter.mp hp₁).2
  have ht' := (mem_filter.mp hp₂).2
  have h₀ := Nat.mod_lt t hpp.pos
  have h₃ : rootAt p c < p := by unfold rootAt;have := hpp.two_le;split <;> omega
  let w := back p (t%p) (rootAt p c)
  have hw : rootAt p c + w ≡ t [MOD p] := back_add h₀ h₃
  constructor
  · intro he
    apply ht a c
    rw [he,add_comm]
    exact hw.symm
  · intro he
    apply ht' b c
    have h := hw.symm.add (Nat.ModEq.refl j)
    change v=w at he
    rw [← he,show rootAt p c + v + j = j + v + rootAt p c by omega] at h
    exact h.trans (hv.add (Nat.ModEq.refl _))
end A239428.Four

namespace A239428.Four
open OMA.S_oeis_a239428 A239428.Sift A239428.Residues
open Nat hiding log
open Finset
open Real (log)

def candidates (Y t j k : ℕ) (a b c d : Bool) :=
  (Triple.candidates Y t j a b c).filter fun x => gateAt k d (t-x)

theorem back_avoid {p x t : ℕ} {c : Bool} (hpp : p.Prime) (hl : 2 < p)
    (hu : p < t-x) (hc : gateAt 0 c (t-x)) :
    x%p ≠ back p (t%p) (rootAt p c) := by
  intro he
  have hh : rootAt p c + x%p ≡ t-x + x%p [MOD p] := by
    unfold Nat.ModEq
    rw [Nat.add_mod_mod (t-x),Nat.sub_add_cancel (by omega),he]
    exact back_add (Nat.mod_lt t hpp.pos) (rootAt_lt hl c)
  have hg := Nat.ModEq.add_right_cancel' _ hh
  exact rootAt_avoid hpp hl hu hc
    ((show (t-x)%p = rootAt p c % p from hg.symm).trans (Nat.mod_eq_of_lt (rootAt_lt hl c)))

theorem roots {K Y t j k p : ℕ} (_hk : 8 ≤ K) (hj : 0 < j) (hk' : 0 < k)
    (hK : 2*j+1 ≤ K) (hK' : 2*k+1 ≤ K) (hp : p ∈ allowed K Y t j k)
    (a b c d : Bool) :
    (support (candidates Y t j k a b c d) p).card + 4 ≤ p := by
  obtain ⟨hpp,hl,hu⟩ := prime_info.mp (allowed_sub _ _ _ _ _ hp)
  obtain ⟨hp₁,hp₂⟩ := mem_inter.mp hp
  have h₁ := rootAt_lt (by omega : 2 < p) a
  have h₂ := rootAt_lt (by omega : 2 < p) b
  have h₃ := rootAt_lt (by omega : 2 < p) c
  have h₄ := rootAt_lt (by omega : 2 < p) d
  let v := back p (rootAt p b) j
  let w := back p (t%p) (rootAt p c)
  let z := back p ((t+k)%p) (rootAt p d)
  have hv : v < p := Nat.mod_lt _ hpp.pos
  have hw : w < p := Nat.mod_lt _ hpp.pos
  have hz : z < p := Nat.mod_lt _ hpp.pos
  have hv' : j+v ≡ rootAt p b [MOD p] :=
    (back_add h₂ (by omega : j < p)).trans (Nat.mod_eq_of_lt h₂).symm
  have hw' : rootAt p c + w ≡ t [MOD p] := back_add (Nat.mod_lt _ hpp.pos) h₃
  have hz' : rootAt p d + z ≡ t+k [MOD p] := back_add (Nat.mod_lt _ hpp.pos) h₄
  obtain ⟨hc₁,hc₂⟩ := cross_neq (a := a) hp₁ hv' c
  obtain ⟨hd₁,hd₂⟩ := cross_neq (a := a) hp₂ hv' d
  refine support_four h₁ hv hw hz ?_ hc₁ hd₁ hc₂ hd₂ ?_ ?_
  · intro he
    rw [← he] at hv'
    exact separated hj (by omega) a b hv'
  · intro he
    have h := (hw'.add (Nat.ModEq.refl k)).trans hz'.symm
    rw [← he, show rootAt p c + w + k = k + rootAt p c + w by omega] at h
    exact separated hk' (by omega) c d (Nat.ModEq.add_right_cancel' _ h)
  intro x hx
  obtain ⟨hx,hd⟩ := mem_filter.mp hx
  obtain ⟨hx,hb⟩ := mem_filter.mp hx
  obtain ⟨hx,hxl,hyl,ha,hc⟩ := mem_filter.mp hx
  have he := mem_range.mp hx
  refine ⟨rootAt_avoid hpp (by omega) (by omega) ha,?_,
    back_avoid hpp (by omega) (by omega) hc,?_⟩
  · intro h
    apply rootAt_avoid (b := b) hpp (by omega) (by omega : p < x+j)
      (show gateAt 0 b (x+j) from hb)
    rw [add_comm,Nat.add_mod,Nat.mod_eq_of_lt (by omega : j < p),h]
    exact back_add h₂ (by omega)
  · apply back_avoid (t := t+k) (c := d) hpp (by omega) (by omega)
    rw [show t+k-x=t-x+k by omega]
    exact hd

structure Settings (K Y X h : ℕ) : Prop extends Triple.Settings K Y X h where
  bound : 32 * Nat.log 2 (discriminant (2*X)) ≤ K

noncomputable def error (K Y X : ℕ) : ℝ :=
  2048 * X * (1+10*log K)^4 / (Triple.base 8 * log Y)^4

theorem candidate_bound {K Y X h t j k : ℕ} (s : Settings K Y X h)
    (ht : 2 ≤ t) (ht' : t < X) (hj : 1 ≤ j) (hj' : j ≤ 2*h)
    (hk : 1 ≤ k) (hk' : k ≤ 2*h) (hz : t+k+j ≤ 2*X) (a b c d : Bool) :
    ((candidates Y t j k a b c d).card:ℝ) ≤ error K Y X := by
  have hs := allowed_sub K Y t j k
  have he := omitted_card (Y := Y) s.hk ht hz s.bound
  have hr := reciprocal_bound s.hk he (fun _ h => (prime_info.mp (mem_sdiff.mp h).1).2.1.le)
  have hA : candidates Y t j k a b c d ⊆ range X :=
    (filter_subset ..).trans ((filter_subset ..).trans ((filter_subset ..).trans (range_mono ht')))
  have ht := sieve4 s.hk s.hy hs hr s.hx hA
    (fun _ h => roots s.hk hj hk (by have := s.hh;omega) (by have := s.hh;omega) h a b c d)
  have hl := Real.log_pos (by exact_mod_cast (show 1 < Y from
      lt_of_lt_of_le (by have := s.hk;omega) s.hy) : (1:ℝ) < Y)
  have := Triple.base_pos 8
  apply (le_div_iff₀ (by positivity : (0:ℝ) < (Triple.base 8 * log Y)^4)).mpr
  have h₁ := Real.log_natCast_nonneg K
  have hu := pow_le_pow_left₀ (mul_nonneg this.le hl.le)
    (mul_le_mul_of_nonneg_right (Triple.base_lower s.hk) hl.le) 4
  rw [← Triple.base_sq] at ht
  linarith only [mul_le_mul_of_nonneg_left hu (Nat.cast_nonneg (α := ℝ) (candidates Y t j k a b c d).card),
    mul_le_mul_of_nonneg_right ht (show 0 ≤ (1+10*log K)^4 by positivity)]
end A239428.Four

namespace A239428.Four
open OMA.S_oeis_a239428 A239428.Sift
open Nat hiding log
open Finset
open Real (log)

abbrev Index := ℕ × ℕ × ℕ × ℕ × Bool × Bool × Bool × Bool
def indices (h : ℕ) : Finset Index :=
  range h ×ˢ range h ×ˢ range h ×ˢ range h ×ˢ (univ : Finset (Bool × Bool × Bool × Bool))
def piece (Y m : ℕ) (i : Index) :=
  let (a,b,c,f,p,q,r,s) := i
  (candidates Y (m-a-c) (a+(b+1)) (c+(f+1)) p q r s).image (·+a)
def exceptions (Y m h : ℕ) := (indices h).biUnion (piece Y m)

theorem index_card (h : ℕ) : (indices h).card = 16*h^4 := by
  simp [indices]
  ring

theorem count_exceptions {K Y X h m : ℕ} (s : Settings K Y X h)
    (hm : 2*h+2 ≤ m) (hx : m < X) :
    ((exceptions Y m h).card:ℝ) ≤ 16*(h:ℝ)^4 * error K Y X := by
  have hh : ∀ i ∈ indices h, ((piece Y m i).card:ℝ) ≤ error K Y X := by
    rintro ⟨a,b,c,f,p,q,r,u⟩ hi
    simp only [indices,mem_product,mem_range] at hi
    have ht := candidate_bound (t := m-a-c) (j := a+(b+1)) (k := c+(f+1))
      s (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) p q r u
    exact le_trans (Nat.cast_le.mpr card_image_le) ht
  calc
    _ ≤ ((∑ i ∈ indices h, (piece Y m i).card : ℕ):ℝ) := by
      exact_mod_cast card_biUnion_le
    _ ≤ _ := by
      rw [Nat.cast_sum]
      have ht := sum_le_card_nsmul (indices h) _ _ hh
      rw [nsmul_eq_mul,index_card,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat] at ht
      exact ht

theorem flank {x d e h : ℕ} (hd : d ≤ h) (he : e ≤ h)
    (hx : (intervalCount x).Prime)
    (ha : ¬(intervalCount (x-d)).Prime) (hb : ¬(intervalCount (x+e)).Prime) :
    ∃ a < h, ∃ b < h, ∃ p q : Bool, gateAt 0 p (x-a) ∧ gateAt (a+(b+1)) q (x-a) := by
  obtain ⟨u,hu₁,hu₂,p,hp⟩ := Triple.transition (by omega : x-d ≤ x) (by tauto)
  obtain ⟨v,hv₁,hv₂,q,hq⟩ := Triple.transition (by omega : x ≤ x+e) (by tauto)
  refine ⟨x-u,by omega,v-x-1,by omega,p,q,?_,?_⟩
  · rwa [show x-(x-u)=u by omega]
  · change gateAt 0 q (x-(x-u)+(x-u+(v-x-1+1)))
    rwa [show x-(x-u)+(x-u+(v-x-1+1))=v by omega]

theorem four_events {m d e h x Y : ℕ} (hx : x ∈ ordered m)
    (hd : d ≤ h) (he : e ≤ h) (hl : Y+h < x) (hu : Y+h < m-x)
    (h₁ : x ∉ ordered (m-d)) (h₂ : x ∉ ordered (m+e))
    (h₃ : m-x ∉ ordered (m-d)) (h₄ : m-x ∉ ordered (m+e)) :
    x ∈ exceptions Y m h := by
  obtain ⟨hx',hy'⟩ := mem_ordered.mp hx
  have ht : ¬ (intervalCount (x-d)).Prime := by
    intro hh
    exact h₃ (mem_ordered.mpr ⟨hy',by rwa [show m-d-(m-x)=x-d by omega]⟩)
  have ht' : ¬ (intervalCount (x+e)).Prime := by
    intro hh
    exact h₄ (mem_ordered.mpr ⟨hy',by rwa [show m+e-(m-x)=x+e by omega]⟩)
  have hv : ¬ (intervalCount (m-x-d)).Prime := by
    intro hh
    exact h₁ (mem_ordered.mpr ⟨hx',by rwa [show m-d-x=m-x-d by omega]⟩)
  have hv' : ¬ (intervalCount (m-x+e)).Prime := by
    intro hh
    exact h₂ (mem_ordered.mpr ⟨hx',by rwa [show m+e-x=m-x+e by omega]⟩)
  obtain ⟨a,ha,b,hb,p,q,hp,hq⟩ := flank hd he hx' ht ht'
  obtain ⟨c,hc,f,hf,r,s,hr,hs⟩ := flank hd he hy' hv hv'
  refine mem_biUnion.mpr ⟨(a,b,c,f,p,q,r,s),by simp [indices,ha,hb,hc,hf],?_⟩
  apply mem_image.mpr
  refine ⟨x-a,?_,by omega⟩
  have hh : m-a-c-(x-a)=m-x-c := by omega
  refine mem_filter.mpr ⟨mem_filter.mpr ⟨mem_filter.mpr
      ⟨mem_range.mpr ?_,?_,?_,hp,?_⟩,hq⟩,?_⟩
  · omega
  · omega
  · omega
  · rwa [hh]
  · rwa [hh]
end A239428.Four

namespace A239428.Four
open OMA.S_oeis_a239428 A239428.Sift
open Nat hiding log
open Finset Filter
open Real (log)

theorem bridge_nat {m d e h : ℕ} (Y : ℕ) (hd : d ≤ h) (he : e ≤ h) :
    (ordered m).card ≤ 2*((ordered (m-d)).card + (ordered (m+e)).card + (Y+h+1)) +
      (exceptions Y m h).card := by
  let B := ordered (m-d) ∪ ordered (m+e) ∪ range (Y+h+1)
  let R := Triple.reflectAt m B
  have hs : ordered m ⊆ B ∪ R ∪ exceptions Y m h := by
    intro x hx
    have hx' := pos_of_good (mem_ordered.mp hx).2
    by_cases h₁ : x ∈ B
    · exact mem_union_left _ (mem_union_left _ h₁)
    by_cases h₂ : m-x ∈ B
    · exact mem_union_left _ (mem_union_right _ (mem_image.mpr ⟨m-x,h₂,by omega⟩))
    simp only [B,mem_union,mem_range,not_or] at h₁ h₂
    exact mem_union_right _ (four_events hx hd he (by omega) (by omega)
      h₁.1.1 h₁.1.2 h₂.1.1 h₂.1.2)
  have hb : B.card ≤ (ordered (m-d)).card + (ordered (m+e)).card + (Y+h+1) :=
    (card_union_le ..).trans (Nat.add_le_add (card_union_le ..) (card_range _).le)
  have hr : R.card ≤ B.card := card_image_le
  have ht := card_le_card hs
  have hc := card_union_le B R
  have hu := card_union_le (B ∪ R) (exceptions Y m h)
  omega

noncomputable def budget (K Y X h : ℕ) : ℝ :=
  2*(Y+h+1) + 16*(h:ℝ)^4 * error K Y X

theorem bridge {K Y X m d e h : ℕ} (s : Settings K Y X h) (hm : 2*h+2 ≤ m)
    (hx : m < X) (hd : d ≤ h) (he : e ≤ h) :
    Triple.count m ≤ 2*(Triple.count (m-d) + Triple.count (m+e)) + budget K Y X h := by
  have h₁ := Nat.cast_le (α := ℝ) |>.mpr (bridge_nat (m := m) Y hd he)
  push_cast at h₁
  unfold Triple.count budget
  linarith only [h₁,count_exceptions s hm hx]

theorem canonical {n h : ℕ} (hk : 1600 ≤ Triple.order n) (hh : h ≤ Triple.order n) :
    Settings (Triple.large (Triple.order n)) (Triple.depth (Triple.order n)) (4*n) h ∧
      4*h+2 ≤ n := by
  have ho : Triple.order n ≤ n := Nat.log_le_self _ _
  have hp := Triple.depth_pow (by omega : 0 < n)
  have hd := Triple.deep_enough hk
  have hm := (Nat.le_self_pow (by decide : 80 ≠ 0) (Triple.depth (Triple.order n))).trans hp
  have he := Triple.disc_log n
  refine ⟨⟨⟨?_,hd,by omega,?_,?_⟩,?_⟩,?_⟩ <;> unfold Triple.large at * <;> omega

theorem coeff_small {B : ℝ} (hb : 0 < B) :
    ∀ᶠ k : ℕ in Filter.atTop, ∀ h : ℕ, h^3 ≤ k →
      B * (h:ℝ)^4 * (1+10*log (Triple.large k))^4 ≤ (k:ℝ)^2 := by
  filter_upwards [Triple.log_coeff (pow_pos hb 3), Filter.eventually_ge_atTop 1] with k hk h₀
  intro h hh
  have hh' : (h:ℝ)^3 ≤ k := by exact_mod_cast hh
  have h₁ := pow_le_pow_left₀ (by positivity) hh' 4
  apply le_of_pow_le_pow_left₀ (by decide : 3 ≠ 0) (by positivity)
  have ht := mul_le_mul hk h₁ (by positivity) (by positivity : (0:ℝ) ≤ k)
  have hu : 1 ≤ (k:ℝ) := by exact_mod_cast h₀
  have hc := pow_le_pow_right₀ hu (by decide : 5 ≤ 6)
  linarith only [ht,hc]
end A239428.Four

namespace A239428.Four
open OMA.S_oeis_a239428 A239428.Sift
open Triple (large order depth order_tends depth_log base base_pos count)
open Filter Finset
open Real (log)

theorem sieve_error {A : ℝ} (ha : 0 < A) :
    ∀ᶠ n : ℕ in atTop, ∀ h : ℕ, h^3 ≤ order n →
      A * (order n:ℝ)^2 * (16*(h:ℝ)^4 *
        error (large (order n)) (depth (order n)) (4*n)) ≤ n := by
  have hb := base_pos 8
  let B := A*16*2048*4*320^4 / (base 8)^4
  have hB : 0 < B := by unfold B;positivity
  filter_upwards [order_tends.eventually (eventually_ge_atTop 1600),
    order_tends.eventually (coeff_small hB)] with n hk he
  intro h hh
  let k := order n
  have hg : B*h^4*(1+10*log (large k))^4 ≤ (k:ℝ)^2 := he h hh
  unfold B at hg
  rw [div_mul_eq_mul_div,div_mul_eq_mul_div,div_le_iff₀ (by positivity : (0:ℝ) < base 8^4)] at hg
  have hd := depth_log (k := k) hk
  have hk' : 0 < k := by unfold k; omega
  have hl : 0 < log (depth k) :=
    by linarith only [hd,show (0:ℝ) < k by positivity]
  have ht := pow_le_pow_left₀ (by positivity) hd 4
  change A * (k:ℝ)^2 * (16*(h:ℝ)^4 * error (large k) (depth k) (4*n)) ≤ n
  rw [error,← mul_div_assoc,← mul_div_assoc,div_le_iff₀ (by positivity)]
  push_cast
  have h₁ := mul_le_mul_of_nonneg_right hg (show 0 ≤ (k:ℝ)^2 * n by positivity)
  have h₂ := mul_le_mul_of_nonneg_right ht (show 0 ≤ (base 8)^4 * n by positivity)
  linarith only [h₁,h₂]

theorem budget_small {A : ℝ} (ha : 0 < A) :
    ∀ᶠ n : ℕ in atTop, ∀ h : ℕ, h^3 ≤ order n →
      A * (order n:ℝ)^2 * (8 + budget (large (order n)) (depth (order n)) (4*n) h) ≤ n := by
  filter_upwards [Triple.plain_small (by positivity : 0 < 4*A),
    sieve_error (by positivity : 0 < 2*A),order_tends.eventually (eventually_ge_atTop 1600)]
    with n hp he hk
  intro h hh
  have hd := Triple.deep_enough hk
  unfold large at hd
  have h₀ := (Nat.le_self_pow (by decide : 3 ≠ 0) h).trans hh
  have ht : (h:ℝ) ≤ depth (order n) := by exact_mod_cast (show h ≤ depth (order n) by omega)
  have hv : 8+2*((depth (order n):ℝ)+h+1) ≤ 2*(24+2*(depth (order n):ℝ)+(0:ℝ)) :=
    by linarith
  have hx := hp 0 (by simp)
  rw [Nat.cast_zero] at hx
  unfold budget
  linarith only [hx,he h hh,mul_le_mul_of_nonneg_left hv
    (show 0 ≤ A*(order n:ℝ)^2 by positivity)]

theorem sandwich {A : ℝ} (ha : 0 < A) :
    ∀ᶠ n : ℕ in atTop, ∀ d e h : ℕ, d ≤ h → e ≤ h → h^3 ≤ order n →
      A*(order n:ℝ)^2 * (8 + count n - 2*(count (n-d)+count (n+e))) ≤ n := by
  filter_upwards [budget_small ha,order_tends.eventually (eventually_ge_atTop 1600)]
    with n hb hk
  intro d e h hd he hh
  obtain ⟨s,hs⟩ := canonical hk ((Nat.le_self_pow (by decide : 3 ≠ 0) h).trans hh)
  have ht := bridge s (by omega : 2*h+2 ≤ n) (by omega) hd he
  exact le_trans (mul_le_mul_of_nonneg_left (by linarith only [ht])
    (by positivity : 0 ≤ A*(order n:ℝ)^2)) (hb h hh)

theorem between_exceptions {A : ℝ} (ha : 0 < A) :
    ∀ᶠ n : ℕ in atTop, a n ≤ 1 → ∀ h : ℕ, h^3 ≤ order n → a (n-h) ≤ 1 →
      ∀ i ≤ h, A*(order n:ℝ)^2 * count (n-i) ≤ n := by
  filter_upwards [budget_small ha,order_tends.eventually (eventually_ge_atTop 1600)]
    with n hb hk
  intro ha h hh hc i hi
  obtain ⟨s,hs⟩ := canonical hk ((Nat.le_self_pow (by decide : 3 ≠ 0) h).trans hh)
  have ht := bridge (d := h-i) (e := i) s (by omega : 2*h+2 ≤ n-i) (by omega) (by omega) hi
  rw [Nat.sub_add_cancel (by omega),show n-i-(h-i)=n-h by omega] at ht
  have h₁ : count n ≤ 2 := by unfold count;exact_mod_cast ordered_small ha
  have h₂ : count (n-h) ≤ 2 := by unfold count;exact_mod_cast ordered_small hc
  exact le_trans (mul_le_mul_of_nonneg_left (by linarith only [ht,h₁,h₂])
    (by positivity : 0 ≤ A*(order n:ℝ)^2)) (hb h hh)
end A239428.Four

namespace A239428.Four
open OMA.S_oeis_a239428
open Triple (order count order_tends)
open Filter Finset

def High (A : ℝ) (n : ℕ) : Prop := (n:ℝ) < A*(order n:ℝ)^2*count n

theorem plateau {A : ℝ} (ha : 0 < A) :
    ∀ᶠ n : ℕ in atTop, High A n → ∀ h : ℕ, h^3 ≤ order n →
      (∀ d ≤ h, (n:ℝ) < 8*A*(order n:ℝ)^2*count (n-d)) ∨
      (∀ e ≤ h, (n:ℝ) < 8*A*(order n:ℝ)^2*count (n+e)) := by
  filter_upwards [sandwich (show 0 < 2*A by positivity)] with n hn
  intro hh h hl
  unfold High at hh
  by_contra! hc
  obtain ⟨⟨d,hd,hd'⟩,e,he,he'⟩ := hc
  linarith only [hn d e h hd he hl,hh,hd',he',
    show 0 ≤ A*(order n:ℝ)^2 by positivity]

theorem no_flanked {A : ℝ} (ha : 0 < A) :
    ∀ᶠ n : ℕ in atTop, High A n → ∀ d e h : ℕ, d ≤ h → e ≤ h → h^3 ≤ order n →
      a (n-d) ≤ 1 → 1 < a (n+e) := by
  filter_upwards [sandwich ha] with n hn
  intro hh d e h hd he hl hc
  by_contra! hu
  have h₁ : count (n-d) ≤ 2 := by unfold count;exact_mod_cast ordered_small hc
  have h₂ : count (n+e) ≤ 2 := by unfold count;exact_mod_cast ordered_small hu
  apply (not_le.mpr hh)
  exact le_trans (mul_le_mul_of_nonneg_left (by linarith)
    (by positivity : 0 ≤ A*(order n:ℝ)^2)) (hn d e h hd he hl)

open scoped Classical
noncomputable def drops (A : ℝ) (N : ℕ) :=
  (Ioc N (2*N)).filter fun n => High A n ∧ a (n+1) ≤ 1

theorem separated_drops {A : ℝ} (ha : 0 < A) :
    ∀ᶠ N : ℕ in atTop, ∀ x ∈ drops A N, ∀ y ∈ drops A N, x < y →
      order N < (y-x)^3 := by
  obtain ⟨B,hB⟩ := eventually_atTop.mp (no_flanked ha)
  filter_upwards [eventually_ge_atTop B] with N hN
  intro x hx y hy hlt
  obtain ⟨_,_,hx₁⟩ := mem_filter.mp hx
  obtain ⟨hy,hh,hy₁⟩ := mem_filter.mp hy
  obtain ⟨hy₁',_⟩ := mem_Ioc.mp hy
  by_contra! hc
  have hs := hc.trans (Nat.log_mono_right (b := 2) hy₁'.le)
  have h := hB y (by omega) hh (y-(x+1)) 1 (y-x) (by omega) (by omega) hs
  rw [show y-(y-(x+1))=x+1 by omega] at h
  exact hy₁.not_gt (h hx₁)

theorem count_drops {A : ℝ} (ha : 0 < A) :
    ∀ᶠ N : ℕ in atTop, ∀ h : ℕ, h^3 ≤ order N →
      (drops A N).card * h ≤ N+h := by
  filter_upwards [separated_drops ha] with N hn
  intro h hh
  have hs : Set.MapsTo (fun z : ℕ × ℕ => z.1+z.2) ↑(drops A N ×ˢ range h) ↑(Ioc N (2*N+h)) := by
    rintro ⟨x,i⟩ hx
    obtain ⟨hx,hi⟩ := mem_product.mp hx
    have ht := mem_Ioc.mp (mem_filter.mp hx).1
    have hl := mem_range.mp hi
    change x+i ∈ Ioc N (2*N+h)
    exact mem_Ioc.mpr ⟨by omega,by omega⟩
  have hi : Set.InjOn (fun z : ℕ × ℕ => z.1+z.2) ↑(drops A N ×ˢ range h) := by
    rintro ⟨x,i⟩ hx ⟨y,j⟩ hy he
    obtain ⟨hx,hi⟩ := mem_product.mp hx
    obtain ⟨hy,hj⟩ := mem_product.mp hy
    have hl := mem_range.mp hi
    have hu := mem_range.mp hj
    change x+i=y+j at he
    rcases lt_trichotomy x y with ht|ht|ht
    · exact False.elim ((hn x hx y hy ht).not_ge
        ((Nat.pow_le_pow_left (show y-x ≤ h by omega) 3).trans hh))
    · exact Prod.ext ht (show i=j by omega)
    · exact False.elim ((hn y hy x hx ht).not_ge
        ((Nat.pow_le_pow_left (show x-y ≤ h by omega) 3).trans hh))
  have ht := card_le_card_of_injOn _ hs hi
  rw [card_product,card_range,Nat.card_Ioc] at ht
  omega
end A239428.Four

namespace A239428.Frequency
open OMA.S_oeis_a239428 A239428.Sift
open Triple (order depth large)
open Filter Finset
open Real (log)

def population (N : ℕ) := good N (3*N)
def targets (N : ℕ) :=
  (Ioc (2*N) (6*N)).filter fun n => N ≤ 4096*(order N)^4*a n

theorem enough :
    ∀ᶠ N : ℕ in atTop, N ≤ 8*(order N)^2*(enters N).card := by
  filter_upwards [enter_many,eventually_gt_atTop 1,Triple.order_tends.eventually
    (eventually_ge_atTop 1)] with N hm hn hk
  have he := Nat.lt_pow_succ_log_self (by decide : 1 < 2) N
  have hh := Real.log_le_log (by positivity : (0:ℝ)<N)
    (show (N:ℝ) ≤ ↑(2^(order N+1) : ℕ) by exact_mod_cast he.le)
  rw [Nat.cast_pow,Nat.cast_ofNat,Real.log_pow,Nat.cast_add_one] at hh
  have hl : (1:ℝ) ≤ order N := by exact_mod_cast hk
  have hu : log N ≤ 2*(order N:ℝ) := by
    linarith only [hh,hl,mul_le_mul_of_nonneg_left Real.log_two_lt_d9.le
      (show 0 ≤ (order N:ℝ)+1 by positivity)]
  have ht := pow_le_pow_left₀ (Real.log_natCast_nonneg _) hu 2
  have hs : (N:ℝ) ≤ 8*(order N:ℝ)^2*(enters N).card := by
    linarith only [hm,mul_le_mul_of_nonneg_left ht (Nat.cast_nonneg (α := ℝ) (enters N).card)]
  exact_mod_cast hs

theorem enters_sub (N : ℕ) : enters N ⊆ population N := by
  intro x hx
  obtain ⟨hx,hg⟩ := mem_filter.mp (mem_filter.mp hx).1
  exact mem_filter.mpr ⟨mem_Ioc.mpr ⟨(mem_Ioc.mp hx).1,by have := mem_Ioc.mp hx;omega⟩,hg⟩

def fiber (A : Finset ℕ) (n : ℕ) :=
  (A ×ˢ A).filter fun z => z.1 + z.2 = n

theorem sum_pairs {A : Finset ℕ} {N : ℕ} (hs : A ⊆ population N) :
    A.card^2 = ∑ n ∈ Ioc (2*N) (6*N), (fiber A n).card := by
  have ht : Set.MapsTo (fun z : ℕ × ℕ => z.1+z.2) ↑(A ×ˢ A) ↑(Ioc (2*N) (6*N)) := by
    rintro ⟨x,y⟩ hx
    obtain ⟨hx,hy⟩ := mem_product.mp hx
    have h₁ := mem_Ioc.mp (mem_filter.mp (hs hx)).1
    have h₂ := mem_Ioc.mp (mem_filter.mp (hs hy)).1
    change x+y ∈ Ioc (2*N) (6*N)
    exact mem_Ioc.mpr ⟨by omega,by omega⟩
  rw [sq,← card_product,card_eq_sum_card_fiberwise ht]
  rfl

theorem upper {A : Finset ℕ} {N : ℕ} (hs : A ⊆ population N) (n : ℕ) :
    (fiber A n).card ≤ 2*a n := by
  apply le_trans _ (fiber_le N (3*N) n)
  apply card_le_card
  intro z hz
  obtain ⟨hz,he⟩ := mem_filter.mp hz
  obtain ⟨hx,hy⟩ := mem_product.mp hz
  exact mem_filter.mpr ⟨mem_product.mpr ⟨hs hx,hs hy⟩,he⟩

theorem many_pairs {A : Finset ℕ} {N : ℕ} (hn : 0 < N) (hs : A ⊆ population N)
    (hc : N ≤ 16*(order N)^2*A.card) :
    A.card^2 ≤ 2*∑ n ∈ targets N, (fiber A n).card := by
  let B := 4096*(order N)^4
  have hb : 0 < B := by
    have ht : 0 < order N := by
      by_contra! h
      rw [Nat.eq_zero_of_le_zero h] at hc
      simp at hc
      omega
    unfold B
    positivity
  let I := Ioc (2*N) (6*N)
  have hu : B*A.card^2 ≤ B*(∑ n ∈ targets N, (fiber A n).card)+4*N*(2*N) := by
    rw [sum_pairs hs,mul_sum,targets,sum_filter,mul_sum]
    have hl : (I.card:ℕ)=4*N := by rw [Nat.card_Ioc];omega
    have hx : 4*N*(2*N) = ∑ _ ∈ I, 2*N := by rw [sum_const,smul_eq_mul,hl]
    rw [hx,← sum_add_distrib]
    apply sum_le_sum
    intro n _
    split
    · omega
    · rename_i h
      have hm := Nat.mul_le_mul_left B (upper hs n)
      rw [mul_zero,zero_add]
      change ¬ N ≤ B*a n at h
      linarith
  apply Nat.le_of_mul_le_mul_left _ hb
  unfold B at *
  have hh := Nat.pow_le_pow_left hc 2
  linarith only [hu,hh]
end A239428.Frequency

namespace A239428.Frequency
open OMA.S_oeis_a239428 A239428.Sift
open Triple (order depth large)
open Filter Finset

theorem population_le {N : ℕ} (hn : 0 < N) (hc : N ≤ 8*(order N)^2*(enters N).card) :
    (population N).card ≤ 2*(targets N).card := by
  have hp := card_le_card (enters_sub N)
  have hm := hc.trans (Nat.mul_le_mul_left (8*(order N)^2) hp)
  have hc' : N ≤ 16*(order N)^2*(population N).card := by
    linarith only [hm,hn]
  have hv := many_pairs hn (Subset.rfl : population N ⊆ population N) hc'
  have hs := sum_le_card_nsmul (targets N) (fun n => (fiber (population N) n).card)
    (population N).card (fun n _ => fiber_size N (3*N) n)
  rw [smul_eq_mul] at hs
  have hg : 0 < (population N).card := by
    by_contra! h
    rw [Nat.eq_zero_of_le_zero h,mul_zero] at hm
    omega
  apply Nat.le_of_mul_le_mul_right _ hg
  linarith only [hv,hs]

open scoped Classical
noncomputable section
def short (N H : ℕ) :=
  (enters N).filter fun x => ∃ j ∈ Icc 1 H, ∃ b : Bool, gateAt j b x

def long (N H : ℕ) := enters N \ short N H

theorem stays {x H N : ℕ} (hn : 0 < N) (hx : x ∈ long N H) :
    ∀ j ≤ H, intervalCount (x+j) = intervalCount x := by
  obtain ⟨hx',hh⟩ := mem_sdiff.mp hx
  obtain ⟨hl,hu,_,_⟩ := enter_info hn hx'
  simp only [short,mem_filter,hx',true_and] at hh
  push Not at hh
  intro j hj
  induction j with
  | zero => rfl
  | succ j ih =>
    have ha : ¬ (x+(j+1)).Prime := hh _ (mem_Icc.mpr ⟨by omega,hj⟩) false
    have hb : ¬ (2*(x+(j+1))-1).Prime := hh _ (mem_Icc.mpr ⟨by omega,hj⟩) true
    have ht := step_eq (x+j) (by omega)
    rw [show 2*(x+j)+1=2*(x+(j+1))-1 by omega,add_assoc,if_neg ha,if_neg hb] at ht
    exact ht.trans (ih (by omega))

theorem apart {x y H N : ℕ} (hn : 0 < N) (hx : x ∈ long N H)
    (hy : y ∈ long N H) (hlt : x < y) : x+H < y := by
  by_contra! h
  have he := (mem_filter.mp (mem_sdiff.mp hy).1).2
  have h₁ := stays hn hx (y-x) (by omega)
  have h₂ := stays hn hx (y-1-x) (by omega)
  rw [Nat.add_sub_of_le hlt.le] at h₁
  rw [Nat.add_sub_of_le (by omega : x ≤ y-1)] at h₂
  omega

theorem long_count {N H : ℕ} (hn : 0 < N) (hh : H ≤ N) :
    (long N H).card * H ≤ (population N).card := by
  have hs : Set.MapsTo (fun z : ℕ × ℕ => z.1+z.2) ↑(long N H ×ˢ range H) ↑(population N) := by
    rintro ⟨x,i⟩ hx
    obtain ⟨hx,hi⟩ := mem_product.mp hx
    obtain ⟨hl,hu,hp,_⟩ := enter_info hn (mem_sdiff.mp hx).1
    have he := mem_range.mp hi
    change x+i ∈ population N
    exact mem_filter.mpr ⟨mem_Ioc.mpr ⟨by omega,by omega⟩,by rwa [stays hn hx i he.le]⟩
  have hi : Set.InjOn (fun z : ℕ × ℕ => z.1+z.2) ↑(long N H ×ˢ range H) := by
    rintro ⟨x,i⟩ hx ⟨y,j⟩ hy he
    obtain ⟨hx,hi⟩ := mem_product.mp hx
    obtain ⟨hy,hj⟩ := mem_product.mp hy
    have hl := mem_range.mp hi
    have hu := mem_range.mp hj
    change x+i=y+j at he
    rcases lt_trichotomy x y with ht|ht|ht
    · have := apart hn hx hy ht
      omega
    · exact Prod.ext ht (show i=j by omega)
    · have := apart hn hy hx ht
      omega
  have ht := card_le_card_of_injOn _ hs hi
  rwa [card_product,card_range] at ht

theorem short_count {N H : ℕ} (hn : 0 < N) (hh : H ≤ N)
    (ht : 2*(population N).card < H*(enters N).card) :
    (enters N).card ≤ 2*(short N H).card := by
  have he : (long N H).card + (short N H).card = (enters N).card :=
    card_sdiff_add_card_eq_card (by intro x hx; simp only [short,mem_filter] at hx;exact hx.1)
  have hl := long_count hn hh
  by_contra! h
  have hc : H*(enters N).card ≤ H*(2*(long N H).card) :=
    Nat.mul_le_mul_left _ (by omega)
  linarith only [hc,ht,hl]
end
end A239428.Frequency

namespace A239428.Frequency
open OMA.S_oeis_a239428 A239428.Sift
open Triple (order depth large)
open Filter Finset
open scoped Classical

theorem settings {N H : ℕ} (hk : 1600 ≤ order N) (hh : H ≤ order N) :
    Four.Settings (large (order N)) (depth (order N)) (8*N) H := by
  have ho : order N ≤ N := Nat.log_le_self _ _
  have hp := Triple.depth_pow (by omega : 0 < N)
  have hd := Triple.deep_enough hk
  have he := Triple.disc_log (2*N)
  rw [show 4*(2*N)=8*N by omega,show order (2*N) = order N+1 by
    rw [mul_comm 2 N];exact Nat.log_mul_base (by decide) (by omega)] at he
  refine ⟨⟨?_,hd,by omega,?_,?_⟩,?_⟩ <;> unfold large at * <;> omega

abbrev Index := ℕ × ℕ × Bool × Bool

def indices (H : ℕ) : Finset Index :=
  Icc 1 H ×ˢ Icc 1 H ×ˢ (univ : Finset (Bool × Bool))

def testset (Y t : ℕ) (i : Index) :=
  Four.candidates Y t i.1 i.2.1 true i.2.2.1 true i.2.2.2

theorem short_info {N H x : ℕ} (hn : 1 ≤ N) (hx : x ∈ short N H) :
    N < x ∧ x ≤ 2*N ∧ (2*x-1).Prime ∧ ∃ j ∈ Icc 1 H, ∃ b, gateAt j b x := by
  simp only [short,mem_filter] at hx
  obtain ⟨hx,hj⟩ := hx
  obtain ⟨hl,hu,_,hp⟩ := enter_info hn hx
  exact ⟨hl,hu,hp,hj⟩

theorem inject_short {N H t Y : ℕ} (hn : 1 ≤ N) (hy : Y ≤ N) :
    (fiber (short N H) t).card ≤ ∑ i ∈ indices H, (testset Y t i).card := by
  refine le_trans ?_ (card_biUnion_le (s := indices H) (t := testset Y t))
  apply card_le_card_of_injOn Prod.fst
  · rintro ⟨x,y⟩ h
    obtain ⟨hh,he⟩ := mem_filter.mp h
    obtain ⟨hx,hy'⟩ := mem_product.mp hh
    obtain ⟨hx₁,hx₂,hx₃,j,hj,b,hb⟩ := short_info hn hx
    obtain ⟨hy₁,hy₂,hy₃,k,hk,d,hd⟩ := short_info hn hy'
    change x+y=t at he
    refine mem_biUnion.mpr ⟨(j,k,b,d),by simp [indices,hj,hk],?_⟩
    refine mem_filter.mpr ⟨mem_filter.mpr ⟨mem_filter.mpr
      ⟨mem_range.mpr ?_,?_,?_,hx₃,?_⟩,hb⟩,?_⟩
    · dsimp;omega
    · dsimp;omega
    · dsimp;omega
    · change (2*(t-x)-1).Prime
      rwa [show t-x=y by omega]
    · change gateAt k d (t-x)
      rwa [show t-x=y by omega]
  · rintro ⟨x,y⟩ hx ⟨u,v⟩ hu he
    have h₁ : x+y=t := (mem_filter.mp hx).2
    have h₂ : u+v=t := (mem_filter.mp hu).2
    change x=u at he
    exact Prod.ext he (by dsimp;omega)

theorem bounded_short {N H t : ℕ} (hk : 1600 ≤ order N) (hh : H ≤ order N)
    (ht : t ∈ targets N) :
    ((fiber (short N H) t).card:ℝ) ≤ 4*(H:ℝ)^2 *
      Four.error (large (order N)) (depth (order N)) (8*N) := by
  have ho : order N ≤ N := Nat.log_le_self _ _
  have hp := Triple.depth_pow (by omega : 0 < N)
  have hd := (Nat.le_self_pow (by decide : 80 ≠ 0) (depth (order N))).trans hp
  obtain ⟨ht₁,ht₂⟩ := mem_Ioc.mp (mem_filter.mp ht).1
  have hs (i) (hi : i ∈ indices H) :
      ((testset (depth (order N)) t i).card:ℝ) ≤
        Four.error (large (order N)) (depth (order N)) (8*N) := by
    obtain ⟨j,k,b,d⟩ := i
    simp only [indices,mem_product,mem_Icc] at hi
    exact Four.candidate_bound (settings hk hh) (t := t) (j := j) (k := k)
      (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
      true b true d
  have hb := sum_le_card_nsmul (indices H) _ _ hs
  have hic : (indices H).card = 4*H^2 := by simp [indices,Nat.card_Icc];ring
  rw [nsmul_eq_mul,hic,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat,← Nat.cast_sum] at hb
  exact (Nat.cast_le.mpr (inject_short (by omega) hd)).trans hb
end A239428.Frequency

namespace A239428.Frequency
open OMA.S_oeis_a239428 A239428.Sift
open Triple (order depth large base base_pos)
open Filter Finset
open Real (log)
open scoped Classical

noncomputable def weight (k : ℕ) : ℝ := 1 + 10 * log (large k)
theorem weight_ge (k : ℕ) : 1 ≤ weight k :=
  le_add_of_nonneg_right (mul_nonneg (by norm_num) (Real.log_natCast_nonneg _))

noncomputable def coef : ℝ := (16^2*8*2048*8*320^4) / (base 8)^4
theorem coef_pos : 0 < coef := by have := base_pos 8;unfold coef;positivity

theorem cost_short {N H : ℕ} (hk : 1600 ≤ order N) (hh : H ≤ order N)
    (hc : N ≤ 16*(order N)^2*(short N H).card) :
    ((short N H).card:ℝ)^2 ≤ 8*(targets N).card*(H:ℝ)^2 *
      Four.error (large (order N)) (depth (order N)) (8*N) := by
  have ho : order N ≤ N := Nat.log_le_self _ _
  have hs : short N H ⊆ population N := by
    intro x hx
    simp only [short,mem_filter] at hx
    exact enters_sub N hx.1
  have h₀ := Nat.cast_le (α := ℝ) |>.mpr (many_pairs (by omega) hs hc)
  push_cast at h₀
  have ht := sum_le_card_nsmul (targets N) _ _ (fun t ht => bounded_short hk hh ht)
  rw [nsmul_eq_mul] at ht
  linarith only [h₀,ht]

theorem squeeze {N H : ℕ} (hk : 1600 ≤ order N) (hh : H ≤ order N)
    (hc : N ≤ 16*(order N)^2*(short N H).card) :
    (N:ℝ) ≤ coef * (targets N).card * (H:ℝ)^2 * weight (order N)^4 := by
  have ho : order N ≤ N := Nat.log_le_self _ _
  have hp : 0 < N := by omega
  have hb := base_pos 8
  have hl := Triple.depth_log hk
  have ht : 0 < log (depth (order N)) := by
    have he : (0:ℝ) < order N := by exact_mod_cast (by omega : 0 < order N)
    linarith
  have h₀ : (N:ℝ) ≤ 16*(order N:ℝ)^2*(short N H).card := by exact_mod_cast hc
  have h₁ := pow_le_pow_left₀ (by positivity) h₀ 2
  have h₂ := cost_short hk hh hc
  rw [Four.error,← mul_div_assoc,le_div_iff₀ (by positivity)] at h₂
  push_cast at h₂
  have h₃ := pow_le_pow_left₀ (by positivity) hl 4
  unfold coef weight
  rw [div_mul_eq_mul_div,div_mul_eq_mul_div,div_mul_eq_mul_div,le_div_iff₀ (by positivity)]
  apply le_of_mul_le_mul_right _
    (show (0:ℝ) < N * log (depth (order N))^4 by positivity)
  linarith only [mul_le_mul_of_nonneg_right h₁
      (show 0 ≤ (base 8)^4 * log (depth (order N))^4 by positivity),
    mul_le_mul_of_nonneg_right h₃
      (show 0 ≤ (base 8)^4 * log (depth (order N))^4 * ((short N H).card:ℝ)^2 by positivity),
    mul_le_mul_of_nonneg_right h₂ (show 0 ≤ (320:ℝ)^4 * log (depth (order N))^4 by positivity)]
end A239428.Frequency

namespace A239428.Frequency
open OMA.S_oeis_a239428 A239428.Sift
open Triple (order depth large)
open Filter Finset
open Real (log)

theorem optimize {N E G F k : ℕ} (hn : 0 < N) (hk : 1 ≤ k) (he : N ≤ 8*k^2*E)
    (hg : E ≤ G) (hf : G ≤ 2*F)
    (hs : ∀ H : ℕ, H ≤ k → 2*G < H*E →
      (N:ℝ) ≤ coef*F*(H:ℝ)^2 * weight k^4) :
    (N:ℝ)^3 ≤ (32^3+48^2*coef) * (F:ℝ)^3 * (k:ℝ)^4 * weight k^4 := by
  have hp : 0 < E := by
    by_contra! h
    rw [Nat.eq_zero_of_le_zero h,mul_zero] at he
    omega
  have hw := weight_ge k
  have hc := coef_pos
  let H := 2*G/E+1
  rcases le_or_gt H k with hh|hh
  · have ha : 2*G < H*E := by
      unfold H
      rw [mul_comm _ E]
      exact Nat.lt_mul_div_succ _ hp
    have hl : H*E ≤ 3*G := by
      unfold H
      rw [add_mul,mul_comm (2*G/E),one_mul]
      have ht := Nat.mul_div_le (2*G) E
      omega
    have hx : H*N ≤ 48*F*k^2 := by
      linarith only [Nat.mul_le_mul_left H he,Nat.mul_le_mul_right (k^2) hl,
        Nat.mul_le_mul_right (k^2) hf]
    have hu : (H:ℝ)*N ≤ 48*F*(k:ℝ)^2 := by exact_mod_cast hx
    have ht := pow_le_pow_left₀ (by positivity) hu 2
    linarith only [mul_le_mul_of_nonneg_right (hs H hh ha) (sq_nonneg (N:ℝ)),
      mul_le_mul_of_nonneg_left ht (show 0 ≤ coef*F*weight k^4 by positivity),
      show 0 ≤ (F:ℝ)^3*(k:ℝ)^4*weight k^4 by positivity]
  · have hs : k*E ≤ 2*G := (Nat.le_div_iff_mul_le hp).mp (by unfold H at hh;omega)
    have ht : N ≤ 32*F*k := by
      linarith only [he,Nat.mul_le_mul_right k hs,Nat.mul_le_mul_right k hf]
    have hu : (N:ℝ) ≤ 32*F*(k:ℝ) := by exact_mod_cast ht
    have hm : (1:ℝ) ≤ k := by exact_mod_cast hk
    have hw' := one_le_pow₀ hw (n := 4)
    have hx := pow_le_pow_right₀ hm (by decide : 3 ≤ 4)
    linarith only [pow_le_pow_left₀ (by positivity) hu 3,
      mul_le_mul_of_nonneg_left hx (show 0 ≤ (F:ℝ)^3 by positivity),
      mul_le_mul_of_nonneg_left hw' (show 0 ≤ (F:ℝ)^3*(k:ℝ)^4 by positivity),
      show 0 ≤ coef*(F:ℝ)^3*(k:ℝ)^4*weight k^4 by positivity]

theorem frequency :
    ∀ᶠ N : ℕ in atTop, (N:ℝ)^3 ≤
      (32^3+48^2*coef) * ((targets N).card:ℝ)^3 * (order N:ℝ)^4 * weight (order N)^4 := by
  filter_upwards [enough,Triple.order_tends.eventually (eventually_ge_atTop 1600),
    eventually_gt_atTop 0] with N he hk hn
  apply optimize hn (by omega) he (card_le_card (enters_sub N)) (population_le hn he)
  intro H hh ha
  have hs := short_count hn (hh.trans (Nat.log_le_self _ _)) ha
  apply squeeze hk hh
  linarith only [he,Nat.mul_le_mul_left ((order N)^2) hs]
end A239428.Frequency

namespace A239428.Ramp
open OMA.S_oeis_a239428
open Finset
open scoped Classical

def endsAt (x : ℕ) := (intervalCount x).Prime ∧ ¬(intervalCount (x+1)).Prime
def deep (h x : ℕ) := ∀ i ≤ h, (intervalCount (x-i)).Prime
noncomputable def ends (m : ℕ) :=
  (ordered m).filter fun x => endsAt x ∧ endsAt (m-x)
noncomputable def thin (m h : ℕ) :=
  (ends m).filter fun x => ¬ deep h x ∨ ¬ deep h (m-x)
noncomputable def thick (m h : ℕ) :=
  (ends m).filter fun x => deep h x ∧ deep h (m-x)

theorem ends_cover (m : ℕ) : (ordered m).card ≤ (ends m).card + 2*(ordered (m+1)).card := by
  let R := Triple.reflectAt m (ordered (m+1))
  have hs : ordered m ⊆ ends m ∪ ordered (m+1) ∪ R := by
    intro x hx
    obtain ⟨h₁,h₂⟩ := mem_ordered.mp hx
    have ht := pos_of_good h₂
    by_cases he : (intervalCount (x+1)).Prime
    · apply mem_union_right
      exact mem_image.mpr ⟨m-x,mem_ordered.mpr ⟨h₂,by rwa [show m+1-(m-x)=x+1 by omega]⟩,
        by omega⟩
    apply mem_union_left
    by_cases hh : (intervalCount (m-x+1)).Prime
    · exact mem_union_right _ (mem_ordered.mpr ⟨h₁,by rwa [show m+1-x=m-x+1 by omega]⟩)
    exact mem_union_left _ (mem_filter.mpr ⟨hx,⟨h₁,he⟩,h₂,hh⟩)
  have h₁ := card_le_card hs
  have h₂ := card_union_le (ends m) (ordered (m+1))
  have h₃ := card_union_le (ends m ∪ ordered (m+1)) R
  have hr : R.card ≤ (ordered (m+1)).card := card_image_le
  omega

theorem deep_gt {x h : ℕ} (hx : deep h x) : h < x := by
  have := pos_of_good (hx h le_rfl)
  omega

theorem spacing {x y h : ℕ} (hx : endsAt x) (hy : deep h y) (hl : x < y) :
    x+h < y := by
  by_contra! he
  have hh := hy (y-(x+1)) (by omega)
  rw [show y-(y-(x+1))=x+1 by omega] at hh
  exact hx.2 hh

theorem many_prior {m h d : ℕ} (hd : d ≤ h) :
    (thick m h).card * (d+1) ≤ (ordered (m-d)).card := by
  let f := fun z : ℕ × ℕ => z.1-z.2
  have hs : Set.MapsTo f ↑(thick m h ×ˢ range (d+1)) ↑(ordered (m-d)) := by
    rintro ⟨x,i⟩ hx
    obtain ⟨hx,hi⟩ := mem_product.mp hx
    obtain ⟨_,h₁,h₂⟩ := mem_filter.mp hx
    have hl := mem_range.mp hi
    have hu := deep_gt h₁
    have hv := deep_gt h₂
    change x-i ∈ ordered (m-d)
    apply mem_ordered.mpr
    exact ⟨h₁ i (by omega),by rw [show m-d-(x-i)=m-x-(d-i) by omega];exact h₂ _ (by omega)⟩
  have hinj : Set.InjOn f ↑(thick m h ×ˢ range (d+1)) := by
    rintro ⟨x,i⟩ hx ⟨y,j⟩ hy he
    obtain ⟨hx,hi⟩ := mem_product.mp hx
    obtain ⟨hy,hj⟩ := mem_product.mp hy
    obtain ⟨hx,h₁,_⟩ := mem_filter.mp hx
    obtain ⟨hy,h₂,_⟩ := mem_filter.mp hy
    have hl := mem_range.mp hi
    have hu := mem_range.mp hj
    have hv := deep_gt h₁
    change x-i = y-j at he
    rcases lt_trichotomy x y with hlt|hlt|hlt
    · have := spacing (mem_filter.mp hx).2.1 h₂ hlt
      omega
    · exact Prod.ext hlt (show i=j by omega)
    · have := spacing (mem_filter.mp hy).2.1 h₁ hlt
      omega
  have ht := card_le_card_of_injOn f hs hinj
  rwa [card_product,card_range] at ht

theorem ramp (m : ℕ) {h d : ℕ} (hd : d ≤ h) :
    (d+1)*(ordered m).card ≤ (ordered (m-d)).card +
      (d+1)*(2*(ordered (m+1)).card + (thin m h).card) := by
  have hs : ends m ⊆ thick m h ∪ thin m h := by
    intro x hx
    simp only [mem_union,thick,thin,mem_filter]
    tauto
  have hh := (card_le_card hs).trans (card_union_le ..)
  have ht := ends_cover m
  have hc : (ordered m).card ≤ (thick m h).card + (2*(ordered (m+1)).card + (thin m h).card) :=
    by omega
  linarith only [Nat.mul_le_mul_left (d+1) hc,many_prior (m := m) hd]
end A239428.Ramp

namespace A239428.Ramp
open OMA.S_oeis_a239428 A239428.Sift
open Finset
open scoped Classical

theorem criterion (h : ∀ m ≥ 1000001, ∃ d : ℕ,
    (ordered (m-d)).card + (d+1)*(4 + (thin m d).card) < (d+1)*(ordered m).card) :
    (∀ n : ℕ, 9 < n → 0 < a n) ∧
    (∀ n : ℕ, 1 ≤ n → (a n = 1 ↔ n ∈ ([8, 10, 11, 26, 33, 50, 52] : List ℕ))) := by
  apply reduction.mpr
  intro n hn
  rcases le_or_gt n 1000001 with hi|hi
  · exact Seg.through_million hn hi
  obtain ⟨d,hd⟩ := h (n-1) (by omega)
  by_contra! ha
  have hr := ramp (n-1) (le_refl d)
  rw [Nat.sub_add_cancel (by omega)] at hr
  exact hd.not_ge (hr.trans (Nat.add_le_add_left
    (Nat.mul_le_mul_left _ (by have := ordered_small ha;omega)) _))

abbrev Index := ℕ × Bool × Bool × Bool
def indices (h : ℕ) : Finset Index :=
  range h ×ˢ (univ : Finset (Bool × Bool × Bool))
def piece (Y m : ℕ) (i : Index) :=
  let (a,p,q,r) := i
  (Triple.candidates Y (m-a+1) (a+1) p q r).image (·+a)
def candidates (Y m h : ℕ) := (indices h).biUnion (piece Y m)

theorem candidates_bound {K Y X h m : ℕ} (s : Triple.Settings K Y X h)
    (hm : h ≤ m) (hx : m+1 < X) :
    ((candidates Y m h).card:ℝ) ≤ 8*(h:ℝ) * Triple.error K Y X := by
  have hh : ∀ i ∈ indices h, ((piece Y m i).card:ℝ) ≤ Triple.error K Y X := by
    rintro ⟨a,p,q,r⟩ hi
    simp only [indices,mem_product,mem_range] at hi
    have ht := Triple.candidate_bound (t := m-a+1) (j := a+1)
      s (by omega) (by omega) (by omega) (by omega) (by omega) p q r
    exact le_trans (Nat.cast_le.mpr card_image_le) ht
  have hc : (indices h).card = 8*h := by simp [indices];ring
  calc
    _ ≤ ((∑ i ∈ indices h, (piece Y m i).card : ℕ):ℝ) := by exact_mod_cast card_biUnion_le
    _ ≤ _ := by
      rw [Nat.cast_sum]
      have ht := sum_le_card_nsmul (indices h) _ _ hh
      rw [nsmul_eq_mul,hc,Nat.cast_mul,Nat.cast_ofNat] at ht
      exact ht

theorem end_gate {x : ℕ} (hx : endsAt x) : ∃ p, gateAt 0 p (x+1) := by
  have he : Edge.fall (x+1) := by simpa [Edge.fall,endsAt] using hx
  rcases event_choice ((Edge.reversal _).mpr (Or.inr he)) with hp | hp
  · exact ⟨false,hp⟩
  · exact ⟨true,hp⟩

theorem candidate_of_thin {x Y m h : ℕ} (hx : x ∈ ends m) (ht : ¬deep h x)
    (hl : Y+h < x) (hu : Y < m-x) : x ∈ candidates Y m h := by
  obtain ⟨_,h₁,h₂⟩ := mem_filter.mp hx
  unfold deep at ht
  push Not at ht
  obtain ⟨i,hi,hf⟩ := ht
  obtain ⟨u,hu₁,hu₂,p,hp⟩ := Triple.transition (by omega : x-i ≤ x)
    (fun he => hf (he.mpr h₁.1))
  obtain ⟨q,hq⟩ := end_gate h₁
  obtain ⟨r,hr⟩ := end_gate h₂
  let a := x-u
  have ha : a < h := by unfold a;omega
  have ht : m-a+1-u=m-x+1 := by unfold a;omega
  have hj : u+(a+1)=x+1 := by unfold a;omega
  refine mem_biUnion.mpr ⟨(a,p,q,r),by simp [indices,ha],?_⟩
  apply mem_image.mpr
  refine ⟨u,?_,by unfold a;omega⟩
  refine mem_filter.mpr ⟨mem_filter.mpr ⟨mem_range.mpr ?_,?_,?_,hp,?_⟩,?_⟩
  · omega
  · omega
  · omega
  · rwa [ht]
  · change gateAt 0 q (u+(a+1))
    rwa [hj]

theorem thin_count (m h Y : ℕ) :
    (thin m h).card ≤ 2*(Y+h+1) + 2*(candidates Y m h).card := by
  let B := range (Y+h+1) ∪ candidates Y m h
  let R := Triple.reflectAt m B
  have hs : thin m h ⊆ B ∪ R := by
    intro x hx
    obtain ⟨hx,ht⟩ := mem_filter.mp hx
    have hg := (mem_filter.mp hx).2
    have he := pos_of_good hg.2.1
    by_cases hl : x ≤ Y+h
    · exact mem_union_left _ (mem_union_left _ (mem_range.mpr (by omega)))
    by_cases hu : m-x ≤ Y+h
    · exact mem_union_right _ (mem_image.mpr
        ⟨m-x,mem_union_left _ (mem_range.mpr (by omega)),by omega⟩)
    rcases ht with h|h
    · exact mem_union_left _ (mem_union_right _ (candidate_of_thin hx h (by omega) (by omega)))
    have hy : m-x ∈ ends m := mem_filter.mpr ⟨swap (mem_filter.mp hx).1,hg.2,
      by rw [show m-(m-x)=x by omega]; exact hg.1⟩
    exact mem_union_right _ (mem_image.mpr ⟨m-x,mem_union_right _
      (candidate_of_thin hy h (by omega) (by omega)),by omega⟩)
  have hl : B.card ≤ Y+h+1+(candidates Y m h).card :=
    (card_union_le ..).trans (Nat.add_le_add_right (card_range _).le _)
  have hr : R.card ≤ B.card := card_image_le
  have ht := (card_le_card hs).trans (card_union_le ..)
  omega
end A239428.Ramp

namespace A239428.Ramp
open OMA.S_oeis_a239428 A239428.Sift
open Triple (order depth large order_tends depth_log base base_pos error count)
open Filter Finset
open Real (log)

theorem radius {k h : ℕ} (hh : h^4 ≤ k^3) : h ≤ k := by
  rcases Nat.eq_zero_or_pos k with he|he
  · subst k
    simpa using hh
  apply le_of_pow_le_pow_left₀ (by decide : 4 ≠ 0) (by omega)
  exact hh.trans (Nat.pow_le_pow_right he (by decide))

theorem coeff_small {B : ℝ} (hb : 0 < B) :
    ∀ᶠ k : ℕ in atTop, ∀ h : ℕ, h^4 ≤ k^3 →
      B * (h:ℝ) * (1+10*log (large k))^3 ≤ k := by
  filter_upwards [Triple.log_coeff (pow_pos hb 4)] with k hk
  intro h hh
  have hh' : (h:ℝ)^4 ≤ (k:ℝ)^3 := by exact_mod_cast hh
  apply le_of_pow_le_pow_left₀ (by decide : 4 ≠ 0) (by positivity)
  have ht := mul_le_mul hk hh' (by positivity) (by positivity : (0:ℝ) ≤ k)
  linarith only [ht]

theorem sieve_error {A : ℝ} (ha : 0 < A) :
    ∀ᶠ n : ℕ in atTop, ∀ h : ℕ, h^4 ≤ (order n)^3 →
      A * (order n:ℝ)^2 * (8*(h:ℝ) *
        error (large (order n)) (depth (order n)) (4*n)) ≤ n := by
  have hb := base_pos 8
  let B := A*8*2048*4*320^3 / (base 8)^3
  have hB : 0 < B := by unfold B;positivity
  filter_upwards [order_tends.eventually (eventually_ge_atTop 1600),
    order_tends.eventually (coeff_small hB)] with n hk he
  intro h hh
  let k := order n
  have hg : B*h*(1+10*log (large k))^3 ≤ (k:ℝ) := he h hh
  unfold B at hg
  rw [div_mul_eq_mul_div,div_mul_eq_mul_div,div_le_iff₀ (by positivity : (0:ℝ) < base 8^3)] at hg
  have hd := depth_log (k := k) hk
  have hk' : 0 < k := by unfold k; omega
  have hl : 0 < log (depth k) :=
    by linarith only [hd,show (0:ℝ) < k by positivity]
  have ht := pow_le_pow_left₀ (by positivity) hd 3
  change A * (k:ℝ)^2 * (8*(h:ℝ) * error (large k) (depth k) (4*n)) ≤ n
  rw [error,← mul_div_assoc,← mul_div_assoc,div_le_iff₀ (by positivity)]
  push_cast
  have h₁ := mul_le_mul_of_nonneg_right hg (show 0 ≤ (k:ℝ)^2 * n by positivity)
  have h₂ := mul_le_mul_of_nonneg_right ht (show 0 ≤ (base 8)^3 * n by positivity)
  linarith only [h₁,h₂]

theorem thin_small {A : ℝ} (ha : 0 < A) :
    ∀ᶠ m : ℕ in atTop, ∀ h : ℕ, h^4 ≤ (order m)^3 →
      A * (order m:ℝ)^2 * (4 + (thin m h).card) ≤ m := by
  filter_upwards [Triple.plain_small (by positivity : 0 < 4*A),
    sieve_error (by positivity : 0 < 4*A),order_tends.eventually (eventually_ge_atTop 1600)]
    with m hp he hk
  intro h hh
  have hd := Triple.deep_enough hk
  unfold large at hd
  have h₀ := radius hh
  have ht : (h:ℝ) ≤ depth (order m) := by exact_mod_cast (show h ≤ depth (order m) by omega)
  have hx := hp 0 (by simp)
  rw [Nat.cast_zero] at hx
  obtain ⟨s,hs⟩ := Four.canonical hk h₀
  have hu := candidates_bound s.toSettings (by omega : h ≤ m) (by omega)
  have hg := Nat.cast_le (α := ℝ) |>.mpr (thin_count m h (depth (order m)))
  push_cast at hg
  have hb : 4+((thin m h).card:ℝ) ≤
      2*(24+2*(depth (order m):ℝ)) + 2*(8*(h:ℝ) *
        error (large (order m)) (depth (order m)) (4*m)) := by
    linarith only [hg,hu,ht]
  linarith only [hx,he h hh,mul_le_mul_of_nonneg_left hb
    (show 0 ≤ A*(order m:ℝ)^2 by positivity)]

theorem before_drop {A : ℝ} (ha : 0 < A) :
    ∀ᶠ m : ℕ in atTop, Four.High A m → a (m+1) ≤ 1 →
      ∀ d : ℕ, d^4 ≤ (order m)^3 →
      ((d:ℝ)+1)*count m < 2*count (m-d) := by
  filter_upwards [thin_small (by positivity : 0 < 2*A)] with m hm
  intro hh he d hd
  have hl : 0 < A*(order m:ℝ)^2 :=
    pos_of_mul_pos_left ((Nat.cast_nonneg _).trans_lt hh) (by unfold count; positivity)
  unfold Four.High at hh
  have hs : 2*(4+((thin m d).card:ℝ)) < count m := by
    apply lt_of_mul_lt_mul_left _ hl.le
    linarith only [hm d hd,hh]
  have hr := ramp m (le_refl d)
  have hc := ordered_small he
  have ht : (d+1)*(ordered m).card ≤ (ordered (m-d)).card +
      (d+1)*(4+(thin m d).card) :=
    hr.trans (Nat.add_le_add_left (Nat.mul_le_mul_left _ (by omega)) _)
  have hv := Nat.cast_le (α := ℝ) |>.mpr ht
  push_cast at hv
  unfold count at *
  linarith only [hv,mul_lt_mul_of_pos_left hs (by positivity : 0 < (d:ℝ)+1)]
end A239428.Ramp

namespace A239428.Wide
open OMA.S_oeis_a239428
open A239428.Ramp (deep deep_gt)
open Finset
open scoped Classical

def endsAt (d x : ℕ) := (intervalCount x).Prime ∧ ¬(intervalCount (x+d)).Prime

noncomputable def ends (m d : ℕ) :=
  (ordered m).filter fun x => endsAt d x ∧ endsAt d (m-x)
noncomputable def thin (m d h : ℕ) :=
  (ends m d).filter fun x => ¬ deep h x ∨ ¬ deep h (m-x)
noncomputable def thick (m d h : ℕ) :=
  (ends m d).filter fun x => deep h x ∧ deep h (m-x)

theorem ends_cover (m d : ℕ) : (ordered m).card ≤ (ends m d).card + 2*(ordered (m+d)).card := by
  let R := Triple.reflectAt m (ordered (m+d))
  have hs : ordered m ⊆ ends m d ∪ ordered (m+d) ∪ R := by
    intro x hx
    obtain ⟨h₁,h₂⟩ := mem_ordered.mp hx
    have ht := pos_of_good h₂
    by_cases he : (intervalCount (x+d)).Prime
    · apply mem_union_right
      exact mem_image.mpr ⟨m-x,mem_ordered.mpr ⟨h₂,by rwa [show m+d-(m-x)=x+d by omega]⟩,
        by omega⟩
    apply mem_union_left
    by_cases hh : (intervalCount (m-x+d)).Prime
    · exact mem_union_right _ (mem_ordered.mpr ⟨h₁,by rwa [show m+d-x=m-x+d by omega]⟩)
    exact mem_union_left _ (mem_filter.mpr ⟨hx,⟨h₁,he⟩,h₂,hh⟩)
  have h₁ := card_le_card hs
  have h₂ := card_union_le (ends m d) (ordered (m+d))
  have h₃ := card_union_le (ends m d ∪ ordered (m+d)) R
  have hr : R.card ≤ (ordered (m+d)).card := card_image_le
  omega

theorem no_collision {x y d r h i j : ℕ} (hd : 0 < d) (hr : r*d ≤ h)
    (hx : endsAt d x) (hx' : deep h x) (hy : deep h y)
    (hi : i ≤ r) (hj : j ≤ r) (he : x-i*d = y-j*d) (hlt : x < y) : False := by
  have h₁ := (Nat.mul_le_mul_right d hi).trans hr
  have h₂ := (Nat.mul_le_mul_right d hj).trans hr
  have hxg := deep_gt hx'
  have hyg := deep_gt hy
  have hg : i < j := by
    by_contra! h
    have := Nat.mul_le_mul_right d h
    omega
  have hh := Nat.mul_le_mul_right d (show i+1 ≤ j by omega)
  rw [add_mul,one_mul] at hh
  have ht := hy (y-(x+d)) (by omega)
  rw [show y-(y-(x+d))=x+d by omega] at ht
  exact hx.2 ht

theorem many_prior {m d h r : ℕ} (hd : 0 < d) (hr : r*d ≤ h) :
    (thick m d h).card * (r+1) ≤ (ordered (m-r*d)).card := by
  let f := fun z : ℕ × ℕ => z.1-z.2*d
  have hs : Set.MapsTo f ↑(thick m d h ×ˢ range (r+1)) ↑(ordered (m-r*d)) := by
    rintro ⟨x,i⟩ hx
    obtain ⟨hx,hi⟩ := mem_product.mp hx
    obtain ⟨_,h₁,h₂⟩ := mem_filter.mp hx
    have hl := mem_range.mp hi
    have hu := deep_gt h₁
    have hv := deep_gt h₂
    have hm := Nat.mul_le_mul_right d (show i ≤ r by omega)
    change x-i*d ∈ ordered (m-r*d)
    apply mem_ordered.mpr
    refine ⟨h₁ (i*d) (by omega),?_⟩
    rw [show m-r*d-(x-i*d)=m-x-(r*d-i*d) by omega]
    exact h₂ _ (by omega)
  have hinj : Set.InjOn f ↑(thick m d h ×ˢ range (r+1)) := by
    rintro ⟨x,i⟩ hx ⟨y,j⟩ hy he
    obtain ⟨hx,hi⟩ := mem_product.mp hx
    obtain ⟨hy,hj⟩ := mem_product.mp hy
    obtain ⟨hx,h₁,_⟩ := mem_filter.mp hx
    obtain ⟨hy,h₂,_⟩ := mem_filter.mp hy
    have hl : i ≤ r := Nat.le_of_lt_succ (mem_range.mp hi)
    have hu : j ≤ r := Nat.le_of_lt_succ (mem_range.mp hj)
    have hv := deep_gt h₁
    change x-i*d = y-j*d at he
    rcases lt_trichotomy x y with hlt|hlt|hlt
    · exact False.elim (no_collision hd hr (mem_filter.mp hx).2.1 h₁ h₂ hl hu he hlt)
    · have hi' := Nat.mul_le_mul_right d hl
      have hj' := Nat.mul_le_mul_right d hu
      exact Prod.ext hlt (Nat.eq_of_mul_eq_mul_right hd (show i*d=j*d by omega))
    · exact False.elim (no_collision hd hr (mem_filter.mp hy).2.1 h₂ h₁ hu hl he.symm hlt)
  have ht := card_le_card_of_injOn f hs hinj
  rwa [card_product,card_range] at ht

theorem ramp (m : ℕ) {h d r : ℕ} (hd : 0 < d) (hr : r*d ≤ h) :
    (r+1)*(ordered m).card ≤ (ordered (m-r*d)).card +
      (r+1)*(2*(ordered (m+d)).card + (thin m d h).card) := by
  have hs : ends m d ⊆ thick m d h ∪ thin m d h := by
    intro x hx
    simp only [mem_union,thick,thin,mem_filter]
    tauto
  have hh := (card_le_card hs).trans (card_union_le ..)
  have ht := ends_cover m d
  have hc : (ordered m).card ≤
      (thick m d h).card + (2*(ordered (m+d)).card + (thin m d h).card) := by omega
  linarith only [Nat.mul_le_mul_left (r+1) hc,many_prior (m := m) hd hr]
end A239428.Wide

namespace A239428.Wide
open OMA.S_oeis_a239428
open A239428.Ramp (deep)
open Finset
open scoped Classical

def indices (d h : ℕ) : Finset Triple.Index :=
  range h ×ˢ range d ×ˢ range d ×ˢ (univ : Finset (Bool × Bool × Bool))
def candidates (Y m d h : ℕ) := (indices d h).biUnion (Triple.piece Y m)

theorem candidates_bound {K Y X h m d : ℕ} (s : Triple.Settings K Y X h)
    (hm : h ≤ m) (hd : d ≤ h) (hx : m+h < X) :
    ((candidates Y m d h).card:ℝ) ≤ 8*(h:ℝ)*d^2 * Triple.error K Y X := by
  have hh : ∀ i ∈ indices d h, ((Triple.piece Y m i).card:ℝ) ≤ Triple.error K Y X := by
    rintro ⟨a,b,c,p,q,r⟩ hi
    simp only [indices,mem_product,mem_range] at hi
    have ht := Triple.candidate_bound (t := m-a+(c+1)) (j := a+(b+1))
      s (by omega) (by omega) (by omega) (by omega) (by omega) p q r
    exact le_trans (Nat.cast_le.mpr card_image_le) ht
  have hc : (indices d h).card = 8*h*d^2 := by simp [indices];ring
  calc
    _ ≤ ((∑ i ∈ indices d h, (Triple.piece Y m i).card : ℕ):ℝ) := by exact_mod_cast card_biUnion_le
    _ ≤ _ := by
      rw [Nat.cast_sum]
      have ht := sum_le_card_nsmul (indices d h) _ _ hh
      rw [nsmul_eq_mul,hc,Nat.cast_mul,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat] at ht
      exact ht

theorem candidate_of_thin {x Y m d h : ℕ} (hx : x ∈ ends m d) (ht : ¬deep h x)
    (hl : Y+h < x) (hu : Y < m-x) : x ∈ candidates Y m d h := by
  obtain ⟨_,⟨h₁,h₂⟩,h₃,h₄⟩ := mem_filter.mp hx
  unfold deep at ht
  push Not at ht
  obtain ⟨i,hi,hf⟩ := ht
  obtain ⟨u,hu₁,hu₂,p,hp⟩ := Triple.transition (by omega : x-i ≤ x)
    (fun he => hf (he.mpr h₁))
  obtain ⟨v,hv₁,hv₂,q,hq⟩ := Triple.transition (by omega : x ≤ x+d) (by tauto)
  obtain ⟨w,hw₁,hw₂,r,hr⟩ := Triple.transition (by omega : m-x ≤ m-x+d) (by tauto)
  let a := x-u
  let b := v-x-1
  let c := w-(m-x)-1
  have ha : a < h := by unfold a;omega
  have hb : b < d := by unfold b;omega
  have hc : c < d := by unfold c;omega
  have ht : m-a+(c+1)-u=w := by unfold a c;omega
  have hj : u+(a+(b+1))=v := by unfold a b;omega
  refine mem_biUnion.mpr ⟨(a,b,c,p,q,r),by simp [indices,ha,hb,hc],?_⟩
  apply mem_image.mpr
  refine ⟨u,?_,by unfold a;omega⟩
  refine mem_filter.mpr ⟨mem_filter.mpr ⟨mem_range.mpr ?_,?_,?_,hp,?_⟩,?_⟩
  · omega
  · omega
  · omega
  · rwa [ht]
  · change Sift.gateAt 0 q (u+(a+(b+1)))
    rwa [hj]

theorem thin_count (m d h Y : ℕ) :
    (thin m d h).card ≤ 2*(Y+h+1) + 2*(candidates Y m d h).card := by
  let B := range (Y+h+1) ∪ candidates Y m d h
  let R := Triple.reflectAt m B
  have hs : thin m d h ⊆ B ∪ R := by
    intro x hx
    obtain ⟨hx,ht⟩ := mem_filter.mp hx
    have hg := (mem_filter.mp hx).2
    have he := pos_of_good hg.2.1
    by_cases hl : x ≤ Y+h
    · exact mem_union_left _ (mem_union_left _ (mem_range.mpr (by omega)))
    by_cases hu : m-x ≤ Y+h
    · exact mem_union_right _ (mem_image.mpr
        ⟨m-x,mem_union_left _ (mem_range.mpr (by omega)),by omega⟩)
    rcases ht with h|h
    · exact mem_union_left _ (mem_union_right _ (candidate_of_thin hx h (by omega) (by omega)))
    have hy : m-x ∈ ends m d := mem_filter.mpr ⟨swap (mem_filter.mp hx).1,hg.2,
      by rw [show m-(m-x)=x by omega]; exact hg.1⟩
    exact mem_union_right _ (mem_image.mpr ⟨m-x,mem_union_right _
      (candidate_of_thin hy h (by omega) (by omega)),by omega⟩)
  have hl : B.card ≤ Y+h+1+(candidates Y m d h).card :=
    (card_union_le ..).trans (Nat.add_le_add_right (card_range _).le _)
  have hr : R.card ≤ B.card := card_image_le
  have ht := (card_le_card hs).trans (card_union_le ..)
  omega
end A239428.Wide

namespace A239428.Wide
open OMA.S_oeis_a239428
open Triple (order depth large order_tends error count)
open Filter Finset

theorem thin_small {A : ℝ} (ha : 0 < A) :
    ∀ᶠ m : ℕ in atTop, ∀ d h : ℕ, 1 ≤ d → d ≤ h → (h*d^2)^4 ≤ (order m)^3 →
      A * (order m:ℝ)^2 * (4 + (thin m d h).card) ≤ m := by
  filter_upwards [Triple.plain_small (by positivity : 0 < 4*A),
    Ramp.sieve_error (by positivity : 0 < 4*A),
    order_tends.eventually (eventually_ge_atTop 1600)] with m hp he hk
  intro d h hd hl hh
  have hd' := Triple.deep_enough hk
  unfold large at hd'
  have hg := Ramp.radius hh
  have h₀ : h ≤ order m :=
    le_trans (Nat.le_mul_of_pos_right h (by positivity : 0 < d^2)) hg
  have ht : (h:ℝ) ≤ depth (order m) := by exact_mod_cast (show h ≤ depth (order m) by omega)
  have hx := hp 0 (by simp)
  rw [Nat.cast_zero] at hx
  obtain ⟨s,hs⟩ := Four.canonical hk h₀
  have hu := candidates_bound s.toSettings (by omega : h ≤ m) hl (by omega)
  have hi := Nat.cast_le (α := ℝ) |>.mpr (thin_count m d h (depth (order m)))
  push_cast at hi
  have hb : 4+((thin m d h).card:ℝ) ≤
      2*(24+2*(depth (order m):ℝ)) + 2*(8*(h:ℝ)*d^2 *
        error (large (order m)) (depth (order m)) (4*m)) := by
    linarith only [hi,hu,ht]
  have he' := he _ hh
  push_cast at he'
  linarith only [hx,he',mul_le_mul_of_nonneg_left hb
    (show 0 ≤ A*(order m:ℝ)^2 by positivity)]

theorem before_drop {A : ℝ} (ha : 0 < A) :
    ∀ᶠ m : ℕ in atTop, Four.High A m → ∀ d r : ℕ, 1 ≤ d → 1 ≤ r →
      (r*d^3)^4 ≤ (order m)^3 → a (m+d) ≤ 1 →
      ((r:ℝ)+1)*count m < 2*count (m-r*d) := by
  filter_upwards [thin_small (by positivity : 0 < 2*A)] with m hm
  intro hh d r hd hr hw he
  have hl : 0 < A*(order m:ℝ)^2 :=
    pos_of_mul_pos_left ((Nat.cast_nonneg _).trans_lt hh) (by unfold count; positivity)
  unfold Four.High at hh
  have hs : 2*(4+((thin m d (r*d)).card:ℝ)) < count m := by
    apply lt_of_mul_lt_mul_left _ hl.le
    have hv := hm d (r*d) hd (Nat.le_mul_of_pos_left _ hr)
      (by rwa [show r*d*d^2=r*d^3 by ring])
    linarith only [hv,hh]
  have hv := ramp m hd (le_refl (r*d))
  have hc := ordered_small he
  have ht : (r+1)*(ordered m).card ≤ (ordered (m-r*d)).card +
      (r+1)*(4+(thin m d (r*d)).card) :=
    hv.trans (Nat.add_le_add_left (Nat.mul_le_mul_left _ (by omega)) _)
  have hg := Nat.cast_le (α := ℝ) |>.mpr ht
  push_cast at hg
  unfold count at *
  linarith only [hg,mul_lt_mul_of_pos_left hs (by positivity : 0 < (r:ℝ)+1)]
end A239428.Wide

namespace A239428.Wide
open OMA.S_oeis_a239428
open Triple (order order_tends count)
open Filter Finset

theorem choose_r {L k d : ℕ} (hl : 0 < L) (hk : 1 ≤ k) (hb : L^8 ≤ k)
    (hd : d^16 ≤ k) :
    ∃ r : ℕ, 1 ≤ r ∧ L*k < (r+1)^2 ∧ (r*d^3)^4 ≤ k^3 := by
  let r := Nat.sqrt (L*k)
  have hr : 1 ≤ r := Nat.le_sqrt.mpr (by rw [one_mul]; exact Nat.mul_pos hl hk)
  refine ⟨r,hr,Nat.lt_succ_sqrt' (L*k),?_⟩
  have hx : L^2*d^12 ≤ k := by
    apply (Nat.pow_le_pow_iff_left (by decide : 4 ≠ 0)).mp
    calc
      _ = L^8*(d^16)^3 := by ring
      _ ≤ k*k^3 := Nat.mul_le_mul hb (Nat.pow_le_pow_left hd 3)
      _ = k^4 := by ring
  have h := Nat.sqrt_le' (L*k)
  change r^2 ≤ L*k at h
  calc
    _ = (r^2)^2*d^12 := by ring
    _ ≤ (L*k)^2*d^12 := Nat.mul_le_mul_right _ (Nat.pow_le_pow_left h 2)
    _ = k^2*(L^2*d^12) := by ring
    _ ≤ k^2*k := Nat.mul_le_mul_left _ hx
    _ = k^3 := by ring

theorem half_order {m t : ℕ} (hk : 1600 ≤ order m) (ht : m ≤ 2*t) :
    order m ≤ 2*order t := by
  have := Nat.log_le_self 2 m
  change order m ≤ m at this
  have hh := Nat.log_mono_right (b := 2) ht
  rw [mul_comm 2 t,Nat.log_mul_base (by decide) (by omega)] at hh
  change order m ≤ order t + 1 at hh
  omega

def Peak (B : ℝ) (t : ℕ) := B * (t:ℝ)^2 < count t ^ 2 * (order t:ℝ)^3

theorem peak_of_growth {A B : ℝ} {L m r t : ℕ} (ha : 0 < A) (hb : 0 < B)
    (hL : 32*A^2*B < L) (hm : Four.High A m) (hk : 1600 ≤ order m)
    (hl : L*order m < (r+1)^2) (ht : m ≤ 2*t) (ht' : t ≤ m)
    (hg : ((r:ℝ)+1)*count m < 2*count t) : Peak B t := by
  have h₀ : (0:ℝ) < order m := by exact_mod_cast (by omega : 0 < order m)
  have ho : order m ≤ m := Nat.log_le_self _ _
  have h₁ : (0:ℝ) < m := by exact_mod_cast (by omega : 0 < m)
  have h₂ : (order m:ℝ) ≤ 2*order t := by exact_mod_cast half_order hk ht
  have h₃ : (L:ℝ)*order m < ((r:ℝ)+1)^2 := by exact_mod_cast hl
  have h₄ : (t:ℝ) ≤ m := by exact_mod_cast ht'
  have hv : 32*A^2*B*order m < ((r:ℝ)+1)^2 :=
    lt_trans (mul_lt_mul_of_pos_right hL h₀) h₃
  have h₅ : 32*A^2*B*order m*(t:ℝ)^2 <
      ((r:ℝ)+1)^2*(A*(order m:ℝ)^2*count m)^2 :=
    lt_of_le_of_lt (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (by positivity) h₄ 2) (by positivity))
      (lt_of_lt_of_le (mul_lt_mul_of_pos_right hv (by positivity : 0 < (m:ℝ)^2))
        (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ h₁.le (le_of_lt hm) 2) (by positivity)))
  have hc : 0 ≤ count m := Nat.cast_nonneg _
  have hx := pow_le_pow_left₀ (by positivity) hg.le 2
  have hy := pow_le_pow_left₀ h₀.le h₂ 3
  unfold Peak
  apply lt_of_mul_lt_mul_left _ (show 0 ≤ 32*A^2*(order m:ℝ) by positivity)
  linarith only [h₅,mul_le_mul_of_nonneg_right hx
    (show 0 ≤ A^2*(order m:ℝ)^4 by positivity),mul_le_mul_of_nonneg_right hy
    (show 0 ≤ A^2*(order m:ℝ)*(count t)^2 by positivity)]
end A239428.Wide

namespace A239428.Wide
open OMA.S_oeis_a239428
open Triple (order order_tends count)
open Filter Finset

theorem near_or_peak {A B : ℝ} (ha : 0 < A) (hb : 0 < B) :
    ∀ᶠ m : ℕ in atTop, Four.High A m →
      ∀ d : ℕ, 0 < d → d^16 ≤ order m → a (m+d) ≤ 1 →
        ∃ t, t ≤ m ∧ m ≤ t+order m ∧ m ≤ 2*t ∧ Peak B t := by
  obtain ⟨L,hL⟩ := exists_nat_gt (32*A^2*B)
  have hl : 0 < L := by exact_mod_cast (lt_trans (by positivity) hL : (0:ℝ) < L)
  filter_upwards [before_drop ha,order_tends.eventually (eventually_ge_atTop 1600),
    order_tends.eventually (eventually_ge_atTop (L^8))] with m hv hk hh
  intro hm d hd he hc
  obtain ⟨r,hr,h₁,h₂⟩ := choose_r hl (by omega) hh he
  have h₃ := hv hm d r hd hr h₂ hc
  have h₄ := Ramp.radius h₂
  have h₅ : r*d ≤ order m := (Nat.mul_le_mul_left r
    (Nat.le_self_pow (by decide : 3 ≠ 0) d)).trans h₄
  have h₆ := (Four.canonical (h := order m) hk le_rfl).2
  exact ⟨m-r*d,by omega,by omega,by omega,peak_of_growth ha hb hL hm hk h₁
    (by omega) (by omega) h₃⟩

theorem sparse_or_peak {A B : ℝ} (ha : 0 < A) (hb : 0 < B) :
    ∀ᶠ n : ℕ in atTop, a n ≤ 1 →
      (∀ d : ℕ, 1 ≤ d → d^16 ≤ order (n-d) → ¬Four.High A (n-d)) ∨
        ∃ t, t ≤ n ∧ n ≤ t+2*order n ∧ n ≤ 4*t ∧ Peak B t := by
  obtain ⟨M,hM⟩ := eventually_atTop.mp (near_or_peak ha hb)
  filter_upwards [eventually_ge_atTop (2*M),eventually_gt_atTop 0] with n hn hn'
  intro hc
  by_cases h : ∀ d : ℕ, 1 ≤ d → d^16 ≤ order (n-d) → ¬Four.High A (n-d)
  · exact Or.inl h
  push Not at h
  obtain ⟨d,hd,he,hf⟩ := h
  have h₀ := (Nat.le_self_pow (by decide : 16 ≠ 0) d).trans he
  have h₁ : order (n-d) ≤ n-d := Nat.log_le_self _ _
  have h₂ : order (n-d) ≤ order n := Nat.log_mono_right (by omega)
  obtain ⟨t,ht,hu,hv,hp⟩ := hM (n-d) (by omega) hf d hd he
    (by rwa [Nat.sub_add_cancel (by omega)])
  exact Or.inr ⟨t,by omega,by omega,by omega,hp⟩

theorem eventually_good {A B : ℝ} (ha : 0 < A) (hb : 0 < B)
    (hs : ∀ᶠ n : ℕ in atTop, ∃ d : ℕ, 1 ≤ d ∧ d^16 ≤ order (n-d) ∧ Four.High A (n-d))
    (hu : ∀ᶠ t : ℕ in atTop, count t ^ 2 * (order t:ℝ)^3 ≤ B * (t:ℝ)^2) :
    ∀ᶠ n : ℕ in atTop, 1 < a n := by
  obtain ⟨M,hM⟩ := eventually_atTop.mp hu
  filter_upwards [hs,sparse_or_peak ha hb,eventually_ge_atTop (4*M)] with n hs hd hn
  by_contra! hc
  obtain ⟨d,h₁,h₂,h₃⟩ := hs
  rcases hd hc with h|⟨t,_,_,ht,hp⟩
  · exact h d h₁ h₂ h₃
  · exact (hM t (by omega)).not_gt hp
end A239428.Wide

namespace A239428.Translates
open Finset

def retain (T : Finset ℕ) (R : ℕ → Finset ℕ) (x : ℕ) := T.filter (fun t => x ∈ R t)

theorem incident (D T : Finset ℕ) (R : ℕ → Finset ℕ) :
    ∑ x ∈ D, (retain T R x).card = ∑ t ∈ T, (R t ∩ D).card := by
  simp only [retain,card_eq_sum_ones,sum_filter]
  rw [sum_comm]
  apply sum_congr rfl
  intro t _
  rw [← sum_filter,filter_mem_eq_inter,inter_comm]

theorem select_one {T U E : Finset ℕ} {s F : ℕ} {R : ℕ → Finset ℕ}
    (hh : ∀ t ∈ T, R t ⊆ E ∧ E.card^2 ≤ 4*F*(R t).card ∧ 2*s ≤ (R t).card)
    (hu : U.card < s) (hs : s ≤ E.card) (he : 0 < E.card) :
    ∃ x ∈ E \ U, E.card*T.card ≤ 8*F*(retain T R x).card := by
  let D := E \ U
  have hd : D.Nonempty := by
    apply card_pos.mp
    have := le_card_sdiff U E
    unfold D
    omega
  have h₁ (t) (ht : t ∈ T) : E.card^2 ≤ 8*F*(R t ∩ D).card := by
    obtain ⟨hr,hh,hh'⟩ := hh t ht
    have h₂ : R t \ U ⊆ R t ∩ D := by
      intro i hi
      obtain ⟨hi,h'⟩ := mem_sdiff.mp hi
      exact mem_inter.mpr ⟨hi,mem_sdiff.mpr ⟨hr hi,h'⟩⟩
    have h₃ := (le_card_sdiff U (R t)).trans (card_le_card h₂)
    have h₄ : (R t).card ≤ 2*(R t ∩ D).card := by omega
    linarith only [hh,Nat.mul_le_mul_left F h₄]
  obtain ⟨x,hx,hm⟩ := exists_max_image D (fun i => (retain T R i).card) hd
  have ht := sum_le_sum h₁
  rw [sum_const,smul_eq_mul,← mul_sum,← incident] at ht
  have hv := sum_le_card_nsmul D _ _ hm
  rw [smul_eq_mul] at hv
  have ha := hv.trans (Nat.mul_le_mul_right _ (show D.card ≤ E.card from card_le_card sdiff_subset))
  refine ⟨x,hx,Nat.le_of_mul_le_mul_left ?_ he⟩
  linarith only [ht,Nat.mul_le_mul_left (8*F) ha]

theorem common {T E : Finset ℕ} {s F : ℕ} {R : ℕ → Finset ℕ}
    (hh : ∀ t ∈ T, R t ⊆ E ∧ E.card^2 ≤ 4*F*(R t).card ∧ 2*s ≤ (R t).card)
    (hs : s ≤ E.card) (he : 0 < E.card) (j : ℕ) (hj : j ≤ s) :
    ∃ U ⊆ E, U.card = j ∧ ∃ V ⊆ T, (∀ t ∈ V, U ⊆ R t) ∧
      E.card^j*T.card ≤ (8*F)^j * V.card := by
  induction j with
  | zero => exact ⟨∅,empty_subset _,rfl,T,Subset.rfl,fun _ _ => empty_subset _,by simp⟩
  | succ j ih =>
    obtain ⟨U,hu,hc,V,hv,ha,hb⟩ := ih (by omega)
    obtain ⟨x,hx,ht⟩ := select_one (T := V) (R := R) (fun t h => hh t (hv h))
      (by omega : U.card < s) hs he
    obtain ⟨hx,hx'⟩ := mem_sdiff.mp hx
    refine ⟨insert x U,insert_subset hx hu,by rw [card_insert_of_notMem hx',hc],
      retain V R x,(filter_subset ..).trans hv,?_,?_⟩
    · intro t h
      obtain ⟨ht,h'⟩ := mem_filter.mp h
      exact insert_subset h' (ha t ht)
    · rw [pow_succ,pow_succ]
      linarith only [Nat.mul_le_mul_left E.card hb,Nat.mul_le_mul_left ((8*F)^j) ht]
end A239428.Translates

namespace A239428.Translates
open A239428.Frequency A239428.Sift
open Finset

theorem prune {T E : Finset ℕ} {s : ℕ} {R : ℕ → Finset ℕ}
    (hr : ∀ t ∈ T, R t ⊆ E)
    (hm : E.card^2 ≤ 2*∑ t ∈ T, (R t).card)
    (hs : 8*T.card*s ≤ E.card^2) (he : 0 < E.card) :
    ∃ V ⊆ T, E.card ≤ 4*V.card ∧
      ∀ t ∈ V, R t ⊆ E ∧ E.card^2 ≤ 4*T.card*(R t).card ∧ 2*s ≤ (R t).card := by
  let V := T.filter fun t => E.card^2 ≤ 4*T.card*(R t).card
  have h₀ : 0 < T.card := by
    by_contra! h
    rw [card_eq_zero.mp (Nat.eq_zero_of_le_zero h),sum_empty,mul_zero] at hm
    exact (by positivity : 0 < E.card^2).not_ge hm
  have hh (t) (ht : t ∈ T) :
      4*T.card*(R t).card ≤ (if E.card^2 ≤ 4*T.card*(R t).card then
        4*T.card*E.card else 0) + E.card^2 := by
    split
    · exact le_add_right (Nat.mul_le_mul_left _ (card_le_card (hr _ ht)))
    · omega
  have hg := sum_le_sum hh
  rw [← mul_sum,sum_add_distrib,← sum_filter,sum_const,sum_const,smul_eq_mul,smul_eq_mul] at hg
  change _ ≤ V.card*(4*T.card*E.card)+T.card*E.card^2 at hg
  refine ⟨V,filter_subset ..,?_,?_⟩
  · apply Nat.le_of_mul_le_mul_left _ (show 0 < T.card*E.card by positivity)
    linarith only [hg,Nat.mul_le_mul_left (2*T.card) hm]
  intro t ht
  obtain ⟨ht,hc⟩ := mem_filter.mp ht
  refine ⟨hr t ht,hc,?_⟩
  apply Nat.le_of_mul_le_mul_left _ (show 0 < 4*T.card by positivity)
  linarith only [hs,hc]

theorem select {T E : Finset ℕ} {s : ℕ} {R : ℕ → Finset ℕ}
    (hr : ∀ t ∈ T, R t ⊆ E)
    (hm : E.card^2 ≤ 2*∑ t ∈ T, (R t).card)
    (hs : 8*T.card*s ≤ E.card^2) (he : 0 < E.card) :
    ∃ U ⊆ E, U.card = s ∧ ∃ V ⊆ T, (∀ t ∈ V, U ⊆ R t) ∧
      E.card^(s+1) ≤ 4*(8*T.card)^s * V.card := by
  obtain ⟨L,hl,hc,hh⟩ := prune hr hm hs he
  have hs' : s ≤ E.card := by
    obtain ⟨t,ht⟩ := card_pos.mp (by omega : 0 < L.card)
    obtain ⟨h,_,h'⟩ := hh t ht
    have := card_le_card h
    omega
  obtain ⟨U,hu,h₀,V,hv,ha,hb⟩ := common hh hs' he s le_rfl
  refine ⟨U,hu,h₀,V,hv.trans hl,ha,?_⟩
  rw [pow_succ]
  linarith only [hb,Nat.mul_le_mul_left (E.card^s) hc]

theorem fiber_image (E : Finset ℕ) (t : ℕ) :
    ((fiber E t).image Prod.fst).card = (fiber E t).card := by
  apply Finset.card_image_of_injOn
  rintro ⟨x,y⟩ hx ⟨u,v⟩ hu he
  have h₁ : x+y=t := (mem_filter.mp hx).2
  have h₂ : u+v=t := (mem_filter.mp hu).2
  change x=u at he
  exact Prod.ext he (by dsimp;omega)

theorem entrances {N s : ℕ} (hn : 0 < N)
    (hc : N ≤ 8*(Triple.order N)^2*(enters N).card)
    (hs : 8*(targets N).card*s ≤ (enters N).card^2) :
    ∃ U ⊆ enters N, U.card = s ∧ ∃ V ⊆ targets N,
      (∀ t ∈ V, ∀ x ∈ U, t-x ∈ enters N) ∧
      (enters N).card^(s+1) ≤ 4*(8*(targets N).card)^s * V.card := by
  let E := enters N
  let R := fun t => (fiber E t).image Prod.fst
  have hr (t) (_ : t ∈ targets N) : R t ⊆ E := by
    intro x hx
    obtain ⟨z,hz,rfl⟩ := mem_image.mp hx
    exact (mem_product.mp (mem_filter.mp hz).1).1
  have hm : E.card^2 ≤ 2*∑ t ∈ targets N, (R t).card := by
    simp only [R,fiber_image]
    exact many_pairs hn (enters_sub _) (by linarith only [hc,hn])
  have he : 0 < E.card := by
    by_contra! h
    change (enters N).card ≤ 0 at h
    rw [Nat.eq_zero_of_le_zero h,mul_zero] at hc
    omega
  obtain ⟨U,hu,h₀,V,hv,ha,hb⟩ := select hr hm hs he
  refine ⟨U,hu,h₀,V,hv,?_,hb⟩
  intro t ht x hx
  obtain ⟨⟨u,v⟩,hz,he⟩ := mem_image.mp (ha t ht hx)
  have h₁ : u+v=t := (mem_filter.mp hz).2
  change u=x at he
  rw [show t-x=v by omega]
  exact (mem_product.mp (mem_filter.mp hz).1).2
end A239428.Translates

namespace A239428.Translates
open A239428.Sift
open Triple (unitFactor base unit_pos base_pos)
open Finset
open Real (log)

noncomputable def v (s p : ℕ) := (s:ℝ)/((p:ℝ)-s)

theorem v_bounds {s p : ℕ} (hs : 1 ≤ s) (hp : 2*s < p) :
    0 < v s p ∧ v s p ≤ 1 := by
  have h : 2*(s:ℝ) < p := by exact_mod_cast hp
  have h' : (0:ℝ) < s := by exact_mod_cast hs
  unfold v
  exact ⟨div_pos h' (by linarith),
    (div_le_one (by linarith : (0:ℝ) < p-s)).mpr (by linarith)⟩

theorem bernoulli {s p : ℕ} (hp : 2*s < p) :
    1 ≤ (1+v s p) * unitFactor p ^ s := by
  have h : 2*(s:ℝ) < p := by exact_mod_cast hp
  have hp' : (1:ℝ) ≤ p := by exact_mod_cast (show 1 ≤ p by omega)
  have h₀ : (0:ℝ) < p-s := by linarith
  have hu := inv_le_one_of_one_le₀ hp'
  have hh : 1-(s:ℝ)/p ≤ unitFactor p ^ s := by
    simpa [unitFactor,sub_eq_add_neg,div_eq_mul_inv] using
      one_add_mul_le_pow (show (-2:ℝ) ≤ -(p:ℝ)⁻¹ by linarith) s
  have he : (1+v s p)*(1-(s:ℝ)/p)=1 := by
    unfold v
    have : (0:ℝ)<p := by linarith
    field_simp
    ring
  have hv : 0 ≤ v s p := by unfold v; positivity
  exact he.ge.trans (mul_le_mul_of_nonneg_left hh (by positivity))

theorem euler {K Y s : ℕ} {P : Finset ℕ} (_hk : 8 ≤ K) (hy : K ≤ Y)
    (hs : 1 ≤ s) (hd : 2*s ≤ K) (hP : P ⊆ primes K Y)
    (hc : 1/2 ≤ ∏ p ∈ primes K Y \ P, unitFactor p) :
    (base K * log Y)^s ≤ 2^s * ∏ p ∈ P, (1+v s p) := by
  have hp (p) (h : p ∈ P) : 2*s < p := hd.trans_lt (prime_info.mp (hP h)).2.1
  have h₀ : 0 ≤ ∏ p ∈ P, (1+v s p) := prod_nonneg fun p h =>
    add_nonneg zero_le_one (v_bounds hs (hp p h)).1.le
  have h₁ : 1 ≤ (∏ p ∈ P, (1+v s p)) * (∏ p ∈ P, unitFactor p)^s := by
    rw [← prod_pow,← prod_mul_distrib]
    exact one_le_prod fun p h => bernoulli (hp p h)
  have h₂ := hc
  have h₃ := Triple.base_log Y (by omega)
  have ht : base Y = (∏ p ∈ primes K Y \ P, unitFactor p) *
      (∏ p ∈ P, unitFactor p) * base K := by
    rw [prod_sdiff hP]
    exact (prod_sdiff (Nat.primesLE_mono hy) (f := unitFactor)).symm
  have hu := base_pos K
  have hv : 0 ≤ ∏ p ∈ P, unitFactor p :=
    prod_nonneg fun _ h => (unit_pos (prime_info.mp (hP h)).1).le
  have hl := Real.log_natCast_nonneg Y
  have he : (base K * log Y) * (∏ p ∈ P, unitFactor p) ≤ 2 := by
    rw [ht] at h₃
    linarith only [h₃,mul_le_mul_of_nonneg_right h₂
      (show 0 ≤ (∏ p ∈ P, unitFactor p) * base K * log Y by positivity)]
  have hh := pow_le_pow_left₀ (by positivity) he s
  rw [mul_pow (base K * _)] at hh
  linarith only [mul_le_mul_of_nonneg_left hh h₀,mul_le_mul_of_nonneg_left h₁
    (show 0 ≤ (base K * log Y)^s by positivity)]
end A239428.Translates

namespace A239428.Translates
open A239428.Sift
open Triple (unitFactor base unit_pos base_pos)
open Finset
open Real (log)

theorem keep {K Y s : ℕ} {P : Finset ℕ} (hk : 8 ≤ K) (hy : K ≤ Y)
    (hs : 1 ≤ s) (hd : 2*s ≤ K) (hP : P ⊆ primes K Y) :
    (∏ p ∈ P, (1+v s p)) ≤ 2 * total (v s) P (Y^s) := by
  let F := ∏ p ∈ P, (1+v s p)
  have hp (p) (h : p ∈ P) : 2*s < p := hd.trans_lt (prime_info.mp (hP h)).2.1
  have hF : 0 ≤ F := prod_nonneg fun p h => add_nonneg zero_le_one (v_bounds hs (hp p h)).1.le
  have hl : 0 < log Y := Real.log_pos (by exact_mod_cast (show 1 < Y by omega))
  have hv : 10 * s * log Y * F ≤
      (∑ D ∈ P.powerset, mass (v s) D * log (modulus D)) +
        10 * s * log Y * total (v s) P (Y^s) := by
    have hh : F = ∑ D ∈ P.powerset, mass (v s) D := prod_one_add _
    rw [hh,total,small,sum_filter,mul_sum,mul_sum,← sum_add_distrib]
    apply sum_le_sum
    intro D hD
    have hn : 0 ≤ mass (v s) D := prod_nonneg fun p h =>
      (v_bounds hs (hp p (mem_powerset.mp hD h))).1.le
    split
    · exact le_add_of_nonneg_left (mul_nonneg hn (Real.log_natCast_nonneg _))
    · rename_i h
      have hY : 0 < Y := by omega
      have hb := Real.log_le_log (show 0 < (↑((Y^s)^10 : ℕ):ℝ) by positivity)
        (show (↑((Y^s)^10 : ℕ):ℝ) ≤ modulus D by exact_mod_cast (le_of_not_ge h))
      rw [Nat.cast_pow,Nat.cast_pow,Real.log_pow,Real.log_pow] at hb
      norm_num at hb
      linarith only [mul_le_mul_of_nonneg_left hb hn]
  rw [weighted_sum (v s) P (fun p h => ⟨(v_bounds hs (hp p h)).1,
    by have := (prime_info.mp (hP h)).2.1;omega⟩)] at hv
  have hc : (∑ p ∈ P, (v s p / (1+v s p)) * log p) ≤ 5*s*log Y := by
    calc
      _ = ∑ p ∈ P, s*(log p/p) := by
        apply sum_congr rfl
        intro p h
        have ha : 2*(s:ℝ) < p := by exact_mod_cast hp p h
        have h' : (0:ℝ) < p-s := by linarith
        have hp' : (0:ℝ)<p := by linarith
        unfold v
        field_simp
        ring
      _ ≤ _ := by
        rw [← mul_sum]
        have ht : ∑ p ∈ P, log p/p ≤ 2*log Y :=
          le_trans (sum_le_sum_of_subset_of_nonneg (hP.trans sdiff_subset)
            (fun p _ _ => div_nonneg (Real.log_natCast_nonneg _) (by positivity)))
            (prime_log_bound Y (by omega))
        linarith only [mul_le_mul_of_nonneg_left ht (Nat.cast_nonneg (α := ℝ) s),
          show 0 ≤ (s:ℝ)*log Y by positivity]
  apply le_of_mul_le_mul_left _ (show 0 < (s:ℝ)*log Y by positivity)
  have hh := mul_le_mul_of_nonneg_left hc hF
  unfold F at *
  linarith only [hv,hh]

theorem general_bound {K Y s X : ℕ} {P A : Finset ℕ} (hk : 8 ≤ K) (hy : K ≤ Y)
    (hs : 1 ≤ s) (hd : 2*s ≤ K) (hP : P ⊆ primes K Y)
    (hc : 1/2 ≤ ∏ p ∈ primes K Y \ P, unitFactor p)
    (hx : (Y^s)^40 ≤ X) (hA : A ⊆ range X)
    (ha : ∀ p ∈ P, (support A p).card + s ≤ p) :
    A.card * (base 8 * log Y)^s ≤ 4*X * (8*(1+10*log K))^s := by
  have hp (p) (h : p ∈ P) : 2*s < p := hd.trans_lt (prime_info.mp (hP h)).2.1
  have ht : Tests (v s) P (test (v s) A) := by
    apply admissible_aux (fun _ h => (prime_info.mp (hP h)).1) (fun _ h => v_bounds hs (hp _ h))
    intro p h
    apply cost_aux (v_bounds hs (hp p h)).1 (by have := ha p h;omega)
    have hl : 2*(s:ℝ)<p := by exact_mod_cast hp p h
    have hu : ((support A p).card:ℝ)+s ≤ p := by exact_mod_cast ha p h
    rw [v,div_mul_eq_mul_div,div_le_iff₀ (by linarith : (0:ℝ) < p-s)]
    nlinarith
  have he := sieve_bound ht (Nat.one_le_pow s Y (by omega))
    hx hA (by intro x h p _;exact if_pos (mem_image.mpr ⟨x,h,rfl⟩))
  have hw := euler hk hy hs hd hP hc
  have hm := keep hk hy hs hd hP
  have h₀ := Real.log_natCast_nonneg K
  have h₁ := Real.log_natCast_nonneg Y
  have h₂ := base_pos 8
  calc
    _ ≤ A.card * (4*(1+10*log K) * (base K * log Y))^s := by
      rw [← mul_assoc (4 * _)]
      exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity)
        (mul_le_mul_of_nonneg_right (Triple.base_lower hk) h₁) _) (by positivity)
    _ = (4*(1+10*log K))^s * (A.card * (base K * log Y)^s) := by rw [mul_pow (4*_)]; ring
    _ ≤ (4*(1+10*log K))^s * (2^s * (4*X)) := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      have hh := hw.trans (mul_le_mul_of_nonneg_left hm (by positivity))
      linarith only [mul_le_mul_of_nonneg_left he (show (0:ℝ) ≤ 2^s by positivity),
        mul_le_mul_of_nonneg_left hh (Nat.cast_nonneg (α := ℝ) A.card)]
    _ = _ := by
      rw [← mul_assoc,← mul_pow,show 4*(1+10*log K)*2=8*(1+10*log K) by ring,mul_comm]
end A239428.Translates

namespace A239428.Translates
open A239428.Sift A239428.Frequency
open Triple (base)
open Finset
open Real (log)

def divisors (U : Finset ℕ) :=
  (U ×ˢ U).biUnion (fun z => (z.1-z.2).primeFactors)

theorem divisor_bound {N : ℕ} {U : Finset ℕ} (hn : 1 ≤ N) (hu : U ⊆ enters N) :
    (divisors U).card ≤ U.card^2 * Nat.log 2 (2*N) := by
  have hh (z) (h : z ∈ U ×ˢ U) : (z.1-z.2).primeFactors.card ≤ Nat.log 2 (2*N) := by
    have he := (enter_info hn (hu (mem_product.mp h).1)).2.1
    rcases Nat.eq_zero_or_pos (z.1-z.2) with hz|hz
    · simp [hz]
    exact (primes_card_log hz).trans (Nat.log_mono_right (by omega))
  have ht := sum_le_card_nsmul (U ×ˢ U) _ _ hh
  rw [smul_eq_mul,card_product,← sq] at ht
  exact le_trans card_biUnion_le ht

theorem residue_inj {U : Finset ℕ} {p : ℕ} (hp : p.Prime) (hu : p ∉ divisors U) :
    Set.InjOn (fun i : ℕ => (i+(p+1)/2)%p) ↑U := by
  have aux (x y : ℕ) (hx : x ∈ U) (hy : y ∈ U) (hlt : x < y)
      (he : x ≡ y [MOD p]) : False :=
    hu (mem_biUnion.mpr ⟨(y,x),mem_product.mpr ⟨hy,hx⟩,
      Nat.mem_primeFactors.mpr ⟨hp,(Nat.modEq_iff_dvd' hlt.le).mp he,
        (by dsimp;omega)⟩⟩)
  intro x hx y hy he
  have ht : x ≡ y [MOD p] :=
    Nat.ModEq.add_right_cancel' ((p+1)/2) (show x+(p+1)/2 ≡ y+(p+1)/2 [MOD p] from he)
  rcases lt_trichotomy x y with h|h|h
  · exact (aux _ _ hx hy h ht).elim
  · exact h
  · exact (aux _ _ hy hx h ht.symm).elim

theorem classes {N K Y p : ℕ} {U V : Finset ℕ}
    (hk : 8 ≤ K) (hy : Y ≤ N) (hp : p ∈ primes K Y) (hc : p ∉ divisors U)
    (h : ∀ t ∈ V, ∀ x ∈ U, t-x ∈ enters N) :
    (support V p).card + U.card ≤ p := by
  obtain ⟨hp',hl,hu⟩ := prime_info.mp hp
  let R := U.image (fun i => (i+(p+1)/2)%p)
  have hr : R.card = U.card := Finset.card_image_of_injOn (residue_inj hp' hc)
  have hd : Disjoint (support V p) R := by
    rw [disjoint_left]
    intro a ha he
    obtain ⟨t,ht,rfl⟩ := mem_image.mp ha
    obtain ⟨x,hx,hx'⟩ := mem_image.mp he
    obtain ⟨ht',_,_,hg⟩ := enter_info (by omega) (h t ht x hx)
    have hm : x+(p+1)/2 ≡ x+(t-x) [MOD p] := by
      rw [Nat.add_sub_of_le (by omega)]
      exact hx'
    have hn := (Nat.ModEq.add_left_cancel' _ hm).symm
    exact no_root hp' (by omega) (by omega : p < t-x) hg
      ((show (t-x)%p = (p+1)/2%p from hn).trans (Nat.mod_eq_of_lt (by omega)))
  have hs : support V p ∪ R ⊆ range p := by
    intro i hi
    rcases mem_union.mp hi with h|h <;> obtain ⟨x,_,rfl⟩ := mem_image.mp h <;>
      exact mem_range.mpr (Nat.mod_lt _ hp'.pos)
  have hh := card_le_card hs
  rwa [card_union_of_disjoint hd,hr,card_range] at hh

theorem intersections_of {K Y N : ℕ} {U V : Finset ℕ} (hk : 8 ≤ K) (hy : K ≤ Y)
    (hy' : Y ≤ N) (hs : 1 ≤ U.card) (hd : 2*U.card ≤ K)
    (hc : ∀ D ⊆ primes K Y, D ⊆ divisors U → 1/2 ≤ ∏ p ∈ D, Triple.unitFactor p)
    (hx : (Y^U.card)^40 ≤ 8*N) (hv : V ⊆ targets N)
    (h : ∀ t ∈ V, ∀ x ∈ U, t-x ∈ enters N) :
    V.card * (base 8 * log Y)^U.card ≤
      32*N * (8*(1+10*log K))^U.card := by
  let P := primes K Y \ divisors U
  have hp : P ⊆ primes K Y := sdiff_subset
  have hs' : primes K Y \ P ⊆ divisors U := by
    intro i hi
    obtain ⟨hi,h'⟩ := mem_sdiff.mp hi
    by_contra hc
    exact h' (mem_sdiff.mpr ⟨hi,hc⟩)
  have hr := hc _ sdiff_subset hs'
  have hl : V ⊆ range (8*N) := by
    intro t ht
    have := mem_Ioc.mp (mem_filter.mp (hv ht)).1
    exact mem_range.mpr (by omega)
  have hh := general_bound hk hy hs hd hp hr hx hl
    (fun p h' => classes hk hy' (hp h') (mem_sdiff.mp h').2 h)
  rw [Nat.cast_mul,Nat.cast_ofNat,← mul_assoc (4:ℝ) 8,show (4:ℝ)*8=32 by norm_num] at hh
  exact hh

theorem intersections {K Y N : ℕ} {U V : Finset ℕ} (hk : 8 ≤ K) (hy : K ≤ Y)
    (hy' : Y ≤ N) (hs : 1 ≤ U.card) (hd : 2*U.card ≤ K)
    (hc : 8*(U.card^2 * Nat.log 2 (2*N)) ≤ K)
    (hx : (Y^U.card)^40 ≤ 8*N) (hu : U ⊆ enters N) (hv : V ⊆ targets N)
    (h : ∀ t ∈ V, ∀ x ∈ U, t-x ∈ enters N) :
    V.card * (base 8 * log Y)^U.card ≤
      32*N * (8*(1+10*log K))^U.card := by
  apply intersections_of hk hy hy' hs hd _ hx hv h
  intro D hd' hs'
  have hr := (Nat.mul_le_mul_left 8
    ((card_le_card hs').trans (divisor_bound (by omega) hu))).trans hc
  have he : primes K Y \ (primes K Y \ D) = D := by
    ext p
    simp only [mem_sdiff]
    have : p ∈ D → p ∈ primes K Y := fun h => hd' h
    tauto
  have hD := Triple.removed (Y := Y) (P := primes K Y \ D) hk (by rw [he];exact hr)
  rwa [he] at hD
end A239428.Translates

namespace A239428.Translates
open A239428.Sift A239428.Frequency
open Triple (order)
open Finset Filter
open Real (log)

def rank (k : ℕ) := order k + 1
def scale (k : ℕ) := 2^(k/(40*rank k))

theorem rank_pos (k : ℕ) : 0 < rank k := Nat.succ_pos _
theorem pow_rank (k : ℕ) : k ≤ 2^(rank k) :=
  (Nat.lt_pow_succ_log_self (by decide : 1 < 2) k).le

theorem rank_small :
    ∀ᶠ k : ℕ in atTop, 160*rank k^2 ≤ k := by
  have hx : ∀ u : ℕ, 20 ≤ u → 160*(u+1)^2 ≤ 2^u := by
    intro u hu
    induction u, hu using Nat.le_induction with
    | base => decide
    | succ u h ih => rw [pow_succ 2];nlinarith
  filter_upwards [Triple.order_tends.eventually (eventually_ge_atTop 20),
    eventually_gt_atTop 0] with k hk hp
  exact (hx _ hk).trans (Nat.pow_log_le_self 2 hp.ne')

theorem lower_exponent {k : ℕ} (hk : 160*rank k^2 ≤ k) :
    4*rank k ≤ k/(40*rank k) ∧ k ≤ 80*rank k*(k/(40*rank k)) := by
  let s := rank k
  have hs : 0 < s := rank_pos _
  have hh : 4*s ≤ k/(40*s) := by
    rw [Nat.le_div_iff_mul_le (by positivity)]
    convert hk using 1
    unfold s
    ring
  refine ⟨hh,?_⟩
  have ht := Nat.lt_mul_div_succ k (by positivity : 0 < 40*s)
  have h₁ : 1 ≤ k/(40*s) := by omega
  change k ≤ 80*s*(k/(40*s))
  linarith only [ht,Nat.mul_le_mul_left s h₁]

theorem scale_window {N : ℕ} (hN : 1 ≤ N) (hk : 160*rank (order N)^2 ≤ order N) :
    (order N)^4 ≤ scale (order N) ∧ scale (order N) ≤ N ∧
      (scale (order N)^rank (order N))^40 ≤ 8*N := by
  let k := order N
  have hh := (lower_exponent hk).1
  have hs := rank_pos k
  have hn : 2^k ≤ N := Nat.pow_log_le_self 2 (by omega)
  refine ⟨?_,?_,?_⟩
  · have h := Nat.pow_le_pow_left (pow_rank k) 4
    rw [← pow_mul,mul_comm] at h
    exact h.trans (Nat.pow_le_pow_right (by decide : 0 < 2) hh)
  · exact (Nat.pow_le_pow_right (by decide : 0 < 2)
      (Nat.div_le_self k (40*rank k))).trans hn
  · have ha : k/(40*rank k)*rank k*40 ≤ k := by
      have := Nat.mul_div_le k (40*rank k)
      linarith only [this]
    unfold scale
    rw [← pow_mul,← pow_mul,← mul_assoc]
    exact (Nat.pow_le_pow_right (by decide : 0 < 2) ha).trans (show 2^k ≤ 8*N by omega)

theorem scale_logs {k : ℕ} (hk : 160*rank k^2 ≤ k) :
    (k:ℝ) ≤ 160*rank k*log (scale k) ∧ 1+10*log (↑(k^4 : ℕ)) ≤ 41*rank k := by
  have hr := rank_pos k
  have h₀ : 1 ≤ k := by have := Nat.le_self_pow (by decide : 2 ≠ 0) (rank k);omega
  have hs : (1:ℝ) ≤ rank k := by exact_mod_cast hr
  constructor
  · have ht : (k:ℝ) ≤ 80*rank k*↑(k/(40*rank k)) :=
      by exact_mod_cast (lower_exponent hk).2
    rw [scale,Nat.cast_pow,Nat.cast_ofNat,Real.log_pow]
    linarith only [ht,mul_le_mul_of_nonneg_right Real.log_two_gt_d9.le
      (show (0:ℝ) ≤ rank k*↑(k/(40*rank k)) by positivity)]
  · have ht := Real.log_le_log (show (0:ℝ)<k by positivity)
      (show (k:ℝ) ≤ (2:ℝ)^rank k by exact_mod_cast pow_rank k)
    rw [Real.log_pow] at ht
    rw [Nat.cast_pow,Real.log_pow,Nat.cast_ofNat]
    linarith only [ht,hs,mul_le_mul_of_nonneg_left Real.log_two_lt_d9.le
      (Nat.cast_nonneg (α := ℝ) (rank k))]

theorem size_lower {N : ℕ} (hN : 1 ≤ N) (hk : 160*rank (order N)^2 ≤ order N) :
    2048*(order N)^4 *rank (order N) ≤ N := by
  let k := order N
  have hn : 2^k ≤ N := Nat.pow_log_le_self 2 (by omega)
  have hh : 160*rank k^2 ≤ k := hk
  have hl : 0 < rank k := rank_pos _
  have hu := Nat.le_self_pow (by decide : 2 ≠ 0) (rank k)
  calc
    _ ≤ 2048*(2^rank k)^4 * 2^rank k :=
      Nat.mul_le_mul (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (pow_rank k) _)) (show rank k ≤ 2^rank k from (Nat.lt_two_pow_self).le)
    _ = 2^(11+rank k*4+rank k) := by rw [pow_add,pow_add,pow_mul]; norm_num
    _ ≤ 2^k := Nat.pow_le_pow_right (by decide) (by omega)
    _ ≤ _ := hn
end A239428.Translates

namespace A239428.Translates
open A239428.Sift A239428.Frequency
open Triple (order base)
open Finset Filter
open Real (log)

theorem allowed_size {N : ℕ} (hN : 1 ≤ N) (hk : 160*rank (order N)^2 ≤ order N) :
    8 ≤ (order N)^4 ∧ 2*rank (order N) ≤ (order N)^4 ∧
    8*(rank (order N)^2 * Nat.log 2 (2*N)) ≤ (order N)^4 := by
  rw [mul_comm 2 N,Nat.log_mul_base (by decide) (by omega)]
  let k := order N
  have hs := rank_pos k
  have hh : 160*rank k^2 ≤ k := hk
  have hl := Nat.le_self_pow (by decide : 2 ≠ 0) (rank k)
  have ht := Nat.le_self_pow (by decide : 4 ≠ 0) k
  have hu := Nat.pow_le_pow_right (by omega : 0<k) (by decide : 2 ≤ 4)
  change 8 ≤ k^4 ∧ 2*rank k ≤ k^4 ∧ 8*(rank k^2*(k+1)) ≤ k^4
  refine ⟨by omega,by omega,?_⟩
  linarith only [hu,hh,Nat.mul_le_mul_right k hh,Nat.le_self_pow (by decide : 2 ≠ 0) k]

theorem ample {N : ℕ} (hN : 1 ≤ N) (hk : 160*rank (order N)^2 ≤ order N)
    (he : N ≤ 8*(order N)^2*(enters N).card) :
    8*(targets N).card * rank (order N) ≤ (enters N).card^2 := by
  have ht : (targets N).card ≤ 4*N := by
    have h : targets N ⊆ Ioc (2*N) (6*N) := filter_subset ..
    exact (card_le_card h).trans (by rw [Nat.card_Ioc];omega)
  have h₀ := Nat.pow_le_pow_left he 2
  have h₁ := size_lower hN hk
  have hp : 0 < order N := by have := rank_pos (order N);nlinarith
  apply Nat.le_of_mul_le_mul_left _ (show 0 < 64*(order N)^4 by positivity)
  linarith only [h₀,Nat.mul_le_mul_right N h₁,
    Nat.mul_le_mul_right ((order N)^4*rank (order N)) ht]

theorem prepare {N : ℕ} (hN : 1 ≤ N) (hk : 160*rank (order N)^2 ≤ order N)
    (he : N ≤ 8*(order N)^2*(enters N).card) :
    ∃ M : ℕ, (enters N).card^(rank (order N)+1) ≤
      4*(8*(targets N).card)^rank (order N)*M ∧
      M * (base 8 * log (scale (order N)))^rank (order N) ≤
        32*N*(8*(1+10*log (↑((order N)^4 : ℕ))))^rank (order N) := by
  obtain ⟨U,hu,heq,V,hv,h₀,h₁⟩ := entrances hN he (ample hN hk he)
  obtain ⟨hy,hy',hx⟩ := scale_window hN hk
  obtain ⟨h₃,h₄,h₅⟩ := allowed_size hN hk
  have h₂ := intersections h₃ hy hy' (by rw [heq]; exact rank_pos _)
    (by rwa [heq]) (by rwa [heq]) (by rwa [heq]) hu hv h₀
  rw [heq] at h₂
  exact ⟨V.card,h₁,h₂⟩
end A239428.Translates

namespace A239428.Translates
open A239428.Sift A239428.Frequency
open Triple (order base)
open Finset Filter
open Real (log)

theorem compression {N E F M k K u : ℕ} (hn : 0 < N) (hk : 160*rank k^2 ≤ k)
    (he : N ≤ 8*k^2*E) (hc : E^(rank k+1) ≤ 4*(8*F)^rank k*M)
    (hu : 1+10*log K ≤ 41*u) (hm : M * (base 8 * log (scale k))^rank k ≤
      32*N*(8*(1+10*log K))^rank k) :
    N * base 8 ≤ (4096*1280*8*328:ℝ)*k*(rank k:ℝ)*u*F := by
  let s := rank k
  have hs : 0 < s := rank_pos k
  have he' : (N:ℝ) ≤ 8*(k:ℝ)^2*E := by exact_mod_cast he
  have hc' : (E:ℝ)^(s+1) ≤ 4*(8*(F:ℝ))^s*M := by exact_mod_cast hc
  have hp : 0 < E := by by_contra! h;rw [Nat.eq_zero_of_le_zero h,mul_zero] at he;omega
  have hb := Triple.base_pos 8
  have hl := Real.log_natCast_nonneg (scale k)
  obtain ⟨h₁,_⟩ := scale_logs hk
  have h₃ : N*base 8 ≤ 1280*k*s*(E:ℝ)*(base 8 * log (scale k)) := by
    change (k:ℝ) ≤ 160*s*log (scale k) at h₁
    linarith only [mul_le_mul_of_nonneg_right he' hb.le,
      mul_le_mul_of_nonneg_right h₁ (show 0 ≤ (k:ℝ)*E*base 8 by positivity)]
  have hv : (M:ℝ)*(base 8 * log (scale k))^s ≤ 32*N*(328*(u:ℝ))^s := by
    refine hm.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ ?_ ?_ _) (by positivity))
    · have := Real.log_natCast_nonneg K
      positivity
    · linarith only [hu]
  have hx : (128:ℝ)*N ≤ 4096^s*E := by
    have hh : (k:ℝ)^2 ≤ 4^s := by
      have ht : (k:ℝ) ≤ 2^s := by exact_mod_cast pow_rank k
      have hu := pow_le_pow_left₀ (by positivity) ht 2
      rwa [← pow_mul,mul_comm s, pow_mul,show (2:ℝ)^2=4 by norm_num] at hu
    have ha : (1024:ℝ) ≤ 1024^s := le_self_pow₀ (by norm_num) hs.ne'
    have ht := mul_le_mul ha hh (sq_nonneg _) (by positivity)
    rw [← mul_pow,show (1024:ℝ)*4=4096 by norm_num] at ht
    linarith only [he',mul_le_mul_of_nonneg_right ht (Nat.cast_nonneg (α := ℝ) E)]
  apply le_of_pow_le_pow_left₀ hs.ne' (by positivity)
  apply le_of_mul_le_mul_right _ (show (0:ℝ) < E by positivity)
  change (N * base 8)^s * E ≤ ((4096*1280*8*328:ℝ)*k*(s:ℝ)*u*F)^s * E
  calc
    _ ≤ (1280*k*s*(E:ℝ)*(base 8 * log (scale k)))^s * E :=
      mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) h₃ _) (by positivity)
    _ = (1280*k*(s:ℝ))^s * (E:ℝ)^(s+1) * (base 8 * log (scale k))^s := by
      rw [pow_succ,mul_pow (_ * (E:ℝ)),mul_pow (1280*k*(s:ℝ))]
      ring
    _ ≤ (1280*k*(s:ℝ))^s * (4*(8*(F:ℝ))^s*M) * (base 8 * log (scale k))^s := by gcongr
    _ = ((1280*k*(s:ℝ))^s*4*(8*(F:ℝ))^s) * (M * (base 8 * log (scale k))^s) := by ring
    _ ≤ ((1280*k*(s:ℝ))^s*4*(8*(F:ℝ))^s) * (32*N*(328*(u:ℝ))^s) :=
      mul_le_mul_of_nonneg_left hv (by positivity)
    _ = 128*N*((1280*k*(s:ℝ))*(8*F)*(328*u))^s := by simp only [mul_pow];ring
    _ ≤ (4096^s*E)*((1280*k*(s:ℝ))*(8*F)*(328*u))^s :=
      mul_le_mul_of_nonneg_right hx (by positivity)
    _ = _ := by
      rw [mul_right_comm,← mul_pow]
      congr 2
      ring

theorem frequency :
    ∀ᶠ N : ℕ in atTop, N * base 8 ≤
      (4096*1280*8*328:ℝ)*order N*(rank (order N):ℝ)^2*(targets N).card := by
  filter_upwards [enough,Triple.order_tends.eventually rank_small,
    eventually_gt_atTop 0] with N he hk hn
  obtain ⟨M,h₁,h₂⟩ := prepare hn hk he
  rw [sq,← mul_assoc _ _ (↑(rank (order N)):ℝ)]
  exact compression hn hk he h₁ (scale_logs hk).2 h₂
end A239428.Translates

namespace A239428.Collision
open A239428.Sift
open Finset

noncomputable def weight (K Y d : ℕ) : ℝ :=
  ∏ p ∈ primes K Y ∩ d.primeFactors, (1+(K:ℝ)/p)

theorem positive (K Y d : ℕ) : 0 < weight K Y d :=
  prod_pos fun p _ => add_pos_of_pos_of_nonneg one_pos (by positivity)

theorem expand (K Y d : ℕ) :
    weight K Y d ≤ ∑ D ∈ (primes K Y).powerset,
      if modulus D ∣ d then ∏ p ∈ D, (K:ℝ)/p else 0 := by
  unfold weight
  rw [prod_one_add]
  apply le_trans _ (sum_le_sum_of_subset_of_nonneg
    (powerset_mono.mpr (inter_subset_left (s₁ := primes K Y) (s₂ := d.primeFactors))) ?_)
  · refine sum_le_sum fun D h => ?_
    have hh := (mem_powerset.mp h).trans inter_subset_right
    have hd : modulus D ∣ d := dvd_trans (prod_dvd_prod_of_subset _ _ id hh)
      (Nat.prod_primeFactors_dvd d)
    rw [if_pos hd]
  · intro D _ _
    split
    · exact prod_nonneg fun _ _ => by positivity
    · exact le_rfl

theorem component {K Y n : ℕ} {D : Finset ℕ} (h : D ⊆ primes K Y) :
    (∑ j ∈ range n, if modulus D ∣ j+1 then ∏ p ∈ D, (K:ℝ)/p else 0) ≤
      n * ∏ p ∈ D, (K:ℝ)/p^2 := by
  rw [← sum_filter,sum_const,Nat.card_multiples,nsmul_eq_mul]
  have hm := modulus_pos (U := D) fun p hp => (prime_info.mp (h hp)).1
  have hd : ((n / modulus D:ℕ):ℝ) * modulus D ≤ n := by
    exact_mod_cast Nat.div_mul_le_self n (modulus D)
  have he : (∏ p ∈ D, (K:ℝ)/p) = modulus D * ∏ p ∈ D, (K:ℝ)/p^2 := by
    rw [modulus,Nat.cast_prod,← prod_mul_distrib]
    apply prod_congr rfl
    intro p hp
    have := (prime_info.mp (h hp)).1.pos
    field_simp
  rw [he,← mul_assoc]
  exact mul_le_mul_of_nonneg_right hd (prod_nonneg fun _ _ => by positivity)
end A239428.Collision

namespace A239428.Collision
open A239428.Sift
open Finset

theorem mean {K Y : ℕ} (hk : 1 ≤ K) (hy : K ≤ Y) (n : ℕ) :
    (∑ j ∈ range n, weight K Y (j+1)) ≤ n * (3:ℝ) := by
  apply le_trans (sum_le_sum fun _ _ => expand K Y _)
  rw [sum_comm]
  apply le_trans (sum_le_sum fun D h => component (n := n) (mem_powerset.mp h))
  rw [← mul_sum,← prod_one_add]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  calc
    _ ≤ ∏ p ∈ primes K Y, Real.exp ((K:ℝ)/p^2) := by
      apply prod_le_prod (fun _ _ => by positivity)
      intro p _
      rw [add_comm]
      exact Real.add_one_le_exp _
    _ = Real.exp ((K:ℝ)*∑ p ∈ primes K Y, 1/(p:ℝ)^2) := by
      rw [← Real.exp_sum,mul_sum]
      simp only [← mul_div_assoc,mul_one]
    _ ≤ Real.exp 1 := by
      rw [Real.exp_le_exp]
      have ht := mul_le_mul_of_nonneg_left (inverse_square hk hy) (Nat.cast_nonneg (α := ℝ) K)
      exact ht.trans (by have : (0:ℝ)<K := by positivity
                         field_simp;exact le_rfl)
    _ ≤ _ := by linarith only [Real.exp_one_lt_d9]

open scoped Classical in
noncomputable def bad (K Y n s : ℕ) :=
  ((range n).filter fun j => (2:ℝ)^(16*s) < weight K Y (j+1)).image (·+1)

theorem bad_count {K Y : ℕ} (hk : 1 ≤ K) (hy : K ≤ Y) (n s : ℕ) :
    (bad K Y n s).card * 2^(16*s) ≤ n*3 := by
  classical
  let D := (range n).filter fun j => (2:ℝ)^(16*s) < weight K Y (j+1)
  have h : (bad K Y n s).card ≤ D.card := card_image_le
  apply le_trans (Nat.mul_le_mul_right _ h)
  have hh := sum_le_sum (s := D) (fun j hj => (mem_filter.mp hj).2.le)
  rw [sum_const,nsmul_eq_mul] at hh
  have ht := hh.trans ((sum_le_sum_of_subset_of_nonneg (filter_subset _ _)
    (fun j _ _ => (positive _ _ _).le)).trans (mean hk hy n))
  exact_mod_cast ht

theorem not_bad {K Y n s d : ℕ} (hd : d ≤ n) (h : d ∉ bad K Y n s) :
    weight K Y d ≤ (2:ℝ)^(16*s) := by
  classical
  cases d with
  | zero =>
    simp only [weight,Nat.primeFactors_zero,inter_empty,prod_empty]
    exact one_le_pow₀ (by norm_num)
  | succ d =>
    by_contra! he
    exact h (mem_image.mpr ⟨d,mem_filter.mpr ⟨mem_range.mpr hd,he⟩,rfl⟩)
end A239428.Collision

namespace A239428.Collision
open A239428.Sift
open Finset
open Real (log)

theorem log_lower {x : ℝ} (hx : 0 ≤ x) (hu : x ≤ 1) : x ≤ 2*log (1+x) := by
  have he := Real.log_le_sub_one_of_pos (show 0 < (1+x)⁻¹ by positivity)
  rw [Real.log_inv] at he
  have ht := mul_le_mul_of_nonneg_left he (show 0 ≤ 1+x by positivity)
  rw [mul_sub,mul_inv_cancel₀ (by positivity : 1+x ≠ 0)] at ht
  nlinarith only [ht,mul_le_mul_of_nonneg_right hu (Real.log_nonneg (by linarith : 1 ≤ 1+x))]

theorem individual {K Y d s : ℕ} (h : weight K Y d ≤ (2:ℝ)^(16*s)) :
    (K:ℝ)*(∑ p ∈ primes K Y ∩ d.primeFactors, 4/(p:ℝ)) ≤ 128*s := by
  have hl := Real.log_le_log (positive K Y d) h
  rw [weight,Real.log_prod (fun _ _ => by positivity),Real.log_pow,Nat.cast_mul,
    Nat.cast_ofNat] at hl
  calc
    _ ≤ 8*∑ p ∈ primes K Y ∩ d.primeFactors, log (1+(K:ℝ)/p) := by
      rw [mul_sum,mul_sum]
      apply sum_le_sum
      intro p hp
      obtain ⟨h₀,h₁,_⟩ := prime_info.mp (mem_inter.mp hp).1
      have hh : (K:ℝ)/p ≤ 1 := (div_le_one (by exact_mod_cast h₀.pos : (0:ℝ)<p)).mpr
        (by exact_mod_cast h₁.le)
      have hv := log_lower (by positivity) hh
      rw [← mul_div_assoc,mul_comm (K:ℝ),mul_div_assoc]
      linarith only [hv]
    _ ≤ _ := by
      linarith only [hl,mul_le_mul_of_nonneg_left Real.log_two_lt_d9.le
        (Nat.cast_nonneg (α := ℝ) s), Nat.cast_nonneg (α := ℝ) s]

theorem union_bound {ι : Type*} (T : Finset ι) (A : ι → Finset ℕ) (D : Finset ℕ)
    (h : D ⊆ T.biUnion A) (f : ℕ → ℝ) (hf : ∀ p, 0 ≤ f p) :
    (∑ p ∈ D, f p) ≤ ∑ x ∈ T, ∑ p ∈ A x, f p := by
  calc
    _ ≤ ∑ p ∈ D, ∑ x ∈ T, if p ∈ A x then f p else 0 := by
      apply sum_le_sum
      intro p hp
      obtain ⟨x,hx,hp⟩ := mem_biUnion.mp (h hp)
      simpa only [if_pos hp] using (single_le_sum (f := fun x => if p ∈ A x then f p else 0)
        (fun x _ => by split; exact hf _; exact le_rfl) hx)
    _ ≤ _ := by
      rw [sum_comm]
      apply sum_le_sum
      intro x _
      rw [← sum_filter]
      exact sum_le_sum_of_subset_of_nonneg (fun _ h => (mem_filter.mp h).2)
        (fun _ _ _ => hf _)
end A239428.Collision

namespace A239428.Collision
open A239428.Sift A239428.Translates
open Finset

def cutoff (s : ℕ) := 256*s^3

theorem combined {s Y : ℕ} {U D : Finset ℕ} (hs : 1 ≤ s)
    (hu : U.card = s) (hd : D ⊆ primes (cutoff s) Y) (hd' : D ⊆ divisors U)
    (h : ∀ x ∈ U, ∀ y ∈ U, weight (cutoff s) Y (x-y) ≤ (2:ℝ)^(16*s)) :
    (∑ p ∈ D, 4/(p:ℝ)) ≤ 1/2 := by
  let A := fun z : ℕ × ℕ => primes (cutoff s) Y ∩ (z.1-z.2).primeFactors
  have hh : D ⊆ (U ×ˢ U).biUnion A := by
    intro p hp
    obtain ⟨z,hz,h⟩ := mem_biUnion.mp (hd' hp)
    exact mem_biUnion.mpr ⟨z,hz,mem_inter.mpr ⟨hd hp,h⟩⟩
  have hk : (0:ℝ) < cutoff s := by unfold cutoff; positivity
  apply le_of_mul_le_mul_left _ hk
  refine le_trans (mul_le_mul_of_nonneg_left (union_bound _ _ _ hh
    (fun p => 4/(p:ℝ)) (fun p => by positivity)) hk.le) ?_
  rw [mul_sum]
  have hu' (z) (hz : z ∈ U ×ˢ U) :
      (cutoff s : ℝ) * (∑ p ∈ A z, 4/(p:ℝ)) ≤ 128*s :=
    individual (h _ (mem_product.mp hz).1 _ (mem_product.mp hz).2)
  apply le_trans (sum_le_sum hu')
  rw [sum_const,card_product,hu,nsmul_eq_mul,cutoff]
  push_cast
  exact le_of_eq (by ring)

def exclude (B U : Finset ℕ) :=
  U ∪ ((U ×ˢ B).image (fun z => z.1+z.2) ∪ (U ×ˢ B).image (fun z => z.1-z.2))

theorem exclude_card (B U : Finset ℕ) :
    (exclude B U).card ≤ U.card*(1+2*B.card) := by
  unfold exclude
  apply le_trans (card_union_le ..)
  have hh := (card_union_le ((U ×ˢ B).image (fun z => z.1+z.2))
    ((U ×ˢ B).image (fun z => z.1-z.2))).trans (Nat.add_le_add card_image_le card_image_le)
  rw [card_product] at hh
  linarith only [hh]

theorem excluded {x y : ℕ} {B U : Finset ℕ} (hx : x ∉ exclude B U)
    (hy : y ∈ U) (hB : 0 ∉ B) : x-y ∉ B ∧ y-x ∉ B := by
  constructor
  · intro h
    have : y ≤ x := by by_contra! h';exact hB (by rwa [Nat.sub_eq_zero_of_le h'.le] at h)
    exact hx (mem_union_right _ (mem_union_left _
      (mem_image.mpr ⟨(y,x-y),mem_product.mpr ⟨hy,h⟩,by dsimp;omega⟩)))
  · intro h
    have : x ≤ y := by by_contra! h';exact hB (by rwa [Nat.sub_eq_zero_of_le h'.le] at h)
    exact hx (mem_union_right _ (mem_union_right _
      (mem_image.mpr ⟨(y,y-x),mem_product.mpr ⟨hy,h⟩,by dsimp;omega⟩)))
end A239428.Collision

namespace A239428.Collision
open A239428.Translates
open Finset

def clean (B U : Finset ℕ) := ∀ x ∈ U, ∀ y ∈ U, x-y ∉ B

theorem clean_insert {B U : Finset ℕ} {x : ℕ} (hc : clean B U) (hB : 0 ∉ B)
    (hx : x ∉ exclude B U) : clean B (insert x U) := by
  intro a ha b hb
  rcases mem_insert.mp ha with rfl|ha <;> rcases mem_insert.mp hb with h|hb
  · simpa [h] using hB
  · exact (excluded hx hb hB).1
  · rw [h]
    exact (excluded hx ha hB).2
  · exact hc _ ha _ hb

def cost (s : ℕ) (B : Finset ℕ) := s*(1+2*B.card)

theorem common_clean {T E B : Finset ℕ} {s F : ℕ} {R : ℕ → Finset ℕ}
    (hh : ∀ t ∈ T, R t ⊆ E ∧ E.card^2 ≤ 4*F*(R t).card ∧ 2*cost s B ≤ (R t).card)
    (hs : cost s B ≤ E.card) (he : 0 < E.card) (hB : 0 ∉ B) (j : ℕ) (hj : j ≤ s) :
    ∃ U ⊆ E, U.card = j ∧ clean B U ∧ ∃ V ⊆ T, (∀ t ∈ V, U ⊆ R t) ∧
      E.card^j*T.card ≤ (8*F)^j * V.card := by
  induction j with
  | zero => exact ⟨∅,empty_subset _,rfl,by simp [clean],T,Subset.rfl,fun _ _ => empty_subset _,by simp⟩
  | succ j ih =>
    obtain ⟨U,hu,hc,hh',V,hv,ha,hb⟩ := ih (by omega)
    have ht : (exclude B U).card < cost s B :=
      (exclude_card B U).trans_lt (Nat.mul_lt_mul_of_pos_right (by omega) (by omega))
    obtain ⟨x,hx,ht⟩ := select_one (T := V) (R := R) (fun t h => hh t (hv h)) ht hs he
    obtain ⟨hx,hx'⟩ := mem_sdiff.mp hx
    have hn : x ∉ U := fun h => hx' (mem_union_left _ h)
    refine ⟨insert x U,insert_subset hx hu,by rw [card_insert_of_notMem hn,hc],clean_insert hh' hB hx',
      retain V R x,(filter_subset ..).trans hv,?_,?_⟩
    · intro t h
      obtain ⟨ht,h'⟩ := mem_filter.mp h
      exact insert_subset h' (ha t ht)
    · rw [pow_succ,pow_succ]
      linarith only [Nat.mul_le_mul_left E.card hb,Nat.mul_le_mul_left ((8*F)^j) ht]
end A239428.Collision

namespace A239428.Collision
open A239428.Frequency A239428.Sift A239428.Translates
open Finset

theorem clean_entrances {N s : ℕ} {B : Finset ℕ} (hn : 0 < N) (hB : 0 ∉ B)
    (hc : N ≤ 8*(Triple.order N)^2*(enters N).card)
    (hs : 8*(targets N).card*cost s B ≤ (enters N).card^2) :
    ∃ U ⊆ enters N, U.card = s ∧ clean B U ∧ ∃ V ⊆ targets N,
      (∀ t ∈ V, ∀ x ∈ U, t-x ∈ enters N) ∧
      (enters N).card^(s+1) ≤ 4*(8*(targets N).card)^s * V.card := by
  let E := enters N
  let R := fun t => (fiber E t).image Prod.fst
  have hr (t) (_ : t ∈ targets N) : R t ⊆ E := by
    intro x hx
    obtain ⟨z,hz,rfl⟩ := mem_image.mp hx
    exact (mem_product.mp (mem_filter.mp hz).1).1
  have hm : E.card^2 ≤ 2*∑ t ∈ targets N, (R t).card := by
    simp only [R,fiber_image]
    exact many_pairs hn (enters_sub _) (by linarith only [hc,hn])
  have he : 0 < E.card := by
    by_contra! h
    change (enters N).card ≤ 0 at h
    rw [Nat.eq_zero_of_le_zero h,mul_zero] at hc
    omega
  obtain ⟨L,hl,hc,hh⟩ := prune hr hm hs he
  have hs' : cost s B ≤ E.card := by
    obtain ⟨t,ht⟩ := card_pos.mp (by omega : 0 < L.card)
    obtain ⟨h,_,h'⟩ := hh t ht
    have := card_le_card h
    omega
  obtain ⟨U,hu,h₀,hb,V,hv,ha,ht⟩ := common_clean hh hs' he hB s le_rfl
  refine ⟨U,hu,h₀,hb,V,hv.trans hl,?_,?_⟩
  · intro t h x hx
    obtain ⟨⟨u,v⟩,hz,he⟩ := mem_image.mp (ha t h hx)
    have h₁ : u+v=t := (mem_filter.mp hz).2
    change u=x at he
    rw [show t-x=v by omega]
    exact (mem_product.mp (mem_filter.mp hz).1).2
  · rw [pow_succ]
    change E.card ^ s * E.card ≤ _
    linarith only [ht,Nat.mul_le_mul_left (E.card^s) hc]

theorem clean_sieve {s N Y : ℕ} {U V : Finset ℕ}
    (hn : 0 < N) (hy : cutoff s ≤ Y) (hy' : Y ≤ N) (hs : 1 ≤ s)
    (hx : (Y^s)^40 ≤ 8*N) (hu : U ⊆ enters N) (hc : U.card = s)
    (hb : clean (bad (cutoff s) Y (2*N) s) U) (hv : V ⊆ targets N)
    (h : ∀ t ∈ V, ∀ x ∈ U, t-x ∈ enters N) :
    V.card * (Triple.base 8 * Real.log Y)^s ≤
      32*N * (8*(1+10*Real.log (cutoff s)))^s := by
  have h₁ : 8 ≤ cutoff s ∧ 2*s ≤ cutoff s := by
    unfold cutoff
    have := Nat.le_self_pow (by decide : 3 ≠ 0) s
    omega
  conv => lhs;rhs;rhs;rw [← hc]
  conv => rhs;rhs;rhs;rw [← hc]
  apply intersections_of h₁.1 hy hy' (by omega) (by omega) _ (by rwa [hc]) hv h
  intro D hd hd'
  refine Triple.removed_from_weight (fun _ hp => (prime_info.mp (hd hp)).1)
    (combined hs hc hd hd' ?_)
  intro x hu' y hv'
  exact not_bad ((Nat.sub_le _ _).trans (enter_info hn (hu hu')).2.1) (hb _ hu' _ hv')
end A239428.Collision

namespace A239428.Collision
open A239428.Translates A239428.Sift A239428.Frequency
open Triple (order)
open Finset

theorem parameters {k : ℕ} (hk : 160*rank k^2 ≤ k) :
    1 ≤ cutoff (rank k) ∧ cutoff (rank k) ≤ scale k ∧
    2^(16*rank k) ≤ 2^k ∧ 2048*k^4 * (13 * rank k) ≤ 2^(16*rank k) := by
  let s := rank k
  have hs : 0 < s := rank_pos k
  have hk' : 160*s^2 ≤ k := hk
  have h₀ := Nat.le_self_pow (by decide : 2 ≠ 0) s
  have h : 8 ≤ s := by
    by_contra! h
    have ha : k ≤ 2^s := pow_rank k
    have hb := Nat.pow_le_pow_right (by decide : 0 < 2) (show s ≤ 7 by omega)
    omega
  have h₁ : 1 ≤ cutoff s := by unfold cutoff; exact Nat.succ_le_of_lt (by positivity)
  have h₂ : 8+3*s ≤ k/(40*s) := by
    rw [Nat.le_div_iff_mul_le (by positivity)]
    nlinarith
  refine ⟨h₁,?_,Nat.pow_le_pow_right (by decide) (show 16*s ≤ k by omega),?_⟩
  · calc
      _ ≤ 256*(2^s)^3 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left Nat.lt_two_pow_self.le _)
      _ = 2^(8+3*s) := by rw [pow_add,mul_comm 3 s,pow_mul]; norm_num
      _ ≤ scale k := Nat.pow_le_pow_right (by decide) h₂
  · calc
      _ ≤ 2048*(2^s)^4 * (16*2^s) := Nat.mul_le_mul
        (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (pow_rank k) _))
        (Nat.mul_le_mul (by decide) Nat.lt_two_pow_self.le)
      _ = 2^(11+s*4+(4+s)) := by rw [pow_add,pow_add,pow_add,pow_mul]; norm_num
      _ ≤ 2^(16*s) := Nat.pow_le_pow_right (by decide) (by omega)

theorem affordable {N : ℕ} (hn : 1 ≤ N) (hk : 160*rank (order N)^2 ≤ order N) :
    let k := order N
    let s := rank k
    2048*k^4 * cost s (bad (cutoff s) (scale k) (2*N) s) ≤ N := by
  intro k s
  let B := bad (cutoff s) (scale k) (2*N) s
  obtain ⟨h₁,h₂,h₃,h₄⟩ := parameters hk
  have hh : B.card * 2^(16*s) ≤ 2*N*3 := bad_count h₁ h₂ _ _
  have h₅ : 2^(16*s) ≤ N := h₃.trans (Nat.pow_log_le_self 2 (by omega))
  have h₆ : (1+2*B.card)*2^(16*s) ≤ 13*N := by linarith only [hh,h₅]
  apply Nat.le_of_mul_le_mul_right _ (by positivity : 0 < 2^(16*s))
  change 2048*k^4 * (s * (1+2*B.card)) * 2^(16*s) ≤ N * 2^(16*s)
  change 2048*k^4 * (13*s) ≤ 2^(16*s) at h₄
  linarith only [Nat.mul_le_mul_left (2048*k^4*s) h₆,Nat.mul_le_mul_left N h₄]
end A239428.Collision

namespace A239428.Collision
open A239428.Translates A239428.Sift A239428.Frequency
open Triple (order base)
open Finset Filter
open Real (log)

theorem cutoff_log {s : ℕ} (hs : 1 ≤ s) :
    1+10*log (cutoff s) ≤ 41*↑(3*rank s : ℕ) := by
  have hr : (1:ℝ) ≤ rank s := by exact_mod_cast rank_pos s
  have hv : (0:ℝ) < s := by positivity
  have ht := Real.log_le_log hv (show (s:ℝ) ≤ 2^rank s by exact_mod_cast pow_rank s)
  rw [Real.log_pow] at ht
  rw [cutoff,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat,Real.log_mul (by norm_num) (by positivity),
      show (256:ℝ) = 2^8 by norm_num,Real.log_pow,Real.log_pow,Nat.cast_mul]
  norm_num
  linarith only [Real.log_two_lt_d9,ht,hr,mul_le_mul_of_nonneg_left Real.log_two_lt_d9.le
    (Nat.cast_nonneg (α := ℝ) (rank s))]

theorem cost_ok {N : ℕ} (hn : 1 ≤ N) (hk : 160*rank (order N)^2 ≤ order N)
    (he : N ≤ 8*(order N)^2*(enters N).card) :
    let k := order N
    let s := rank k
    8*(targets N).card * cost s (bad (cutoff s) (scale k) (2*N) s) ≤ (enters N).card^2 := by
  intro k s
  let c := cost s (bad (cutoff s) (scale k) (2*N) s)
  have ht : (targets N).card ≤ 4*N := by
    have h : targets N ⊆ Ioc (2*N) (6*N) := filter_subset ..
    exact (card_le_card h).trans (by rw [Nat.card_Ioc];omega)
  have h₀ : N^2 ≤ (8*k^2*(enters N).card)^2 := Nat.pow_le_pow_left he 2
  have h₁ : 2048*k^4*c ≤ N := affordable hn hk
  have hp : 0 < k := by
    have : 160*s^2 ≤ k := hk
    have : 0 < s := rank_pos k
    nlinarith
  apply Nat.le_of_mul_le_mul_left _ (show 0 < 64*k^4 by positivity)
  change 64*k^4 * (8*(targets N).card*c) ≤ _
  linarith only [h₀,Nat.mul_le_mul_right N h₁,Nat.mul_le_mul_right (k^4*c) ht]

def const : ℕ := 4096*1280*8*328*3

theorem frequency :
    ∀ᶠ N : ℕ in atTop, N * base 8 ≤
      (const:ℝ)*order N*rank (order N)*rank (rank (order N))*(targets N).card := by
  filter_upwards [enough,Triple.order_tends.eventually rank_small,
    eventually_gt_atTop 0] with N he hk hn
  let k := order N
  let s := rank k
  let B := bad (cutoff s) (scale k) (2*N) s
  have hb : 0 ∉ B := by simp [B,bad]
  obtain ⟨U,hu,hc,hb',V,hv,h,h₀⟩ := clean_entrances hn hb he (cost_ok hn hk he)
  obtain ⟨_,ht,_,_⟩ := parameters hk
  obtain ⟨_,hy,hx⟩ := scale_window hn hk
  have h₁ := clean_sieve hn ht hy (rank_pos _) hx hu hc hb' hv h
  have h₂ := compression hn hk he h₀ (cutoff_log (rank_pos _)) h₁
  apply h₂.trans
  apply le_of_eq
  unfold const
  push_cast
  ring
end A239428.Collision

namespace A239428.Harmonic
open A239428.Translates
open Finset Filter

theorem rank_mono : Monotone rank :=
  fun _ _ h => Nat.succ_le_succ (Nat.log_mono_right h)

theorem rank_double {j : ℕ} (hj : 0 < j) : rank (2*j) ≤ 2*rank j := by
  unfold rank Triple.order
  rw [mul_comm 2 j,Nat.log_mul_base (by decide) hj.ne']
  omega

theorem condense (f : ℕ → ℝ) (hf : ∀ j, 0 < j → 0 < f j) (hm : Monotone f)
    (hs : Summable fun j : ℕ => 1/((j:ℝ)*f (rank j))) :
    Summable fun i : ℕ => 1/f i := by
  have h := (summable_condensed_iff_of_nonneg (f := fun j : ℕ => 1/((j:ℝ)*f (rank j)))
    (by intro j;have := hf (rank j) (rank_pos _); positivity) (by
      intro i j hi h
      have := hf (rank i) (rank_pos _)
      apply one_div_le_one_div_of_le (by positivity)
      exact mul_le_mul (Nat.cast_le.mpr h) (hm (rank_mono h)) this.le (by positivity))).mpr hs
  apply (summable_nat_add_iff 1).mp
  convert h using 1
  · rfl
  funext i
  rw [rank,Triple.order,Nat.log_pow (by decide),Nat.cast_pow,Nat.cast_ofNat]
  field_simp

theorem first : ¬Summable (fun j : ℕ => 1/((j:ℝ)*rank j)) := by
  intro h
  exact Real.not_summable_one_div_natCast (condense (fun i => i)
    (fun _ hi => by exact_mod_cast hi) (fun _ _ h => Nat.cast_le.mpr h) h)

noncomputable def term (j : ℕ) : ℝ := 1/((j:ℝ)*(rank j*↑(rank (rank j))))

theorem second : ¬Summable term := by
  intro h
  apply first
  exact condense (fun i => (i:ℝ)*rank i)
    (fun i hi => by have := rank_pos i; positivity)
    (fun i j h => mul_le_mul (Nat.cast_le.mpr h) (Nat.cast_le.mpr (rank_mono h))
      (by positivity) (by positivity)) h
end A239428.Harmonic

namespace A239428.Harmonic
open A239428.Frequency A239428.Translates
open Finset Filter

def step (j : ℕ) := 2^(2*j)
def block (j : ℕ) := targets (step j)

theorem step_pos (j : ℕ) : 0 < step j := by unfold step; positivity

theorem step_tends : Tendsto step atTop atTop := by
  apply tendsto_atTop_mono (f := id) _ tendsto_id
  intro i
  have ht := Nat.lt_two_pow_self (n := 2*i)
  change i ≤ 2^(2*i)
  omega

theorem disjoint_blocks {i j : ℕ} (h : i < j) {x : ℕ} (hx : x ∈ block i)
    (hy : x ∈ block j) : False := by
  have ha : step i * 4 ≤ step j := by
    unfold step
    rw [show 4 = 2^2 by rfl,← pow_add]
    exact Nat.pow_le_pow_right (by decide) (by omega)
  have h₁ : x ≤ 6 * step i := (mem_Ioc.mp (mem_filter.mp hx).1).2
  have h₂ : 2*step j < x := (mem_Ioc.mp (mem_filter.mp hy).1).1
  omega

theorem grouped {f : ℕ → ℝ} (hf : ∀ i, 0 ≤ f i) (hs : Summable f) :
    Summable (fun i => ∑ x ∈ block i, f x) := by
  let p : (Σ i, ↥(block i)) → ℕ := fun z => z.2.val
  have hi : Function.Injective p := by
    rintro ⟨i,x⟩ ⟨j,y⟩ he
    change x.val=y.val at he
    have : i=j := by
      rcases lt_trichotomy i j with h|h|h
      · exact (disjoint_blocks h x.property (he.symm ▸ y.property)).elim
      · exact h
      · exact (disjoint_blocks h y.property (he ▸ x.property)).elim
    subst j
    congr 1
    exact Subtype.ext he
  have hh := ((summable_sigma_of_nonneg (f := f ∘ p) (fun _ => hf _)).mp
    (hs.comp_injective hi)).2
  simp only [Function.comp_apply,p,tsum_fintype] at hh
  simpa only [← Finset.attach_eq_univ,Finset.sum_attach] using hh

theorem many (M : ℕ) :
    ∀ᶠ N : ℕ in atTop, ∀ n ∈ targets N, M < OMA.S_oeis_a239428.a n := by
  have hr : Tendsto (fun N => rank (Triple.order N)) atTop atTop :=
    tendsto_atTop_mono (f := Triple.order ∘ Triple.order) (fun i => Nat.le_succ (Triple.order (Triple.order i))) (Triple.order_tends.comp Triple.order_tends)
  filter_upwards [Triple.order_tends.eventually rank_small,hr.eventually
    (eventually_gt_atTop (2*M)),eventually_ge_atTop 1,Triple.order_tends.eventually
    (eventually_ge_atTop 1)] with N hk hr hn hh
  intro n ht
  have h₀ := (mem_filter.mp ht).2
  have h₁ := size_lower hn hk
  have h₂ := Nat.mul_lt_mul_of_pos_left hr
    (show 0 < 2048*(Triple.order N)^4 by positivity)
  by_contra! h
  linarith only [h₀,h₁,h₂,Nat.mul_le_mul_left (4096*(Triple.order N)^4) h]
end A239428.Harmonic

namespace A239428.Harmonic
open A239428.Frequency A239428.Translates OMA.S_oeis_a239428
open Finset Filter
open Triple (order base)

theorem block_count :
    ∀ᶠ j : ℕ in atTop, step j * base 8 ≤
      8*Collision.const*((j:ℝ)*(rank j*↑(rank (rank j))))*(block j).card := by
  filter_upwards [step_tends.eventually Collision.frequency,eventually_gt_atTop 0] with j hf hj
  rw [show order (step j) = 2*j from Nat.log_pow (by decide) _] at hf
  have h₁ : (rank (2*j):ℝ) ≤ 2*rank j := by exact_mod_cast rank_double hj
  have h₂ : (rank (rank (2*j)):ℝ) ≤ 2*rank (rank j) := by
    exact_mod_cast (rank_mono (rank_double hj)).trans (rank_double (rank_pos j))
  refine hf.trans ?_
  rw [Nat.cast_mul,Nat.cast_ofNat]
  calc
    _ ≤ (Collision.const:ℝ)*(2*j)*(2*rank j)*(2*rank (rank j))*(targets (step j)).card := by
      gcongr
    _ = _ := by unfold block; ring

noncomputable def value (M n : ℕ) : ℝ := if M < a n then 1/(n:ℝ) else 0

theorem block_lower (M : ℕ) :
    ∀ᶠ j : ℕ in atTop, (block j).card ≤
      6 * (step j:ℝ) * ∑ n ∈ block j, value M n := by
  filter_upwards [step_tends.eventually (many M)] with j h
  have he : ((block j).card:ℝ) = ∑ _ ∈ block j, (1:ℝ) := by simp
  rw [he,mul_sum]
  apply sum_le_sum
  intro n hn
  obtain ⟨h₁,h₂⟩ := mem_Ioc.mp (mem_filter.mp hn).1
  rw [value,if_pos (h n hn),← mul_div_assoc,mul_one,le_div_iff₀ (by
    exact_mod_cast (show 0 < n by omega) : (0:ℝ) < n),one_mul]
  exact_mod_cast h₂

theorem divergence (M : ℕ) :
    ¬Summable (fun n : ℕ => if M < a n then 1/(n:ℝ) else 0) := by
  intro h
  change Summable (value M) at h
  have hs := grouped (fun i => by unfold value;split <;> positivity) h
  apply second
  apply Summable.of_norm_bounded_eventually_nat
    (hs.mul_left (48*Collision.const / base 8))
  filter_upwards [block_count,block_lower M,eventually_gt_atTop 0] with j hc hl hj
  have h₁ := rank_pos j
  have h₂ := rank_pos (rank j)
  have hp := step_pos j
  have hb := Triple.base_pos 8
  rw [Real.norm_of_nonneg (show 0 ≤ term j by unfold term;positivity),term,
    div_mul_eq_mul_div,div_le_div_iff₀ (by positivity) hb]
  apply le_of_mul_le_mul_left _ (show (0:ℝ)<step j by positivity)
  have ht := hc.trans (mul_le_mul_of_nonneg_left hl (by positivity))
  linarith only [ht]
end A239428.Harmonic

namespace A239428.Grid
open OMA.S_oeis_a239428 A239428.Sift A239428.Ramp
open Triple (order depth)
open Finset
open scoped Classical

def Frame (A : ℝ) (N : ℕ) (L R : Finset ℕ) : Prop :=
  ∀ l ∈ L, ∀ r ∈ R, l+r ∈ Four.drops A N

theorem frame_info {A : ℝ} {N l r : ℕ} {L R : Finset ℕ}
    (h : Frame A N L R) (hl : l ∈ L) (hr : r ∈ R) :
    (N < l+r ∧ l+r ≤ 2*N) ∧ Four.High A (l+r) ∧ a (l+r+1) ≤ 1 := by
  obtain ⟨ht,hv⟩ := mem_filter.mp (h l hl r hr)
  exact ⟨mem_Ioc.mp ht,hv⟩

noncomputable def discard (N : ℕ) (R : Finset ℕ) (l r : ℕ) :=
  let I := range (depth (order N))
  I ∪ Triple.reflectAt (l+r) I ∪ R.biUnion (fun j => ordered (l+j+1))

noncomputable def rows (N h : ℕ) (R : Finset ℕ) (l r : ℕ) :=
  thick (l+r) h \ discard N R l r

theorem discarded {A : ℝ} {N l r : ℕ} {L R : Finset ℕ}
    (h : Frame A N L R) (hl : l ∈ L) :
    (discard N R l r).card ≤ 2*depth (order N)+2*R.card := by
  let I := range (depth (order N))
  have hi : (Triple.reflectAt (l+r) I).card ≤ depth (order N) :=
    card_image_le.trans (card_range _).le
  have he : (R.biUnion (fun j => ordered (l+j+1))).card ≤ R.card*2 := by
    apply le_trans card_biUnion_le
    simpa using sum_le_card_nsmul R (fun j => (ordered (l+j+1)).card) 2
      (fun j hj => ordered_small (frame_info h hl hj).2.2)
  unfold discard
  have ht := card_union_le (I ∪ Triple.reflectAt (l+r) I) (R.biUnion (fun j => ordered (l+j+1)))
  have hu := card_union_le I (Triple.reflectAt (l+r) I)
  have : I.card = depth (order N) := card_range _
  change (I ∪ Triple.reflectAt (l+r) I ∪ _).card ≤ _
  omega

theorem rows_info {N h l r x : ℕ} {R : Finset ℕ} (hx : x ∈ rows N h R l r) :
    x ≤ l+r ∧ endsAt x ∧ endsAt (l+r-x) ∧ deep h x ∧ deep h (l+r-x) ∧
    depth (order N) ≤ x ∧ depth (order N) ≤ l+r-x ∧
    ∀ j ∈ R, x ∉ ordered (l+j+1) := by
  obtain ⟨ht,hn⟩ := mem_sdiff.mp hx
  obtain ⟨he,h₁,h₂⟩ := mem_filter.mp ht
  obtain ⟨_,h₃,h₄⟩ := mem_filter.mp he
  have h₅ := deep_gt h₂
  simp only [discard,mem_union,mem_range,not_or,not_lt,mem_biUnion,not_exists,not_and] at hn
  refine ⟨by omega,h₃,h₄,h₁,h₂,hn.1.1,?_,hn.2⟩
  by_contra! h
  exact hn.1.2 (mem_image.mpr ⟨l+r-x,mem_range.mpr h,by omega⟩)
end A239428.Grid

namespace A239428.Grid
open OMA.S_oeis_a239428 A239428.Sift A239428.Ramp
open Triple (order depth)
open Finset Filter
open scoped Classical

theorem loss {A : ℝ} {N h l r : ℕ} {L R : Finset ℕ}
    (hf : Frame A N L R) (hl : l ∈ L) (hr : r ∈ R) (hc : R.card = h) :
    (ordered (l+r)).card ≤ (rows N h R l r).card +
      (4 + (thin (l+r) h).card) + (2*depth (order N)+2*h) := by
  have h₁ := ends_cover (l+r)
  have h₂ := ordered_small (frame_info hf hl hr).2.2
  have h₃ : ends (l+r) ⊆ thick (l+r) h ∪ thin (l+r) h := by
    intro x hx
    simp only [thick,thin,mem_union,mem_filter,hx,true_and]
    tauto
  have h₄ := (card_le_card h₃).trans (card_union_le ..)
  have h₅ := le_card_sdiff (discard N R l r) (thick (l+r) h)
  have h₆ := discarded (r := r) hf hl
  unfold rows
  omega

theorem row_bound {A : ℝ} (ha : 0 < A) :
    ∀ᶠ N : ℕ in atTop, ∀ h : ℕ, h^4 ≤ (order N)^3 →
    ∀ L R : Finset ℕ, Frame A N L R → R.card = h →
    ∀ l ∈ L, ∀ r ∈ R,
      (N:ℝ) < 8*A*(order N:ℝ)^2*(rows N h R l r).card := by
  obtain ⟨M,hM⟩ := eventually_atTop.mp (thin_small (by positivity : 0 < 4*A))
  filter_upwards [eventually_ge_atTop M,Triple.order_tends.eventually
    (eventually_ge_atTop 1600),Triple.plain_small (by positivity : 0 < 32*A)]
    with N hN hk hp
  intro h hh L R hf hc l hl r hr
  obtain ⟨⟨hn,hu⟩,ht,_⟩ := frame_info hf hl hr
  let m := l+r
  have h₀ : order N ≤ order m := Nat.log_mono_right hn.le
  have h₁ : order m ≤ 2*order N := by
    have h₁ : order m ≤ Nat.log 2 (2*N) := Nat.log_mono_right hu
    have h₂ : N ≠ 0 := by omega
    rw [mul_comm 2 N,Nat.log_mul_base (by decide) h₂] at h₁
    change order m ≤ order N+1 at h₁
    omega
  have h₂ : (order m:ℝ)^2 ≤ 4*(order N:ℝ)^2 := by
    have ht : (order m:ℝ) ≤ 2*order N := by exact_mod_cast h₁
    nlinarith only [pow_le_pow_left₀ (by positivity) ht 2]
  have h₃ := hM m (by unfold m; omega) h (hh.trans (Nat.pow_le_pow_left h₀ _))
  have h₄ := hp 0 (by simp)
  rw [Nat.cast_zero] at h₄
  have h₅ : (h:ℝ) ≤ depth (order N) := by
    have := Triple.deep_enough hk
    unfold Triple.large at this
    exact_mod_cast (show h ≤ depth (order N) by have := radius hh;omega)
  have h₆ := Nat.cast_le (α := ℝ) |>.mpr (loss hf hl hr hc)
  push_cast at h₆
  change (m:ℝ) < A*(order m:ℝ)^2*(ordered m).card at ht
  have h₇ : (N:ℝ) ≤ m := by exact_mod_cast hn.le
  change ((ordered m).card:ℝ) ≤ (rows N h R l r).card + (4 + (thin m h).card) + _ at h₆
  linarith only [h₃,h₄,ht,h₇,
    mul_le_mul_of_nonneg_left h₆ (by positivity : 0 ≤ A*(order m:ℝ)^2),
    mul_le_mul_of_nonneg_right h₂
      (by positivity : 0 ≤ A*((rows N h R l r).card + (2*(depth (order N):ℝ)+2*h))),
    mul_le_mul_of_nonneg_left h₅ (by positivity : 0 ≤ A*(order N:ℝ)^2),
    show 0 ≤ A*(order N:ℝ)^2 by positivity]
end A239428.Grid

namespace A239428.Grid
open OMA.S_oeis_a239428 A239428.Sift A239428.Ramp
open Triple (order depth)
open Finset Filter
open scoped Classical

abbrev Cell := ℕ × ℕ
abbrev Color := Bool × Bool

def label (N l x : ℕ) := 2*N+x-l

noncomputable def cloud (N h : ℕ) (R : Finset ℕ) (c : Color) (i : Cell) :=
  ((rows N h R i.1 i.2).filter fun x =>
    gateAt 0 c.1 (x+1) ∧ gateAt 0 c.2 (i.1+i.2-x+1)).image (label N i.1)

theorem has_test {x : ℕ} (hx : endsAt x) : ∃ b, gateAt 0 b (x+1) := by
  obtain ⟨u,hl,hu,b,h⟩ := Triple.transition (Nat.le_succ x)
    (show ¬ ((intervalCount x).Prime ↔ (intervalCount (x+1)).Prime) from fun h => hx.2 (h.mp hx.1))
  exact ⟨b,by rwa [show u = x+1 by omega] at h⟩

theorem color_cover {N h : ℕ} {R : Finset ℕ} {i : Cell} (hi : i.1 ≤ 2*N) :
    (rows N h R i.1 i.2).card ≤ ∑ c : Color, (cloud N h R c i).card := by
  let D := (rows N h R i.1 i.2).image (label N i.1)
  have hd : D.card = (rows N h R i.1 i.2).card := by
    apply Finset.card_image_of_injOn
    intro x _ y _ he
    unfold label at he
    omega
  have ht : D ⊆ univ.biUnion (fun c => cloud N h R c i) := by
    intro z hz
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hz
    obtain ⟨_,h₁,h₂,_⟩ := rows_info hx
    obtain ⟨a,ha⟩ := has_test h₁
    obtain ⟨b,hb⟩ := has_test h₂
    exact mem_biUnion.mpr ⟨(a,b),mem_univ _,mem_image.mpr
      ⟨x,mem_filter.mpr ⟨hx,ha,hb⟩,rfl⟩⟩
  rw [← hd]
  exact (card_le_card ht).trans card_biUnion_le

theorem label_info {N h : ℕ} {R : Finset ℕ} {c : Color} {i : Cell} {z : ℕ}
    (hi : i.1+i.2 ≤ 2*N) (hz : z ∈ cloud N h R c i) :
    z ≤ 4*N ∧ ∃ x y, x+y=i.1+i.2 ∧ z+i.1=2*N+x ∧ z+y=2*N+i.2 ∧
      depth (order N) ≤ x ∧ depth (order N) ≤ y ∧
      gateAt 0 c.1 (x+1) ∧ gateAt 0 c.2 (y+1) ∧
      deep h y ∧ (intervalCount x).Prime ∧ ∀ j ∈ R, x ∉ ordered (i.1+j+1) := by
  obtain ⟨x,hx,rfl⟩ := mem_image.mp hz
  obtain ⟨hx,h₁,h₂⟩ := mem_filter.mp hx
  obtain ⟨ht,he,_,_,hd,h₃,h₄,h₅⟩ := rows_info hx
  unfold label
  exact ⟨by omega,x,i.1+i.2-x,by omega,by omega,by omega,h₃,h₄,h₁,h₂,hd,he.1,h₅⟩
end A239428.Grid

namespace A239428.Grid
open OMA.S_oeis_a239428 A239428.Sift A239428.Ramp
open Finset
open scoped Classical

noncomputable def allLabels (N h : ℕ) (L R : Finset ℕ) (c : Color) :=
  (L ×ˢ R).biUnion (cloud N h R c)

theorem small_cell {A : ℝ} {N : ℕ} {L R : Finset ℕ} {i : Cell}
    (hf : Frame A N L R) (hi : i ∈ L ×ˢ R) : i.1+i.2 ≤ 2*N :=
  (frame_info hf (mem_product.mp hi).1 (mem_product.mp hi).2).1.2

theorem gap {A : ℝ} {N h u v : ℕ} {L R : Finset ℕ} {c : Color}
    (hf : Frame A N L R) (hu : u ∈ allLabels N h L R c)
    (hv : v ∈ allLabels N h L R c) (hlt : u < v) : u+h < v := by
  obtain ⟨i,hi,hu⟩ := mem_biUnion.mp hu
  obtain ⟨j,hj,hv⟩ := mem_biUnion.mp hv
  obtain ⟨_,x,y,_,_,he,_,_,_,_,hd,_⟩ := label_info (small_cell hf hi) hu
  obtain ⟨_,a,b,_,ha,_,_,_,_,_,_,hp,hn⟩ := label_info (small_cell hf hj) hv
  by_contra! hh
  have hy := deep_gt hd
  apply hn i.2 (mem_product.mp hi).2
  apply mem_ordered.mpr
  exact ⟨hp,by rw [show j.1+i.2+1-a=y-(v-u-1) by omega];exact hd _ (by omega)⟩

theorem packing {A : ℝ} {N h : ℕ} {L R : Finset ℕ} (c : Color) (hf : Frame A N L R)
    (hh : h ≤ N) : (allLabels N h L R c).card * h ≤ 5*N := by
  let U := allLabels N h L R c
  let f := fun z : ℕ × ℕ => z.1+z.2
  have hm : Set.MapsTo f ↑(U ×ˢ range h) ↑(range (5*N)) := by
    intro z hz
    obtain ⟨hu,hv⟩ := mem_product.mp hz
    obtain ⟨i,hi,hu⟩ := mem_biUnion.mp hu
    have he := (label_info (small_cell hf hi) hu).1
    have ht := mem_range.mp hv
    exact mem_range.mpr (by unfold f;omega)
  have hi : Set.InjOn f ↑(U ×ˢ range h) := by
    intro z hz w hw he
    obtain ⟨hu,hv⟩ := mem_product.mp hz
    obtain ⟨hu',hv'⟩ := mem_product.mp hw
    have := mem_range.mp hv
    have := mem_range.mp hv'
    unfold f at he
    rcases lt_trichotomy z.1 w.1 with h₀|h₀|h₀
    · have := gap hf hu hu' h₀
      omega
    · exact Prod.ext h₀ (by omega)
    · have := gap hf hu' hu h₀
      omega
  have ht := card_le_card_of_injOn _ hm hi
  rw [card_product,card_range,card_range] at ht
  exact ht
end A239428.Grid

namespace A239428.Grid
open A239428.Sift
open Triple (order depth large)
open Finset

def parallel (i j : ℕ) := (i-j).primeFactors ∪ (j-i).primeFactors

theorem parallel_ne {p i j : ℕ} (hp : p.Prime) (h : p ∉ parallel i j)
    (hne : i ≠ j) : ¬ (i ≡ j [MOD p]) := by
  intro he
  rcases lt_or_gt_of_ne hne with h₀|h₀
  · exact h (mem_union_right _ (Nat.mem_primeFactors.mpr
      ⟨hp,(Nat.modEq_iff_dvd' h₀.le).mp he,by omega⟩))
  · exact h (mem_union_left _ (Nat.mem_primeFactors.mpr
      ⟨hp,(Nat.modEq_iff_dvd' h₀.le).mp he.symm,by omega⟩))

theorem parallel_size {N i j : ℕ} (hn : 0 < N) (hi : i ≤ 2*N) (hj : j ≤ 2*N) :
    (parallel i j).card ≤ 2*(order N+1) := by
  have aux (d : ℕ) (hd : d ≤ 2*N) : d.primeFactors.card ≤ order N+1 := by
    rcases Nat.eq_zero_or_pos d with h|h
    · simp [h]
    have ht := (primes_card_log h).trans (Nat.log_mono_right hd)
    rw [mul_comm 2 N,Nat.log_mul_base (by decide) hn.ne'] at ht
    exact ht
  exact (card_union_le ..).trans ((Nat.add_le_add (aux (i-j) (by omega))
    (aux (j-i) (by omega))).trans (by omega))

def cross (l r : ℕ) := (discriminant (l+r+2)).primeFactors

theorem cross_size {N l r : ℕ} (hn : 0 < N) (hl : l ≤ 2*N) (hr : r ≤ 2*N) :
    (cross l r).card ≤ 3*(order N+5) :=
  (primes_card_log (discr_pos (show 2 ≤ l+r+2 by omega))).trans
    ((Nat.log_mono_right (Triple.disc_mono (show l+r+2 ≤ 2*(4*N) by omega))).trans
      (Triple.disc_log _))

def banned (i j : Cell) :=
  parallel i.1 j.1 ∪ parallel i.2 j.2 ∪ cross i.1 i.2 ∪
    cross i.1 j.2 ∪ cross j.1 i.2 ∪ cross j.1 j.2

def allowed (N : ℕ) (i j : Cell) :=
  primes (large (order N)) (depth (order N)) \ banned i j

theorem few {N : ℕ} {i j : Cell} (hk : 1600 ≤ order N)
    (hi : i.1+i.2 ≤ 2*N) (hj : j.1+j.2 ≤ 2*N) :
    8*(primes (large (order N)) (depth (order N)) \ allowed N i j).card ≤ large (order N) := by
  have hn : 0 < N := by have : order N ≤ N := Nat.log_le_self _ _;omega
  have ht : primes (large (order N)) (depth (order N)) \ allowed N i j ⊆ banned i j := by
    intro p hp
    simp only [allowed,mem_sdiff] at hp
    tauto
  have hh : (banned i j).card ≤ 2*(order N+1)+2*(order N+1)+3*(order N+5)+
      3*(order N+5)+3*(order N+5)+3*(order N+5) := by
    unfold banned
    repeat' first | exact parallel_size hn (by omega) (by omega)
                  | exact cross_size hn (by omega) (by omega)
                  | apply le_trans (card_union_le ..); apply Nat.add_le_add
  have := (card_le_card ht).trans hh
  unfold large at *
  omega
end A239428.Grid

namespace A239428.Grid
open A239428.Sift A239428.Residues
open Triple (order depth large)
open Finset

def leftRoot (N p l : ℕ) (a : Bool) :=
  back p ((2*N+rootAt p a)%p) ((l+1)%p)
def rightRoot (N p r : ℕ) (b : Bool) :=
  back p ((2*N+r+1)%p) (rootAt p b)

theorem left_eq {p : ℕ} (hp : 2 < p) (N l : ℕ) (a : Bool) :
    l+1+leftRoot N p l a ≡ 2*N+rootAt p a [MOD p] := by
  unfold Nat.ModEq
  rw [← Nat.mod_add_mod (l+1)]
  exact back_add (Nat.mod_lt _ (by omega)) (Nat.mod_lt _ (by omega))

theorem right_eq {p : ℕ} (hp : 2 < p) (N r : ℕ) (b : Bool) :
    rootAt p b + rightRoot N p r b ≡ 2*N+r+1 [MOD p] :=
  back_add (Nat.mod_lt _ (by omega)) (rootAt_lt hp b)

theorem left_ne {p l j : ℕ} (hp : p.Prime) (hl : 2 < p) (h : p ∉ parallel l j)
    (hne : l ≠ j) (N : ℕ) (a : Bool) :
    leftRoot N p l a ≠ leftRoot N p j a := by
  intro he
  have hh := (left_eq hl N l a).trans (left_eq hl N j a).symm
  rw [he] at hh
  exact parallel_ne hp h hne ((hh.add_right_cancel' _).add_right_cancel' _)

theorem right_ne {p r j : ℕ} (hp : p.Prime) (hl : 2 < p) (h : p ∉ parallel r j)
    (hne : r ≠ j) (N : ℕ) (b : Bool) :
    rightRoot N p r b ≠ rightRoot N p j b := by
  intro he
  have ht := right_eq hl N r b
  rw [he] at ht
  have hh := ht.symm.trans (right_eq hl N j b)
  exact parallel_ne hp h hne (Nat.ModEq.add_left_cancel' _ (Nat.ModEq.add_right_cancel' _ hh))

theorem cross_ne {K Y p l r : ℕ} (hk : 8 ≤ K) (hp : p ∈ primes K Y)
    (hc : p ∉ cross l r) (N : ℕ) (a b : Bool) :
    leftRoot N p l a ≠ rightRoot N p r b := by
  have hv : p ∈ pairPrimes K Y (l+r+2) := by
    by_contra hn
    exact hc (omitted_subset hk (by omega : 2 ≤ l+r+2) (mem_sdiff.mpr ⟨hp,hn⟩))
  have hl : 2 < p := by have := (prime_info.mp hp).2.1;omega
  intro he
  have ht := (left_eq hl N l a).add (Nat.ModEq.refl (rootAt p b))
  rw [he,show l+1+rightRoot N p r b + rootAt p b = l+1+(rootAt p b + rightRoot N p r b)
    by omega] at ht
  have hu := ((Nat.ModEq.refl (l+1)).add (right_eq hl N r b)).symm.trans ht
  rw [show l+1+(2*N+r+1)=2*N+(l+r+2) by omega,add_assoc (2*N) (rootAt p a)] at hu
  exact (mem_filter.mp hv).2 a b (Nat.ModEq.add_left_cancel' _ hu)
end A239428.Grid

namespace A239428.Grid
open A239428.Sift
open Triple (order depth large)
open Finset

theorem avoids {N h z p : ℕ} {R : Finset ℕ} {c : Color} {i : Cell}
    (hp : p.Prime) (hl : 2 < p) (hy : p ≤ depth (order N)) (hi : i.1+i.2 ≤ 2*N)
    (hz : z ∈ cloud N h R c i) :
    z%p ≠ leftRoot N p i.1 c.1 ∧ z%p ≠ rightRoot N p i.2 c.2 := by
  obtain ⟨_,x,y,_,hx,hy',hx₀,hy₀,ha,hb,_⟩ := label_info hi hz
  constructor
  · intro he
    have ht := left_eq hl N i.1 c.1
    rw [← he] at ht
    have hh : i.1+1+z ≡ 2*N+rootAt p c.1 [MOD p] := by
      unfold Nat.ModEq at *
      rwa [Nat.add_mod_mod] at ht
    rw [show i.1+1+z=2*N+(x+1) by omega] at hh
    have hu : x+1 ≡ rootAt p c.1 [MOD p] := Nat.ModEq.add_left_cancel' _ hh
    exact rootAt_avoid hp hl (by omega) ha
      (Eq.trans hu (Nat.mod_eq_of_lt (rootAt_lt hl _)))
  · intro he
    have ht := right_eq hl N i.2 c.2
    rw [← he] at ht
    have hh : rootAt p c.2 + z ≡ 2*N+i.2+1 [MOD p] := by
      unfold Nat.ModEq at *
      rwa [Nat.add_mod_mod] at ht
    rw [show 2*N+i.2+1=y+1+z by omega] at hh
    have hu : y+1 ≡ rootAt p c.2 [MOD p] := Nat.ModEq.add_right_cancel' _ hh.symm
    exact rootAt_avoid hp hl (by omega) hb
      (Eq.trans hu (Nat.mod_eq_of_lt (rootAt_lt hl _)))

theorem roots {N h p : ℕ} {R : Finset ℕ} {c : Color} {i j : Cell}
    (hk : 8 ≤ large (order N)) (hi : i.1+i.2 ≤ 2*N) (hj : j.1+j.2 ≤ 2*N)
    (hp : p ∈ allowed N i j) :
    let w := (support (cloud N h R c i ∩ cloud N h R c j) p).card
    (i ≠ j → w + 3 ≤ p) ∧ (i.1 ≠ j.1 → i.2 ≠ j.2 → w + 4 ≤ p) := by
  intro w
  obtain ⟨hp,hb⟩ := mem_sdiff.mp hp
  simp only [banned,mem_union,not_or] at hb
  obtain ⟨⟨⟨⟨⟨h₁,h₂⟩,h₃⟩,h₄⟩,h₅⟩,h₆⟩ := hb
  obtain ⟨hpp,hl,hy⟩ := prime_info.mp hp
  have hl' : 2 < p := by omega
  have ht (z) (hz : z ∈ cloud N h R c i ∩ cloud N h R c j) :=
    And.intro (avoids hpp hl' hy hi (mem_inter.mp hz).1)
      (avoids hpp hl' hy hj (mem_inter.mp hz).2)
  have ha := cross_ne hk hp h₃ N c.1 c.2
  have hd := cross_ne hk hp h₄ N c.1 c.2
  have he := cross_ne hk hp h₅ N c.1 c.2
  have hf := cross_ne hk hp h₆ N c.1 c.2
  have hL := fun h => left_ne hpp hl' h₁ h N c.1
  have hR := fun h => right_ne hpp hl' h₂ h N c.2
  have l (u) : leftRoot N p u c.1 < p := Nat.mod_lt _ hpp.pos
  have r (u) : rightRoot N p u c.2 < p := Nat.mod_lt _ hpp.pos
  constructor
  · intro h
    by_cases h' : i.1 = j.1
    · have h'' : i.2 ≠ j.2 := fun he => h (Prod.ext h' he)
      exact Triple.support_three (l _) (r _) (r _) ha hd (hR h'')
        (fun z hz => ⟨(ht z hz).1.1,(ht z hz).1.2,(ht z hz).2.2⟩)
    · exact Triple.support_three (l _) (l _) (r _) (hL h') ha he
        (fun z hz => ⟨(ht z hz).1.1,(ht z hz).2.1,(ht z hz).1.2⟩)
  · intro u v
    exact Four.support_four (l _) (l _) (r _) (r _) (hL u) ha hd he hf (hR v)
      (fun z hz => ⟨(ht z hz).1.1,(ht z hz).2.1,(ht z hz).1.2,(ht z hz).2.2⟩)
end A239428.Grid

namespace A239428.Grid
open A239428.Sift
open Triple (order depth large base)
open Real (log)
open Finset

noncomputable def err3 (N : ℕ) := Triple.error (large (order N)) (depth (order N)) (4*N)
noncomputable def err4 (N : ℕ) := Four.error (large (order N)) (depth (order N)) (4*N)

theorem overlap {N h : ℕ} {R : Finset ℕ} {c : Color} {i j : Cell}
    (hk : 1600 ≤ order N) (hi : i.1+i.2 ≤ 2*N) (hj : j.1+j.2 ≤ 2*N) :
    let w : ℝ := (cloud N h R c i ∩ cloud N h R c j).card
    (i ≠ j → w ≤ 2*err3 N) ∧ (i.1 ≠ j.1 → i.2 ≠ j.2 → w ≤ 2*err4 N) := by
  intro w
  let K := large (order N)
  let Y := depth (order N)
  let S := cloud N h R c i ∩ cloud N h R c j
  have hn : 0 < N := by have : order N ≤ N := Nat.log_le_self _ _;omega
  have hK : 8 ≤ K := by unfold K large;omega
  have hy : K ≤ Y := Triple.deep_enough hk
  have hx : Y^80 ≤ 8*N := (Triple.depth_pow hn).trans (by omega)
  have hp : allowed N i j ⊆ primes K Y := sdiff_subset
  have hf := few hk hi hj
  have hS : S ⊆ range (8*N) := by
    intro z hz
    have := (label_info hi (mem_inter.mp hz).1).1
    exact mem_range.mpr (by omega)
  have hh (p) (hp : p ∈ allowed N i j) := roots (R := R) (h := h) (c := c) hK hi hj hp
  have hb := Triple.base_pos 8
  have hl := Real.log_pos (by exact_mod_cast (show 1 < Y by omega) : (1:ℝ)<Y)
  have hw : 0 ≤ w := Nat.cast_nonneg _
  constructor
  · intro h
    have ht := Triple.sieve_three hK hy hp hf hx hS (fun p h' => (hh p h').1 h)
    change w * (base 8 * log Y)^3 ≤ 2048 * ↑(8*N:ℕ) * (1+10*log K)^3 at ht
    change w ≤ 2 * (2048 * (↑(4*N:ℕ):ℝ) * (1+10*log K)^3 / (base 8 * log Y)^3)
    rw [← mul_div_assoc,le_div_iff₀ (by positivity)]
    push_cast at ht ⊢
    linarith only [ht]
  · intro h₁ h₂
    have hr := Four.reciprocal_bound hK hf (fun _ h => (prime_info.mp (mem_sdiff.mp h).1).2.1.le)
    have ht := sieve4 hK hy hp hr hx hS (fun p h' => (hh p h').2 h₁ h₂)
    have hm := Real.log_natCast_nonneg K
    have hu := pow_le_pow_left₀ (mul_nonneg hb.le hl.le)
      (mul_le_mul_of_nonneg_right (Triple.base_lower hK) hl.le) 4
    rw [← Triple.base_sq] at ht
    change w * ((base K ^ 2)^2 * log Y ^ 4) ≤ 8 * ↑(8*N:ℕ) at ht
    change w ≤ 2 * (2048 * (↑(4*N:ℕ):ℝ) * (1+10*log K)^4 / (base 8 * log Y)^4)
    rw [← mul_div_assoc,le_div_iff₀ (by positivity)]
    push_cast at ht ⊢
    linarith only [mul_le_mul_of_nonneg_left hu hw,
      mul_le_mul_of_nonneg_right ht (show 0 ≤ (1+10*log K)^4 by positivity)]
end A239428.Grid

namespace A239428.Grid
open Finset

def solo (T : Finset Cell) (F : Cell → Finset ℕ) (i : Cell) :=
  F i \ (T.erase i).biUnion F

theorem solo_packing (T : Finset Cell) (F : Cell → Finset ℕ) :
    ∑ i ∈ T, (solo T F i).card ≤ (T.biUnion F).card := by
  have hd : Set.PairwiseDisjoint ↑T (solo T F) := by
    intro i hi j hj he
    rw [Function.onFun,disjoint_left]
    intro x hx h
    exact (mem_sdiff.mp hx).2 (mem_biUnion.mpr
      ⟨j,mem_erase.mpr ⟨Ne.symm he,hj⟩,(mem_sdiff.mp h).1⟩)
  rw [← card_biUnion hd]
  apply card_le_card
  intro x h
  obtain ⟨i,hi,h⟩ := mem_biUnion.mp h
  exact mem_biUnion.mpr ⟨i,hi,(mem_sdiff.mp h).1⟩

theorem solo_cover (T : Finset Cell) (F : Cell → Finset ℕ) (i : Cell) :
    (F i).card ≤ (solo T F i).card + ∑ j ∈ T.erase i, (F i ∩ F j).card := by
  have hc : F i ⊆ solo T F i ∪ (T.erase i).biUnion (fun j => F i ∩ F j) := by
    intro x hx
    by_cases he : x ∈ (T.erase i).biUnion F
    · obtain ⟨j,hj,h⟩ := mem_biUnion.mp he
      exact mem_union_right _ (mem_biUnion.mpr ⟨j,hj,mem_inter.mpr ⟨hx,h⟩⟩)
    · exact mem_union_left _ (mem_sdiff.mpr ⟨hx,he⟩)
  exact (card_le_card hc).trans ((card_union_le ..).trans (Nat.add_le_add_left card_biUnion_le _))

noncomputable def charge (N : ℕ) (i j : Cell) :=
  2*err4 N + (if i.1 = j.1 then 2*err3 N else 0) + (if i.2 = j.2 then 2*err3 N else 0)

theorem charge_nonneg (N : ℕ) (i j : Cell) : 0 ≤ charge N i j := by
  have h₀ : 0 ≤ err3 N := Triple.error_nonneg ..
  have h₁ : 0 ≤ err4 N := by unfold err4 Four.error; positivity
  unfold charge
  split_ifs <;> positivity

theorem charge_sum {L R : Finset ℕ} {h : ℕ} (hl : L.card = h) (hr : R.card = h)
    {i : Cell} (hi : i ∈ L ×ˢ R) (N : ℕ) :
    ∑ j ∈ L ×ˢ R, charge N i j = (h:ℝ)^2*(2*err4 N)+4*h*err3 N := by
  obtain ⟨h₁,h₂⟩ := mem_product.mp hi
  simp only [charge,sum_add_distrib]
  rw [sum_const,card_product,nsmul_eq_mul,sum_product,sum_product]
  rw [sum_comm]
  simp [h₁,h₂,hl,hr]
  ring
end A239428.Grid

namespace A239428.Grid
open Finset
open Triple (order)
open scoped Classical

noncomputable def bill (N h : ℕ) := (h:ℝ)^2*(2*err4 N)+4*h*err3 N

noncomputable def free (N h : ℕ) (L R T : Finset ℕ) (i : Cell) : ℕ :=
  ∑ c : Color, (solo (L ×ˢ R) (cloud N h T c) i).card

theorem overhead {N h : ℕ} {L R T : Finset ℕ} {i : Cell} (c : Color)
    (hk : 1600 ≤ order N) (hf : ∀ i ∈ L ×ˢ R, i.1+i.2 ≤ 2*N) (hl : L.card = h) (hr : R.card = h)
    (hi : i ∈ L ×ˢ R) :
    ((cloud N h T c i).card:ℝ) ≤ (solo (L ×ˢ R) (cloud N h T c) i).card + bill N h := by
  let F := cloud N h T c
  have hs := Nat.cast_le (α := ℝ) |>.mpr (solo_cover (L ×ˢ R) F i)
  rw [Nat.cast_add,Nat.cast_sum] at hs
  apply hs.trans
  apply add_le_add le_rfl
  rw [bill,← charge_sum hl hr hi]
  refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg (erase_subset i (L ×ˢ R))
    (fun j _ _ => charge_nonneg N i j))
  apply sum_le_sum
  intro j hj
  obtain ⟨hne,hj⟩ := mem_erase.mp hj
  obtain ⟨ht,hu⟩ := overlap (h := h) (R := T) (c := c) hk
    (hf _ hi) (hf _ hj)
  have ht' := ht hne.symm
  have h₀ : 0 ≤ err3 N := Triple.error_nonneg ..
  have h₁ : 0 ≤ err4 N := by unfold err4 Four.error;positivity
  unfold F charge
  split_ifs with h₁' h₂' h₂'
  · linarith
  · linarith
  · linarith
  · simpa using hu h₁' h₂'

theorem row_bill {N h : ℕ} {L R T : Finset ℕ} {i : Cell}
    (hk : 1600 ≤ order N) (hf : ∀ i ∈ L ×ˢ R, i.1+i.2 ≤ 2*N) (hl : L.card = h) (hr : R.card = h)
    (hi : i ∈ L ×ˢ R) :
    ((rows N h T i.1 i.2).card:ℝ) ≤ free N h L R T i + 4*bill N h := by
  have he := hf _ hi
  have ht := Nat.cast_le (α := ℝ) |>.mpr
    (color_cover (N := N) (h := h) (R := T) (i := i) (by omega))
  rw [Nat.cast_sum] at ht
  apply ht.trans
  apply le_trans (sum_le_sum fun c _ => overhead (T := T) c hk hf hl hr hi)
  rw [sum_add_distrib,sum_const,nsmul_eq_mul,free,Nat.cast_sum]
  simp [Color]

theorem free_bound {N h : ℕ} {L R : Finset ℕ} {A : ℝ}
    (hf : Frame A N L R) (hh : h ≤ N) :
    (∑ i ∈ L ×ˢ R, free N h L R R i) * h ≤ 20*N := by
  unfold free
  rw [sum_comm,sum_mul]
  have he (c : Color) (_ : c ∈ univ) :=
    (Nat.mul_le_mul_right h (solo_packing (L ×ˢ R) (cloud N h R c))).trans (packing c hf hh)
  apply le_trans (sum_le_sum he)
  simp [Color]
  omega
end A239428.Grid

namespace A239428.Grid
open Triple (order depth large base base_pos depth_log)
open Real (log)
open Filter

theorem compare :
    ∀ᶠ N : ℕ in atTop, ∀ h : ℕ, h^4 ≤ (order N)^3 →
    (h:ℝ)*err4 N ≤ err3 N := by
  have hb := base_pos 8
  filter_upwards [Triple.order_tends.eventually (eventually_ge_atTop 1600),
    Triple.order_tends.eventually (Ramp.coeff_small
      (by positivity : 0 < 320/base 8))] with N hk hc
  intro h hh
  let k := order N
  have ht := hc h hh
  rw [div_mul_eq_mul_div,div_mul_eq_mul_div,div_le_iff₀ hb] at ht
  have hl := depth_log hk
  have hp : (0:ℝ) < order N := by positivity
  have hY : 0 < log (depth (order N)) := by linarith
  have hv := Real.log_natCast_nonneg (large (order N))
  have hw := le_self_pow₀ (show 1 ≤ 1+10*log (large (order N)) by linarith) (by decide : 3 ≠ 0)
  have hm : (h:ℝ) * (1+10*log (large k)) ≤ base 8 * log (depth k) := by
    unfold k
    linarith only [ht,mul_le_mul_of_nonneg_left hw (Nat.cast_nonneg (α := ℝ) h),
      mul_le_mul_of_nonneg_left hl hb.le]
  unfold err4 Four.error err3 Triple.error
  rw [← mul_div_assoc,div_le_div_iff₀ (by positivity) (by positivity)]
  unfold k at hm
  have hh := mul_le_mul_of_nonneg_left hm
    (show 0 ≤ 2048 * (↑(4*N:ℕ):ℝ) * (1+10*log (large (order N)))^3 *
      (base 8 * log (depth (order N)))^3 by positivity)
  linarith only [hh]

theorem small_bill {A : ℝ} (ha : 0 < A) :
    ∀ᶠ N : ℕ in atTop, ∀ h : ℕ, h^4 ≤ (order N)^3 →
      64*A*(order N:ℝ)^2 * bill N h ≤ N := by
  filter_upwards [compare,Ramp.sieve_error (by positivity : 0 < 48*A)] with N hc he
  intro h hh
  have ht : 64*A*(order N:ℝ)^2 * bill N h ≤ 48*A*(order N:ℝ)^2 * (8*h*err3 N) := by
    have hu := mul_le_mul_of_nonneg_left (hc h hh)
      (show 0 ≤ A * (order N:ℝ)^2 * h by positivity)
    unfold bill
    linarith only [hu]
  exact ht.trans (he h hh)
end A239428.Grid

namespace A239428.Grid
open Triple (order order_tends)
open Finset Filter
open scoped Classical

theorem impossible {A : ℝ} {N k h T : ℕ} (ha : 0 < A) (hh : 0 < h)
    (hk : 320*A*(k:ℝ)^2 ≤ (h:ℝ)^3)
    (hl : (h:ℝ)^2*N < 16*A*(k:ℝ)^2*T) (hu : T*h ≤ 20*N) : False := by
  have hu' : (T:ℝ)*h ≤ 20*N := by exact_mod_cast hu
  linarith only [mul_le_mul_of_nonneg_right hk (Nat.cast_nonneg (α := ℝ) N),
    mul_lt_mul_of_pos_right hl (by positivity : (0:ℝ)<h),
    mul_le_mul_of_nonneg_left hu' (by positivity : 0 ≤ A*(k:ℝ)^2)]

theorem no_frame {A : ℝ} (ha : 0 < A) :
    ∀ᶠ N : ℕ in atTop, ∀ h : ℕ, 0 < h → h^4 ≤ (order N)^3 →
      320*A*(order N:ℝ)^2 ≤ (h:ℝ)^3 →
      ∀ L R : Finset ℕ, L.card = h → R.card = h → ¬ Frame A N L R := by
  filter_upwards [row_bound ha,small_bill ha,order_tends.eventually
    (eventually_ge_atTop 1600)] with N hr hb hk
  intro h hh hh' hs L R hl hv hf
  have he (i) (hi : i ∈ L ×ˢ R) :
      (N:ℝ) < 16*A*(order N:ℝ)^2*free N h L R R i := by
    have ht := hr h hh' L R hf hv i.1 (mem_product.mp hi).1 i.2 (mem_product.mp hi).2
    have hu := mul_le_mul_of_nonneg_left (row_bill (T := R) hk (fun _ hi => small_cell hf hi) hl hv hi)
      (by positivity : 0 ≤ A*(order N:ℝ)^2)
    linarith only [ht,hu,hb h hh']
  have ht := sum_lt_sum_of_nonempty (card_pos.mp (by rw [card_product,hl,hv];positivity
    : 0 < (L ×ˢ R).card)) he
  rw [sum_const,nsmul_eq_mul,card_product,hl,hv,Nat.cast_mul,← sq,← mul_sum,
    ← Nat.cast_sum] at ht
  exact impossible ha hh hs ht
    (free_bound hf ((Ramp.radius hh').trans (Nat.log_le_self _ _)))
end A239428.Grid

namespace A239428.Grid
open Translates (rank pow_rank)
open Triple (order order_tends)
open Filter

def root (k : ℕ) := 2^(order k / 4)
def side (k : ℕ) := (root k)^3
def saving (k : ℕ) := 2^(root k/2)

theorem root_pos (k : ℕ) : 0 < root k := by unfold root; positivity

theorem root_tends : Tendsto root atTop atTop := by
  rw [tendsto_atTop]
  intro b
  filter_upwards [order_tends.eventually (eventually_ge_atTop (4*b))] with k hk
  exact Nat.lt_two_pow_self.le.trans (Nat.pow_le_pow_right (by decide : 0 < 2)
    (show b ≤ order k / 4 by omega))

theorem root_low {k : ℕ} (hk : 0 < k) : root k^4 ≤ k := by
  unfold root
  rw [← pow_mul]
  exact (Nat.pow_le_pow_right (by decide : 0 < 2) (show order k/4*4 ≤ order k by omega)).trans
    (Nat.pow_log_le_self 2 hk.ne')

theorem root_high (k : ℕ) : k ≤ 16 * root k ^ 4 := by
  unfold root
  rw [← pow_mul,show 16 = 2^4 by rfl,← pow_add]
  refine (pow_rank k).trans (Nat.pow_le_pow_right (by decide) ?_)
  unfold rank
  omega

theorem capacity {N : ℕ} (hn : 0 < N) (hk : 0 < order N) (hr : 8 ≤ root (order N)) :
    side (order N) * (6*saving (order N))^(side (order N)) ≤ N := by
  let k := order N
  let u := root k
  let h := side k
  have hu : 8 ≤ u := hr
  calc
    _ ≤ 2^h * (2^3 * 2^(u/2))^h := Nat.mul_le_mul Nat.lt_two_pow_self.le
      (Nat.pow_le_pow_left (Nat.mul_le_mul_right _ (by decide : 6 ≤ 2^3)) _)
    _ = 2^((4+u/2)*h) := by rw [← pow_add,← pow_mul,← pow_add];ring_nf
    _ ≤ 2^k := by
      apply Nat.pow_le_pow_right (by decide)
      have he : u*h=u^4 := by change u*u^3=u^4;ring
      exact (Nat.mul_le_mul_right h (show 4+u/2 ≤ u by omega)).trans (he.le.trans (root_low hk))
    _ ≤ N := Nat.pow_log_le_self 2 hn.ne'

theorem room {A : ℝ} (ha : 0 < A) :
    ∀ᶠ k : ℕ in atTop, 320*A*(k:ℝ)^2 ≤ (side k:ℝ)^3 := by
  filter_upwards [((tendsto_natCast_atTop_atTop (R := ℝ)).comp root_tends).eventually
    (eventually_ge_atTop (81920*A))] with k hk
  change 81920*A ≤ (root k:ℝ) at hk
  have hu : (k:ℝ) ≤ 16*(root k:ℝ)^4 := by exact_mod_cast root_high k
  rw [side,Nat.cast_pow]
  linarith only [mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hu 2) ha.le,
    mul_le_mul_of_nonneg_right hk (show (0:ℝ) ≤ (root k:ℝ)^8 by positivity)]
end A239428.Grid

namespace A239428.Grid
open Translates
open Finset

def shifts (D : Finset ℕ) (r : ℕ) := D.image fun d => d-r

theorem shift_degree {D : Finset ℕ} {N r : ℕ}
    (hd : D ⊆ Ioc N (2*N)) (hr : r ≤ N) :
    shifts D r ⊆ range (2*N+1) ∧ (shifts D r).card = D.card ∧
    ∀ l ∈ shifts D r, l+r ∈ D := by
  refine ⟨?_,?_,?_⟩
  · intro l hl
    obtain ⟨d,h,rfl⟩ := mem_image.mp hl
    have := mem_Ioc.mp (hd h)
    exact mem_range.mpr (by omega)
  · apply Finset.card_image_of_injOn
    intro x hx y hy he
    have := mem_Ioc.mp (hd hx)
    have := mem_Ioc.mp (hd hy)
    change x-r=y-r at he
    omega
  · intro l hl
    obtain ⟨d,h,rfl⟩ := mem_image.mp hl
    rwa [Nat.sub_add_cancel (by have := mem_Ioc.mp (hd h);omega)]

theorem choose_shift {D T U : Finset ℕ} {N b h : ℕ} (hn : 0 < N) (_hb : 0 < b)
    (hd : D ⊆ Ioc N (2*N)) (hd' : N ≤ D.card*b) (hh : 2*h ≤ D.card)
    (ht : ∀ r ∈ T, r ≤ N) (hu : U.card < h) :
    ∃ l ∉ U, T.card ≤ (6*b)*(retain T (shifts D) l).card := by
  let E := range (2*N+1) \ U
  have hc : D.card ≤ N := (card_le_card hd).trans (by rw [Nat.card_Ioc];omega)
  have he : 0 < E.card := by
    have ht := le_card_sdiff U (range (2*N+1))
    rw [card_range] at ht
    unfold E
    omega
  obtain ⟨l,hl,hm⟩ := exists_max_image E (fun i => (retain T (shifts D) i).card) (card_pos.mp he)
  have ht' (r) (hr : r ∈ T) : D.card ≤ 2*(shifts D r ∩ E).card := by
    obtain ⟨hs,hc,_⟩ := shift_degree hd (ht _ hr)
    have hs' : shifts D r \ U ⊆ shifts D r ∩ E := by
      intro j hj
      obtain ⟨hj,h'⟩ := mem_sdiff.mp hj
      exact mem_inter.mpr ⟨hj,mem_sdiff.mpr ⟨hs hj,h'⟩⟩
    have hh := (le_card_sdiff U _).trans (card_le_card hs')
    omega
  have h₁ := sum_le_sum ht'
  rw [sum_const,smul_eq_mul,← mul_sum,← incident] at h₁
  have h₂ := sum_le_card_nsmul E _ _ hm
  rw [smul_eq_mul] at h₂
  have h₃ : E.card ≤ 3*N := (card_le_card (show E ⊆ range (2*N+1) from sdiff_subset)).trans
    (by rw [card_range];omega)
  have h₄ := h₂.trans (Nat.mul_le_mul_right _ h₃)
  refine ⟨l,(mem_sdiff.mp hl).2,Nat.le_of_mul_le_mul_left ?_ hn⟩
  linarith only [Nat.mul_le_mul_right b h₁,Nat.mul_le_mul_right b h₄,
    Nat.mul_le_mul_right T.card hd']
end A239428.Grid

namespace A239428.Grid
open Finset Filter
open Triple (order order_tends)
open Translates (retain)
open scoped Classical

theorem select_rows {D : Finset ℕ} {N b h : ℕ} (hn : 0 < N) (hb : 0 < b)
    (hd : D ⊆ Ioc N (2*N)) (hd' : N ≤ D.card*b) (hh : 2*h ≤ D.card)
    (j : ℕ) (hj : j ≤ h) :
    ∃ L T : Finset ℕ, L.card = j ∧ N ≤ (6*b)^j*T.card ∧
      (∀ r ∈ T, r ≤ N) ∧ (∀ l ∈ L, ∀ r ∈ T, l+r ∈ D) := by
  induction j with
  | zero =>
    exact ⟨∅,range N,rfl,by simp,fun i hi => (mem_range.mp hi).le,by simp⟩
  | succ j ih =>
    obtain ⟨L,T,hl,ht,hu,hv⟩ := ih (by omega)
    obtain ⟨l,h₁,h₂⟩ := choose_shift hn hb hd hd' hh hu (by omega : L.card < h)
    refine ⟨insert l L,retain T (shifts D) l,by rw [card_insert_of_notMem h₁,hl],?_,
      fun r hr => hu _ (mem_filter.mp hr).1,?_⟩
    · rw [pow_succ,mul_assoc]
      exact ht.trans (Nat.mul_le_mul_left _ h₂)
    · intro i hi r hr
      obtain ⟨hr,h'⟩ := mem_filter.mp hr
      rcases mem_insert.mp hi with h|h
      · rw [h]
        exact (shift_degree hd (hu _ hr)).2.2 _ h'
      · exact hv _ h _ hr

theorem rectangle {D : Finset ℕ} {N b h : ℕ} (hn : 0 < N) (hb : 0 < b)
    (hd : D ⊆ Ioc N (2*N)) (hd' : N ≤ D.card*b)
    (hh : 0 < h) (hc : h*(6*b)^h ≤ N) :
    ∃ L R : Finset ℕ, L.card = h ∧ R.card = h ∧ ∀ l ∈ L, ∀ r ∈ R, l+r ∈ D := by
  have h₂ : 2*h ≤ D.card := by
    have he := Nat.le_self_pow hh.ne' (6*b)
    apply Nat.le_of_mul_le_mul_right _ hb
    linarith only [hc,hd',Nat.mul_le_mul_left h he, Nat.zero_le (h*b)]
  obtain ⟨L,T,hl,ht,_,hv⟩ := select_rows hn hb hd hd' h₂ h le_rfl
  have he : h ≤ T.card := by
    apply Nat.le_of_mul_le_mul_left _ (by positivity : 0 < (6*b)^h)
    rw [mul_comm]
    exact hc.trans ht
  obtain ⟨R,hr,he⟩ := exists_subset_card_eq he
  exact ⟨L,R,hl,he,fun l h r h' => hv _ h _ (hr h')⟩

theorem rare {A : ℝ} (ha : 0 < A) :
    ∀ᶠ N : ℕ in atTop, (Four.drops A N).card * saving (order N) < N := by
  filter_upwards [no_frame ha,order_tends.eventually (room ha),
    order_tends.eventually (eventually_gt_atTop 0),eventually_gt_atTop 0,
    (root_tends.comp order_tends).eventually (eventually_ge_atTop 8)]
    with N hf hr hk hn hu
  by_contra! hd
  have hh : 0 < side (order N) := pow_pos (root_pos _) _
  obtain ⟨L,R,hl,h₁,h₂⟩ := rectangle hn (by unfold saving;positivity)
    (show Four.drops A N ⊆ Ioc N (2*N) from filter_subset ..) hd hh (capacity hn hk hu)
  apply hf (side (order N)) hh _ hr L R hl h₁ h₂
  unfold side
  rw [← pow_mul,mul_comm 3 4,pow_mul]
  exact Nat.pow_le_pow_left (root_low hk) _
end A239428.Grid

namespace A239428.Fall
open OMA.S_oeis_a239428 A239428.Ramp
open Finset
open scoped Classical

def reach (n x u : ℕ) : Prop := x ≤ u ∧ ∀ z, x ≤ z → z < u → z ∈ ordered n

theorem unique_reach {n x y u : ℕ} (hx : x ∈ lost n) (hy : y ∈ lost n)
    (ha : reach n x u) (hb : reach n y u) : x = y := by
  have aux (x y : ℕ) (hy : y ∈ lost n) (ha : reach n x u) (hb : reach n y u)
      (h : x < y) : False := by
    obtain ⟨hl,_,_,he⟩ := mem_lost.mp hy
    have ht := (mem_ordered.mp (ha.2 (y-1) (by omega) (by have := hb.1;omega))).2
    exact he (by rwa [show n-(y-1)=n-y+1 by omega] at ht)
  exact le_antisymm (le_of_not_gt (aux y x hx hb ha)) (le_of_not_gt (aux x y hy ha hb))

noncomputable def long (n d : ℕ) :=
  (lost n).filter fun x => reach n x (x+d+1)

noncomputable def matched (n d : ℕ) :=
  (lost n).filter fun x => ∃ u ∈ gained n, u ≤ x+d ∧ reach n x u

theorem long_bound (n d : ℕ) :
    (long n d).card * (d+1) ≤ (ordered n).card := by
  let F := fun z : ℕ × ℕ => z.1+z.2
  have h (z) (hz : z ∈ long n d ×ˢ range (d+1)) :
      z.1 ∈ lost n ∧ F z ∈ ordered n ∧ reach n z.1 (F z) := by
    obtain ⟨hx,hi⟩ := mem_product.mp hz
    obtain ⟨hx,ht⟩ := mem_filter.mp hx
    have hl := mem_range.mp hi
    unfold F
    exact ⟨hx,ht.2 _ (by omega) (by omega),by omega,fun i a b => ht.2 i a (by omega)⟩
  have hm : Set.MapsTo F ↑(long n d ×ˢ range (d+1)) ↑(ordered n) := fun z hz => (h z hz).2.1
  have hi : Set.InjOn F ↑(long n d ×ˢ range (d+1)) := by
    intro z hz w hw he
    obtain ⟨hz,_,ha⟩ := h z hz
    obtain ⟨hw,_,hb⟩ := h w hw
    rw [he] at ha
    have hh := unique_reach hz hw ha hb
    exact Prod.ext hh (by unfold F at he;omega)
  have ht := card_le_card_of_injOn _ hm hi
  rwa [card_product,card_range] at ht

theorem matched_bound (n d : ℕ) :
    (matched n d).card ≤ (gained n).card := by
  have h (x) (hx : x ∈ matched n d) : ∃ u ∈ gained n, u ≤ x+d ∧ reach n x u :=
    (mem_filter.mp hx).2
  choose! f hf he using h
  apply card_le_card_of_injOn f (fun x hx => hf x hx)
  intro x hx y hy h
  have ha := (he x hx).2
  rw [h] at ha
  exact unique_reach (mem_filter.mp hx).1 (mem_filter.mp hy).1 ha (he y hy).2
end A239428.Fall

namespace A239428.Fall
open OMA.S_oeis_a239428 A239428.Ramp
open Finset
open scoped Classical

noncomputable def pushed (n d : ℕ) :=
  (range d).biUnion fun i => (ends (n+i)).image (·-i)

theorem alternatives {n d x : ℕ} (hx : x ∈ lost n) :
    x ∈ long n d ∪ matched n d ∪ pushed n d := by
  by_cases h : reach n x (x+d+1)
  · exact mem_union_left _ (mem_union_left _ (mem_filter.mpr ⟨hx,h⟩))
  unfold reach at h
  push Not at h
  obtain ⟨z,h₁,h₂,h₃⟩ := h (by omega)
  have ht : ∃ u, x ≤ u ∧ u ∉ ordered n := ⟨z,h₁,h₃⟩
  let u := Nat.find ht
  obtain ⟨hu,hv⟩ := Nat.find_spec ht
  have hl : u ≤ z := Nat.find_min' ht ⟨h₁,h₃⟩
  change x ≤ u at hu
  change u ∉ ordered n at hv
  have hr : reach n x u := by
    refine ⟨hu,?_⟩
    intro i hi hi'
    exact by_contra fun h => Nat.find_min ht hi' ⟨hi,h⟩
  have he : x < u := lt_of_le_of_ne hu (fun h => hv (h ▸ (mem_sdiff.mp hx).1))
  obtain ⟨ha,hb⟩ := mem_ordered.mp (hr.2 (u-1) (by omega) (by omega))
  have hp := pos_of_good hb
  by_cases h : (intervalCount u).Prime
  · have hg : u ∈ gained n := mem_sdiff.mpr ⟨mem_ordered.mpr ⟨h,
      by rwa [show n+1-u=n-(u-1) by omega]⟩,hv⟩
    exact mem_union_left _ (mem_union_right _
      (mem_filter.mpr ⟨hx,u,hg,by omega,hr⟩))
  apply mem_union_right
  let i := u-1-x
  apply mem_biUnion.mpr
  refine ⟨i,mem_range.mpr (by unfold i;omega),mem_image.mpr ⟨u-1,?_,by unfold i;omega⟩⟩
  have hh : endsAt (u-1) := ⟨ha,by rwa [Nat.sub_add_cancel (by omega)]⟩
  have hy : endsAt (n+i-(u-1)) := by
    rw [show n+i-(u-1)=n-x by unfold i;omega]
    exact (mem_lost.mp hx).2.2
  exact mem_filter.mpr ⟨mem_ordered.mpr ⟨ha,hy.1⟩,hh,hy⟩

theorem fall (n d : ℕ) :
    (ordered n).card ≤ (ordered (n+1)).card + (long n d).card +
      ∑ i ∈ range d, (ends (n+i)).card := by
  have ht := card_le_card (show lost n ⊆ long n d ∪ matched n d ∪ pushed n d from
    fun _ h => alternatives h)
  have hu := ht.trans ((card_union_le ..).trans (Nat.add_le_add_right (card_union_le ..) _))
  have hv : (pushed n d).card ≤ ∑ i ∈ range d, (ends (n+i)).card :=
    card_biUnion_le.trans (sum_le_sum fun _ _ => card_image_le)
  have := matched_bound n d
  have := balance n
  omega
end A239428.Fall

namespace A239428.Fall
open OMA.S_oeis_a239428 A239428.Ramp
open Finset

theorem criterion (h : ∀ m ≥ 1000001, 4+(ends m).card < (ordered m).card) :
    (∀ n : ℕ, 9 < n → 0 < a n) ∧
    (∀ n : ℕ, 1 ≤ n → (a n = 1 ↔ n ∈ ([8, 10, 11, 26, 33, 50, 52] : List ℕ))) := by
  apply reduction.mpr
  intro n hn
  rcases le_or_gt n 1000001 with hi|hi
  · exact Seg.through_million hn hi
  by_contra! hh
  have ht := ends_cover (n-1)
  rw [Nat.sub_add_cancel (by omega)] at ht
  have := ordered_small hh
  have := h (n-1) (by omega)
  omega

theorem big_end {m D : ℕ} (hd : 0 < D)
    (hc : (ordered m).card + D*(ordered (m+1)).card ≤ D*(ordered m).card) :
    ∃ i < 2*D, (ordered m).card ≤ (2*D)^2 * (ends (m+i)).card := by
  let d := 2*D
  have hh : 0 < d := by unfold d;omega
  obtain ⟨i,hi,he⟩ := exists_max_image (range d) (fun j => (ends (m+j)).card)
    (by simp [hh.ne'])
  have ht := sum_le_card_nsmul (range d) _ _ he
  rw [card_range,smul_eq_mul] at ht
  have hu := fall m d
  have hv := long_bound m d
  change ∃ i < d, (ordered m).card ≤ d^2 * (ends (m+i)).card
  refine ⟨i,mem_range.mp hi,?_⟩
  have he : d*(ordered (m+1)).card + 2*(ordered m).card ≤ d*(ordered m).card :=
    by unfold d;linarith only [hc]
  linarith only [he,hv,Nat.mul_le_mul_left d hu,Nat.mul_le_mul_left d ht,
    Nat.zero_le (long m d).card]
end A239428.Fall

namespace A239428.Near
open Finset

def close (X : Finset ℕ) (w : ℕ) :=
  (X ×ˢ X).filter fun z => z.1 < z.2 ∧ z.2 ≤ z.1+w

def together (X : Finset ℕ) (w : ℕ) :=
  (X ×ˢ X).filter fun z => z.1/w=z.2/w

theorem short {x y w : ℕ} (hw : 0 < w) (h : x/w=y/w) : y ≤ x+w := by
  have ht := Nat.div_mul_le_self x w
  have hu := Nat.lt_mul_div_succ y hw
  rw [← h,mul_add,mul_one,mul_comm w (x/w)] at hu
  omega

theorem together_bound (X : Finset ℕ) {w : ℕ} (hw : 0 < w) :
    (together X w).card ≤ X.card+2*(close X w).card := by
  let D := X.image fun x => (x,x)
  let R := (close X w).image Prod.swap
  have hs : together X w ⊆ D ∪ close X w ∪ R := by
    rintro ⟨x,y⟩ h
    obtain ⟨hh,he⟩ := mem_filter.mp h
    obtain ⟨hx,hy⟩ := mem_product.mp hh
    change x/w=y/w at he
    rcases lt_trichotomy x y with h|h|h
    · exact mem_union_left _ (mem_union_right _ (mem_filter.mpr ⟨hh,h,short hw he⟩))
    · subst y
      exact mem_union_left _ (mem_union_left _ (mem_image.mpr ⟨x,hx,rfl⟩))
    · exact mem_union_right _ (mem_image.mpr ⟨(y,x),mem_filter.mpr
        ⟨mem_product.mpr ⟨hy,hx⟩,h,short hw he.symm⟩,rfl⟩)
  have ht := (card_le_card hs).trans
    ((card_union_le ..).trans (Nat.add_le_add_right (card_union_le ..) _))
  have : D.card ≤ X.card := card_image_le
  have : R.card ≤ (close X w).card := card_image_le
  omega

def group (X : Finset ℕ) (w i : ℕ) := X.filter (fun x => x/w=i)

theorem grouped_square {X : Finset ℕ} {N : ℕ} (hx : ∀ x ∈ X, x ≤ 4*N)
    (w : ℕ) :
    (together X w).card = ∑ i ∈ range (4*N/w+1), (group X w i).card ^ 2 := by
  let f := fun z : ℕ × ℕ => z.1/w
  have ht : Set.MapsTo f ↑(together X w) ↑(range (4*N/w+1)) := by
    intro z hz
    exact mem_range.mpr (Nat.lt_succ_of_le
      (Nat.div_le_div_right (hx _ (mem_product.mp (mem_filter.mp hz).1).1)))
  rw [card_eq_sum_card_fiberwise ht]
  apply sum_congr rfl
  intro i _
  rw [sq,← card_product]
  congr 1
  ext ⟨x,y⟩
  simp only [f,together,group,mem_product,mem_filter]
  grind
end A239428.Near

namespace A239428.Near
open A239428.Grid A239428.Ramp OMA.S_oeis_a239428
open Finset
open scoped Classical

theorem lower {X : Finset ℕ} {N w : ℕ} (hx : ∀ x ∈ X, x ≤ 4*N)
    (hw : 0 < w) (hw' : w ≤ N) (b : ℕ) :
    b * X.card * w ≤ 5*N*b^2 + 2*(close X w).card*w := by
  have hf : Set.MapsTo (fun x => x/w) ↑X ↑(range (4*N/w+1)) := fun x h =>
    mem_range.mpr (Nat.lt_succ_of_le (Nat.div_le_div_right (hx x h)))
  have he : X.card = ∑ i ∈ range (4*N/w+1), (group X w i).card :=
    card_eq_sum_card_fiberwise hf
  have ht (t : ℕ) : (b+1)*t ≤ b^2+t^2 := by
    rcases le_total b t with h|h
    · rcases eq_or_lt_of_le h with h|h
      · subst t; nlinarith
      · nlinarith
    · nlinarith
  have hu := sum_le_sum (s := range (4*N/w+1))
    (fun i _ => ht (group X w i).card)
  rw [← mul_sum,← he,sum_add_distrib,sum_const,smul_eq_mul,card_range,
    ← grouped_square hx] at hu
  have hv := together_bound X hw
  have hm : (4*N/w+1)*w ≤ 5*N := by rw [add_mul];have := Nat.div_mul_le_self (4*N) w;omega
  linarith only [Nat.mul_le_mul_right w hu,Nat.mul_le_mul_right w hv,
    Nat.mul_le_mul_right (b^2) hm]

noncomputable def labels (N h : ℕ) (L R : Finset ℕ) (c : Color) :=
  (L ×ˢ R).biUnion (cloud N h ∅ c)

def fits (N : ℕ) (L R : Finset ℕ) := ∀ i ∈ L ×ˢ R, N < i.1+i.2 ∧ i.1+i.2 ≤ 2*N

theorem witness {N h z : ℕ} {L R : Finset ℕ} {c : Color}
    (hf : fits N L R) (hz : z ∈ labels N h L R c) :
    z ≤ 4*N ∧ ∃ l ∈ L, ∃ r ∈ R, ∃ x y, z+l=2*N+x ∧ z+y=2*N+r ∧
      (intervalCount x).Prime ∧ endsAt y ∧ deep h y := by
  obtain ⟨i,hi,hz⟩ := mem_biUnion.mp hz
  obtain ⟨x,hx,rfl⟩ := mem_image.mp hz
  obtain ⟨ht,hx,hy,_,hd,_⟩ := rows_info (mem_filter.mp hx).1
  have he := (hf i hi).2
  unfold label
  exact ⟨by omega,i.1,(mem_product.mp hi).1,i.2,(mem_product.mp hi).2,
    x,i.1+i.2-x,by omega,by omega,hx.1,hy,hd⟩
end A239428.Near

namespace A239428.Near
open A239428.Grid A239428.Ramp OMA.S_oeis_a239428
open Finset
open scoped Classical

abbrev tickets (L R : Finset ℕ) (j : ℕ) :=
  (L ×ˢ R).sigma (fun i => ordered (i.1+i.2-j+1))

theorem charge_pair {N h j w : ℕ} {L R : Finset ℕ} {c : Color} {z : ℕ × ℕ}
    (hf : fits N L R) (hh : j+w ≤ h) (hn : h ≤ N)
    (hz : z ∈ close (labels N h L R c) w) :
    ∃ t ∈ tickets L R j, z.2+t.1.1=2*N+t.2 ∧
      ∃ y, z.1+y=2*N+t.1.2 ∧ endsAt y ∧ deep h y := by
  obtain ⟨hz,h₁,h₂⟩ := mem_filter.mp hz
  obtain ⟨_,_,_,r,hr,_,y,_,he,_,hy,hd⟩ := witness hf (mem_product.mp hz).1
  obtain ⟨_,l,hl,_,_,x,_,ht,_,hx,_⟩ := witness hf (mem_product.mp hz).2
  have hc : N < l+r := (hf (l,r) (mem_product.mpr ⟨hl,hr⟩)).1
  refine ⟨⟨(l,r),x⟩,mem_sigma.mpr ⟨mem_product.mpr ⟨hl,hr⟩,?_⟩,ht,y,he,hy,hd⟩
  change x ∈ ordered (l+r-j+1)
  apply mem_ordered.mpr
  refine ⟨hx,?_⟩
  rw [show l+r-j+1-x=y-(z.2-z.1+j-1) by omega]
  exact hd _ (by omega)

theorem close_bound {N h j w : ℕ} {L R : Finset ℕ} (c : Color)
    (hf : fits N L R) (hh : j+w ≤ h) (hn : h ≤ N) :
    (close (labels N h L R c) w).card ≤
      ∑ i ∈ L ×ˢ R, (ordered (i.1+i.2-j+1)).card := by
  have ht (z) (hz : z ∈ close (labels N h L R c) w) := charge_pair hf hh hn hz
  choose! f hf' he using ht
  rw [← card_sigma]
  apply card_le_card_of_injOn f (fun z hz => hf' z hz)
  intro z hz u hu h
  obtain ⟨hv,y,hy,hy',hd⟩ := he z hz
  obtain ⟨hv',x,hx,hx',hd'⟩ := he u hu
  rw [h] at hv hy
  have h₁ := (mem_filter.mp hz).2
  have h₂ := (mem_filter.mp hu).2
  have ht : x=y := by
    rcases lt_trichotomy x y with h|h|h
    · have := spacing hx' hd h
      omega
    · exact h
    · have := spacing hy' hd' h
      omega
  exact Prod.ext (by omega) (by omega)
end A239428.Near

namespace A239428.Near
open A239428.Grid A239428.Ramp OMA.S_oeis_a239428
open Finset Filter
open Triple (order depth order_tends)
open scoped Classical

noncomputable def total (L R : Finset ℕ) := ∑ i ∈ L ×ˢ R, (ends (i.1+i.2)).card
noncomputable def mass (N h : ℕ) (L R : Finset ℕ) :=
  ∑ c : Color, (labels N h L R c).card

theorem close_total {N h j w : ℕ} {L R : Finset ℕ}
    (hf : fits N L R) (hh : j+w ≤ h) (hn : h ≤ N) (hw : 0 < w) (b : ℕ) :
    b * mass N h L R * w ≤ 20*N*b^2 + 8*(tickets L R j).card*w := by
  have aux (c : Color) (_ : c ∈ univ) :
      b * (labels N h L R c).card * w ≤ 5*N*b^2 + 2*(tickets L R j).card*w := by
    apply (lower (X := labels N h L R c) (N := N)
      (fun _ h => (witness hf h).1) hw (by omega) b).trans
    have ht := close_bound c hf hh hn
    unfold tickets
    rw [card_sigma]
    exact Nat.add_le_add_left (Nat.mul_le_mul_right w (Nat.mul_le_mul_left 2 ht)) _
  have ht := sum_le_sum aux
  rw [← sum_mul,← mul_sum,sum_const,smul_eq_mul,
    show (univ : Finset Color).card=4 by decide] at ht
  unfold mass
  linarith only [ht]

theorem concentration {N h j w B : ℕ} {L R : Finset ℕ}
    (hf : fits N L R) (hh : j+w ≤ h) (hn : h ≤ N) (hw : 0 < w)
    (hp : total L R ≤ 2 * mass N h L R)
    (hu : ∀ i ∈ L ×ˢ R, (ordered (i.1+i.2-j+1)).card ≤ B*(ends (i.1+i.2)).card) :
    total L R * w ≤ 20*N*(16*B+2)^2 := by
  have hc : (tickets L R j).card ≤ B*total L R := by
    rw [tickets,card_sigma,total,mul_sum]
    exact sum_le_sum hu
  have ht := close_total hf hh hn hw (16*B+2)
  linarith only [ht,Nat.mul_le_mul_right w hc,Nat.mul_le_mul_right ((8*B+1)*w) hp]

theorem minor {N h l r : ℕ} :
    (ends (l+r)).card ≤ (rows N h ∅ l r).card +
      (thin (l+r) h).card + 2*depth (order N) := by
  have h₀ : ends (l+r) ⊆ thick (l+r) h ∪ thin (l+r) h := by
    intro x hx
    simp only [thick,thin,mem_union,mem_filter,hx,true_and]
    tauto
  have h₁ := (card_le_card h₀).trans (card_union_le ..)
  have h₂ := le_card_sdiff (discard N ∅ l r) (thick (l+r) h)
  have h₃ : (discard N ∅ l r).card ≤ 2*depth (order N) := by
    unfold Grid.discard
    simp only [biUnion_empty,union_empty]
    apply (card_union_le ..).trans
    apply (Nat.add_le_add (le_refl _) (show (Triple.reflectAt (l+r)
      (range (depth (order N)))).card ≤ (range (depth (order N))).card from card_image_le)).trans
    rw [card_range]
    omega
  unfold rows
  omega
end A239428.Near

namespace A239428.Near
open A239428.Grid A239428.Ramp
open Finset Filter
open Triple (order depth order_tends)
open scoped Classical

def major (A : ℝ) (N t : ℕ) := (N:ℝ) < A*(order N:ℝ)^2*(ends t).card

theorem retained {A : ℝ} (ha : 0 < A) :
    ∀ᶠ N : ℕ in atTop, ∀ h : ℕ, h^4 ≤ (order N)^3 →
      ∀ L R : Finset ℕ, fits N L R → L.card = h → R.card = h →
      ∀ i ∈ L ×ˢ R, major A N (i.1+i.2) →
        (ends (i.1+i.2)).card ≤ 2*free N h L R ∅ i := by
  obtain ⟨M,hM⟩ := eventually_atTop.mp (thin_small (by positivity : 0 < 16*A))
  filter_upwards [eventually_ge_atTop M,order_tends.eventually (eventually_ge_atTop 1600),
    small_bill ha,Triple.plain_small (by positivity : 0 < 16*A)] with N hN hk hb hp
  intro h hh L R hf hl hr i hi he
  let t := i.1+i.2
  have ht : N < t ∧ t ≤ 2*N := hf i hi
  have ho : order N ≤ order t := Nat.log_mono_right ht.1.le
  have h₀ := hM t (by omega) h (hh.trans (Nat.pow_le_pow_left ho _))
  have h₁ : 16*A*(order N:ℝ)^2 * (thin t h).card ≤ 2*N := by
    have h₀' : (t:ℝ) ≤ 2*N := by exact_mod_cast ht.2
    refine le_trans ?_ (h₀.trans h₀')
    gcongr
    exact le_add_of_nonneg_left (by norm_num)
  have h₂ := hp 0 (by simp)
  rw [Nat.cast_zero] at h₂
  have h₃ := row_bill (T := ∅) hk (fun j hj => (hf j hj).2) hl hr hi
  have h₄ := Nat.cast_le (α := ℝ) |>.mpr (minor (N := N) (l := i.1) (r := i.2) (h := h))
  push_cast at h₄
  change (N:ℝ) < A*(order N:ℝ)^2*(ends t).card at he
  change ((ends t).card:ℝ) ≤ _ + (thin t h).card + _ at h₄
  have hw : 0 < A * (order N:ℝ)^2 := by positivity
  have hv : ((ends t).card:ℝ) ≤ 2*free N h L R ∅ i := by
    apply le_of_mul_le_mul_left _ hw
    linarith only [h₁,h₂,hb h hh,he,hw,
      mul_le_mul_of_nonneg_left h₄ hw.le,
      mul_le_mul_of_nonneg_left h₃ hw.le]
  exact_mod_cast hv

theorem mass_lower {N h : ℕ} {L R : Finset ℕ}
    (hs : ∀ i ∈ L ×ˢ R, (ends (i.1+i.2)).card ≤ 2*free N h L R ∅ i) :
    total L R ≤ 2*mass N h L R := by
  apply le_trans (sum_le_sum hs)
  rw [← mul_sum]
  unfold free mass
  rw [sum_comm]
  exact Nat.mul_le_mul_left _ (sum_le_sum fun c _ => solo_packing (L ×ˢ R) (cloud N h ∅ c))
end A239428.Near

namespace A239428.Near
open A239428.Grid A239428.Ramp
open Finset Filter
open Triple (order depth order_tends)
open scoped Classical

noncomputable def restricted (A : ℝ) (B N j : ℕ) :=
  (Ioc N (2*N)).filter fun t => major A N t ∧
    (ordered (t-j+1)).card ≤ B*(ends t).card

theorem too_small {N h k B T : ℕ} {A : ℝ}
    (ha : 0 < A) (hh : 2 ≤ h)
    (hr : 60*A*(↑(16*B+2:ℕ):ℝ)^2*(k:ℝ)^2 ≤ (h:ℝ)^3)
    (ht : (h:ℝ)^2 * N < A*(k:ℝ)^2*T)
    (hu : T*(h/2) ≤ 20*N*(16*B+2)^2) : False := by
  have hv : (T:ℝ)*h ≤ 60*N*(↑(16*B+2:ℕ):ℝ)^2 := by
    exact_mod_cast (show T*h ≤ 60*N*(16*B+2)^2 by
      linarith only [hu,Nat.mul_le_mul_left T (show h ≤ 3*(h/2) by omega)])
  linarith only [mul_le_mul_of_nonneg_left hv (by positivity : 0 ≤ A*(k:ℝ)^2),
    mul_lt_mul_of_pos_right ht (by positivity : (0:ℝ) < h),
    mul_le_mul_of_nonneg_right hr (Nat.cast_nonneg (α := ℝ) N)]

theorem no_grid {A : ℝ} (ha : 0 < A) (B : ℕ) :
    ∀ᶠ N : ℕ in atTop, ∀ h : ℕ, 2 ≤ h → h^4 ≤ (order N)^3 →
      60*A*(↑(16*B+2:ℕ):ℝ)^2*(order N:ℝ)^2 ≤ (h:ℝ)^3 →
      ∀ j ≤ h/2, ∀ L R : Finset ℕ, L.card = h → R.card = h →
      (∀ l ∈ L, ∀ r ∈ R, l+r ∈ restricted A B N j) → False := by
  filter_upwards [retained ha] with N hs
  intro h hh hh' hr j hj L R hl hv hR
  have aux (i) (hi : i ∈ L ×ˢ R) :=
    mem_filter.mp (hR i.1 (mem_product.mp hi).1 i.2 (mem_product.mp hi).2)
  have hf : fits N L R := fun i hi => mem_Ioc.mp (aux i hi).1
  have hp := mass_lower (fun i hi => hs h hh' L R hf hl hv i hi (aux i hi).2.1)
  have hu := concentration (B := B) (j := j) (w := h/2) hf (by omega)
    ((radius hh').trans (Nat.log_le_self _ _)) (by omega) hp (fun i hi => (aux i hi).2.2)
  have ht := sum_lt_sum_of_nonempty (card_pos.mp (by rw [card_product,hl,hv];positivity
    : 0 < (L ×ˢ R).card)) (fun i hi => (aux i hi).2.1)
  rw [sum_const,nsmul_eq_mul,card_product,hl,hv,Nat.cast_mul,← sq,← mul_sum,
    ← Nat.cast_sum] at ht
  exact too_small ha hh hr ht hu
end A239428.Near

namespace A239428.Near
open A239428.Grid A239428.Ramp
open Finset Filter
open Triple (order depth order_tends)
open scoped Classical

theorem side_large : Tendsto side atTop atTop :=
  tendsto_atTop_mono (f := root) (fun _ => Nat.le_self_pow (by decide : 3 ≠ 0) _) root_tends

theorem rare {A : ℝ} (ha : 0 < A) (B : ℕ) :
    ∀ᶠ N : ℕ in atTop, ∀ j ≤ side (order N)/2,
      (restricted A B N j).card * saving (order N) < N := by
  let M := 60*A*(↑(16*B+2:ℕ):ℝ)^2/320
  have hm : 0 < M := by unfold M;positivity
  filter_upwards [no_grid ha B,order_tends.eventually (room hm),
    order_tends.eventually (eventually_gt_atTop 0),eventually_gt_atTop 0,
    (root_tends.comp order_tends).eventually (eventually_ge_atTop 8),
    (side_large.comp order_tends).eventually (eventually_ge_atTop 2)]
    with N hf hr hk hn hu hh
  change 2 ≤ side (order N) at hh
  intro j hj
  by_contra! hd
  obtain ⟨L,R,hl,h₁,h₂⟩ := rectangle hn (by unfold saving;positivity)
    (show restricted A B N j ⊆ Ioc N (2*N) from filter_subset ..) hd (by omega)
    (capacity hn hk hu)
  apply hf (side (order N)) hh _ _ j hj L R hl h₁ h₂
  · unfold side
    rw [← pow_mul,mul_comm 3 4,pow_mul]
    exact Nat.pow_le_pow_left (root_low hk) _
  · unfold M at hr
    linarith only [hr]

noncomputable def falls (A : ℝ) (D N : ℕ) :=
  (Ioc N (2*N)).filter fun m => Four.High A m ∧
    (ordered m).card + D*(ordered (m+1)).card ≤ D*(ordered m).card

theorem offset {N D m : ℕ} {A : ℝ} (ha : 0 < A) (hd : 0 < D)
    (hk : 1 ≤ order N) (hm : m ∈ falls A D N) (ht : m + 2*D ≤ 2*N) :
    ∃ i < 2*D, m+i ∈ restricted (4*A*↑((2*D)^2 : ℕ)) ((2*D)^2) N i := by
  obtain ⟨hm,hh,hc⟩ := mem_filter.mp hm
  obtain ⟨hn,hu⟩ := mem_Ioc.mp hm
  obtain ⟨i,hi,he⟩ := Fall.big_end hd hc
  have h₀ : order m ≤ 2*order N := by
    have h₁ : order m ≤ Nat.log 2 (2*N) := Nat.log_mono_right hu
    rw [mul_comm 2 N,Nat.log_mul_base (by decide) (by omega)] at h₁
    change order m ≤ order N+1 at h₁
    omega
  have h₁ : ((ordered m).card:ℝ) ≤ ((2*D)^2 : ℕ)*(↑(ends (m+i)).card:ℝ) :=
    by exact_mod_cast he
  have h₂ : (order m:ℝ)^2 ≤ 4*(order N:ℝ)^2 := by
    have : (order m:ℝ) ≤ 2*order N := by exact_mod_cast h₀
    nlinarith only [pow_le_pow_left₀ (by positivity) this 2]
  refine ⟨i,hi,mem_filter.mpr ⟨mem_Ioc.mpr ⟨by omega,by omega⟩,?_,?_⟩⟩
  · change (m:ℝ) < A*(order m:ℝ)^2*(ordered m).card at hh
    unfold major
    linarith only [hh,Nat.cast_le (α := ℝ) |>.mpr hn.le,
      mul_le_mul_of_nonneg_left h₁ (by positivity : 0 ≤ A*(order N:ℝ)^2),
      mul_le_mul_of_nonneg_right h₂ (by positivity : 0 ≤ A*(ordered m).card)]
  · rw [Nat.add_sub_cancel]
    exact (show (ordered (m+1)).card ≤ (ordered m).card by
      apply Nat.le_of_mul_le_mul_left _ hd
      omega).trans he
end A239428.Near

namespace A239428.Near
open A239428.Grid
open Finset Filter
open Triple (order order_tends)
open scoped Classical

theorem falls_rare {A : ℝ} (ha : 0 < A) {D : ℕ} (hd : 0 < D) :
    ∀ᶠ N : ℕ in atTop, (falls A D N).card * saving (order N) ≤ 4*D*N := by
  let B := (2*D)^2
  let C := 4*A*B
  have hC : 0 < C := by unfold C B;positivity
  filter_upwards [rare hC B,order_tends.eventually (eventually_ge_atTop 1),
    (side_large.comp order_tends).eventually (eventually_ge_atTop (4*D)),
    eventually_gt_atTop 0] with N hr hk hs hn
  change 4*D ≤ side (order N) at hs
  let F := fun i => (restricted C B N i).image (·-i)
  let Z := Ioc (2*N-2*D) (2*N)
  have ht : falls A D N ⊆ Z ∪ (range (2*D)).biUnion F := by
    intro m hm
    by_cases h : m+2*D ≤ 2*N
    · obtain ⟨i,hi,he⟩ := offset ha hd hk hm h
      exact mem_union_right _ (mem_biUnion.mpr ⟨i,mem_range.mpr hi,
        mem_image.mpr ⟨m+i,he,Nat.add_sub_cancel m i⟩⟩)
    · have hu := mem_Ioc.mp (mem_filter.mp hm).1
      exact mem_union_left _ (mem_Ioc.mpr ⟨by omega,hu.2⟩)
  have h₀ : Z.card ≤ 2*D := by unfold Z; rw [Nat.card_Ioc];omega
  have h₁ (i) (hi : i ∈ range (2*D)) : (F i).card*saving (order N) ≤ N :=
    (Nat.mul_le_mul_right _ card_image_le).trans
      (hr i (by have := mem_range.mp hi;omega)).le
  have h₂ := sum_le_sum h₁
  rw [← sum_mul,sum_const,smul_eq_mul,card_range] at h₂
  have h₃ : saving (order N) ≤ N := by
    apply le_trans _ (Nat.pow_log_le_self 2 hn.ne')
    exact Nat.pow_le_pow_right (by decide)
      ((Nat.div_le_self _ 2).trans ((Nat.le_self_pow (by decide : 4 ≠ 0) _).trans (root_low hk)))
  have h₄ := (card_le_card ht).trans
    ((card_union_le ..).trans (Nat.add_le_add h₀ card_biUnion_le))
  linarith only [h₂,Nat.mul_le_mul_left (2*D) h₃,
    Nat.mul_le_mul_right (saving (order N)) h₄]
end A239428.Near

namespace A239428.Valley
open A239428.Ramp OMA.S_oeis_a239428
open Finset
open scoped Classical

theorem advance {x : ℕ} (hx : (intervalCount x).Prime) (d : ℕ) :
    ∃ i ≤ d, (∀ j ≤ i, (intervalCount (x+j)).Prime) ∧ (i=d ∨ endsAt (x+i)) := by
  induction d with
  | zero => exact ⟨0,le_rfl,by simpa,Or.inl rfl⟩
  | succ d ih =>
    obtain ⟨i,hi,hg,he⟩ := ih
    rcases he with h|h
    · subst i
      by_cases hc : (intervalCount (x+d+1)).Prime
      · refine ⟨d+1,le_rfl,?_,Or.inl rfl⟩
        intro j hj
        rcases Nat.eq_or_lt_of_le hj with he|he
        · rwa [he,← add_assoc]
        · exact hg j (by omega)
      · exact ⟨d,by omega,hg,Or.inr ⟨hg _ le_rfl,hc⟩⟩
    · exact ⟨i,by omega,hg,Or.inr h⟩

noncomputable def extended (m d : ℕ) :=
  (range (d+1)).biUnion fun i => (ordered (m+d)).image (·-i)

theorem cover (m d : ℕ) :
    ordered m ⊆ extended m d ∪
      ((range d ×ˢ range d).filter (fun z => z.1+z.2<d)).biUnion
        (fun z => (ends (m+z.1+z.2)).image (·-z.1)) := by
  intro x hx
  obtain ⟨hx,hy⟩ := mem_ordered.mp hx
  have := pos_of_good hy
  obtain ⟨i,hi,ha,h₁⟩ := advance hx d
  obtain ⟨j,hj,hb,h₂⟩ := advance hy d
  by_cases ht : d ≤ i+j
  · apply mem_union_left
    apply mem_biUnion.mpr
    refine ⟨i,mem_range.mpr (by omega),mem_image.mpr ⟨x+i,?_,by omega⟩⟩
    apply mem_ordered.mpr
    rw [show m+d-(x+i)=m-x+(d-i) by omega]
    exact ⟨ha _ le_rfl,hb _ (by omega)⟩
  · apply mem_union_right
    apply mem_biUnion.mpr
    refine ⟨(i,j),mem_filter.mpr ⟨mem_product.mpr ⟨mem_range.mpr (by dsimp;omega),
      mem_range.mpr (by dsimp;omega)⟩,Nat.lt_of_not_ge ht⟩,
      mem_image.mpr ⟨x+i,?_,by dsimp;omega⟩⟩
    have h₃ := h₁.resolve_left (by omega)
    have h₄ := h₂.resolve_left (by omega)
    change x+i ∈ ends (m+i+j)
    rw [ends,mem_filter,mem_ordered,show m+i+j-(x+i)=m-x+j by omega]
    exact ⟨⟨h₃.1,h₄.1⟩,h₃,h₄⟩
end A239428.Valley

namespace A239428.Valley
open A239428.Ramp OMA.S_oeis_a239428
open Finset
open scoped Classical

theorem last_end {m d : ℕ} (hd : 0 < d) :
    ∃ i < d, (ordered m).card ≤
      (d+1)*(ordered (m+d)).card + d^2*(ends (m+i)).card := by
  obtain ⟨i,hi,he⟩ := exists_max_image (range d) (fun i => (ends (m+i)).card)
    (by simp [hd.ne'])
  refine ⟨i,mem_range.mp hi,?_⟩
  have h₁ : (extended m d).card ≤ (d+1)*(ordered (m+d)).card := by
    apply le_trans card_biUnion_le
    apply le_trans (sum_le_sum (fun j _ => card_image_le (f := fun x : ℕ => x-j)
      (s := ordered (m+d))))
    rw [sum_const,smul_eq_mul,card_range]
  apply le_trans (card_le_card (cover m d))
  apply le_trans (card_union_le ..)
  apply Nat.add_le_add h₁
  apply le_trans card_biUnion_le
  let H := (range d ×ˢ range d).filter (fun z => z.1+z.2<d)
  have h₂ : H.card ≤ d^2 := by
    apply le_trans (card_le_card (filter_subset ..))
    rw [card_product,card_range,sq]
  have h₃ (z) (hz : z ∈ H) :
      ((ends (m+z.1+z.2)).image (·-z.1)).card ≤ (ends (m+i)).card := by
    rw [add_assoc]
    exact card_image_le.trans (he _ (mem_range.mpr (mem_filter.mp hz).2))
  apply le_trans (sum_le_card_nsmul H _ _ h₃)
  rw [smul_eq_mul]
  exact Nat.mul_le_mul_right _ h₂

theorem low_tail {m d v : ℕ} (hd : 0 < d) (hv : d ≤ v) (hh : a (m+d) ≤ 1) :
    ∃ i < d, (ordered m).card ≤ 2*(v+1) + v^2*(ends (m+i)).card := by
  obtain ⟨i,hi,he⟩ := last_end (m := m) hd
  refine ⟨i,hi,he.trans (Nat.add_le_add ?_ ?_)⟩
  · rw [mul_comm 2]
    exact Nat.mul_le_mul (by omega) (ordered_small hh)
  exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_left hv _)
end A239428.Valley

namespace A239428.Valley
open A239428.Grid
open Filter
open Triple (order order_tends)

def len (k : ℕ) := 2^(order k/64)
def width (k : ℕ) := (2^(order k/4-order k/64))^3

theorem len_pos (k : ℕ) : 0 < len k := by unfold len;positivity
theorem width_pos (k : ℕ) : 0 < width k := by unfold width;positivity

theorem len_tends : Tendsto len atTop atTop := by
  rw [tendsto_atTop]
  intro b
  filter_upwards [order_tends.eventually (eventually_ge_atTop (64*b))] with k hk
  exact Nat.lt_two_pow_self.le.trans (Nat.pow_le_pow_right (by decide : 0 < 2)
    (show b ≤ order k / 64 by omega))

theorem len_root (k : ℕ) : len k ^ 16 ≤ root k := by
  rw [len,root,← pow_mul]
  exact Nat.pow_le_pow_right (by decide) (by omega)

theorem size_eq (k : ℕ) : len k ^ 3 * width k = side k := by
  rw [len,width,← mul_pow,← pow_add,show order k/64+(order k/4-order k/64)=order k/4 by omega]
  rfl

theorem width_le (k : ℕ) : width k ≤ side k :=
  (Nat.le_mul_of_pos_left _ (pow_pos (len_pos k) 3)).trans (size_eq k).le

theorem side_small {k : ℕ} (hk : 0 < k) : side k^4 ≤ k^3 := by
  unfold side
  rw [← pow_mul,mul_comm 3 4,pow_mul]
  exact Nat.pow_le_pow_left (root_low hk) _

theorem sizes {k : ℕ} (hk : 0 < k) :
    len k^3 ≤ k ∧ width k ≤ k ∧ width k ^ 4 ≤ k^3 := by
  have ht := Ramp.radius (side_small hk)
  have hh := width_le k
  exact ⟨(Nat.le_mul_of_pos_right _ (width_pos k)).trans ((size_eq k).le.trans ht),
    hh.trans ht,(Nat.pow_le_pow_left hh _).trans (side_small hk)⟩

theorem enough_space {A : ℝ} (ha : 0 < A) :
    ∀ᶠ k : ℕ in atTop, 80*A*(k:ℝ)^2 * (len k:ℝ)^4 ≤ (width k:ℝ)^3 := by
  filter_upwards [((tendsto_natCast_atTop_atTop (R := ℝ)).comp len_tends).eventually
    (eventually_ge_atTop (20480*A))] with k hk
  change 20480*A ≤ (len k:ℝ) at hk
  have hv : 1 ≤ (len k:ℝ) := by exact_mod_cast len_pos k
  have hu : (len k:ℝ)^16 ≤ root k := by exact_mod_cast len_root k
  have ht : (k:ℝ) ≤ 16*(root k:ℝ)^4 := by exact_mod_cast root_high k
  have hs : (len k:ℝ)^3*width k = (root k:ℝ)^3 := by
    exact_mod_cast (show len k ^ 3 * width k = root k ^ 3 from size_eq k)
  have hm : 20480*A*(len k:ℝ)^13 ≤ root k :=
    (mul_le_mul_of_nonneg_right hk (by positivity)).trans (by
      rw [← pow_succ']
      exact (pow_le_pow_right₀ hv (by decide : 14 ≤ 16)).trans hu)
  apply le_of_mul_le_mul_left _ (show 0 < (len k:ℝ)^9 by positivity)
  linarith only [congrArg (fun x : ℝ => x^3) hs,
    mul_le_mul_of_nonneg_right hm (show 0 ≤ (root k:ℝ)^8 by positivity),
    mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) ht 2)
      (by positivity : 0 ≤ A*(len k:ℝ)^13)]
end A239428.Valley

namespace A239428.Valley
open A239428.Grid A239428.Ramp
open Finset Filter
open Triple (order order_tends depth large)

theorem plain {A : ℝ} (_ha : 0 < A) :
    ∀ᶠ N : ℕ in atTop, A * (order N:ℝ)^3 * depth (order N) ≤ N := by
  filter_upwards [order_tends.eventually (eventually_ge_atTop 1600),
    ((tendsto_natCast_atTop_atTop (R := ℝ)).comp order_tends).eventually
      (eventually_ge_atTop A),eventually_gt_atTop 0] with N hk he hn
  let k := order N
  have hd : k ≤ depth k := by
    have := Triple.deep_enough hk
    unfold large at this
    unfold k
    omega
  have hp := (Nat.pow_le_pow_right (show 0 < depth k from
    lt_of_lt_of_le (show 0 < k by unfold k;omega) hd) (by decide : 5 ≤ 80)).trans (Triple.depth_pow hn)
  change A ≤ (k:ℝ) at he
  change A * (k:ℝ)^3 * depth k ≤ N
  have hd' : (k:ℝ) ≤ depth k := by exact_mod_cast hd
  calc
    _ ≤ (depth k:ℝ) * (depth k:ℝ)^3 * depth k := by gcongr;exact he.trans hd'
    _ = (depth k:ℝ)^5 := by ring
    _ ≤ _ := by exact_mod_cast hp

theorem scaled_thin {A : ℝ} (ha : 0 < A) :
    ∀ᶠ N : ℕ in atTop, ∀ v h t : ℕ, v ≤ order N → h ≤ order N →
    (v*h)^4 ≤ (order N)^3 → h ≤ t → t ≤ 2*N →
    A*(order N:ℝ)^2*v*(thin t h).card ≤ N := by
  filter_upwards [plain (by positivity : 0 < 12*A),
    sieve_error (by positivity : 0 < 4*A),
    order_tends.eventually (eventually_ge_atTop 1600)] with N hp he hk
  intro v h t hv hh hs hl hu
  let k := order N
  change h ≤ k at hh
  change v ≤ k at hv
  have hd : k ≤ depth k := by
    have := Triple.deep_enough hk
    unfold large at this
    unfold k
    omega
  have ht := he (v*h) hs
  rw [Nat.cast_mul] at ht
  obtain ⟨s,hs⟩ := Four.canonical hk hh
  have hw := candidates_bound s.toSettings hl (by omega)
  have hg := Nat.cast_le (α := ℝ) |>.mpr (thin_count t h (depth k))
  push_cast at hg
  have h₁ : (depth k:ℝ)+h+1 ≤ 3*depth k := by exact_mod_cast
    (show depth k+h+1 ≤ 3*depth k by omega)
  have h₂ : (v:ℝ) ≤ k := by exact_mod_cast hv
  change ((thin t h).card:ℝ) ≤ 2*(↑(depth k)+(h:ℝ)+1)+2*(candidates (depth k) t h).card at hg
  have h₃ : ((thin t h).card:ℝ) ≤ 6*(depth k:ℝ) + 16*h*err3 N := by
    change ((candidates (depth k) t h).card:ℝ) ≤ 8*h*err3 N at hw
    linarith only [hg,hw,h₁]
  change 4*A*(k:ℝ)^2 * (8*((v:ℝ)*h)*err3 N) ≤ N at ht
  change 12*A*(k:ℝ)^3 * depth k ≤ N at hp
  change A*(k:ℝ)^2*(v:ℝ)*(thin t h).card ≤ N
  linarith only [hp,ht,mul_le_mul_of_nonneg_left h₃
    (by positivity : 0 ≤ A*(k:ℝ)^2*(v:ℝ)),
    mul_le_mul_of_nonneg_right h₂ (by positivity : 0 ≤ A*(k:ℝ)^2*depth k)]

theorem weighted_thin {A : ℝ} (ha : 0 < A) :
    ∀ᶠ N : ℕ in atTop, ∀ t, N < t → t ≤ 2*N →
      A * (order N:ℝ)^2 * (len (order N):ℝ)^3 *
        (thin t (width (order N))).card ≤ N := by
  filter_upwards [scaled_thin ha,order_tends.eventually (eventually_gt_atTop 0)]
    with N h hk
  intro t hl hu
  obtain ⟨hv,hh,_⟩ := sizes hk
  rw [← Nat.cast_pow (len (order N)) 3]
  apply h _ _ _ hv hh _ (hh.trans ((Nat.log_le_self 2 N).trans hl.le)) hu
  rw [size_eq]
  exact side_small hk
end A239428.Valley

namespace A239428.Valley
open A239428.Grid A239428.Ramp OMA.S_oeis_a239428
open Finset Filter
open Triple (order order_tends depth)
open scoped Classical

def shifts (R : Finset ℕ) (q : ℕ) := R.image (·+(q-1))

noncomputable def poles (A : ℝ) (N q : ℕ) :=
  (Ioc N (2*N)).filter fun t => (N:ℝ) < 2*A*(order N:ℝ)^2 *
    (len (order N):ℝ)^3*(ends t).card ∧ a (t+q) ≤ 1

def rectangleAt (A : ℝ) (N q : ℕ) (L R : Finset ℕ) :=
  ∀ l ∈ L, ∀ r ∈ R, l+r ∈ poles A N q

theorem endpoints {A : ℝ} {N q : ℕ} {L R : Finset ℕ} {i : Cell}
    (hf : rectangleAt A N q L R) (hi : i ∈ L ×ˢ R) :
    (N < i.1+i.2 ∧ i.1+i.2 ≤ 2*N) ∧ (N:ℝ) < 2*A*(order N:ℝ)^2 *
    (len (order N):ℝ)^3*(ends (i.1+i.2)).card ∧ a (i.1+i.2+q) ≤ 1 := by
  have hh := mem_filter.mp (hf _ (mem_product.mp hi).1 _ (mem_product.mp hi).2)
  exact ⟨mem_Ioc.mp hh.1,hh.2⟩

theorem remaining {A : ℝ} {N h q : ℕ} {L R : Finset ℕ} {i : Cell}
    (hf : rectangleAt A N q L R) (hq : 0 < q) (hr : R.card = h) (hi : i ∈ L ×ˢ R) :
    (ends (i.1+i.2)).card ≤ (rows N h (shifts R q) i.1 i.2).card +
      (thin (i.1+i.2) h).card + (2*depth (order N) + 2*h) := by
  let t := i.1+i.2
  let T := shifts R q
  have he (j) (hj : j ∈ T) : (ordered (i.1+j+1)).card ≤ 2 := by
    obtain ⟨r,hr,rfl⟩ := mem_image.mp hj
    rw [show i.1+(r+(q-1))+1=i.1+r+q by omega]
    exact ordered_small (mem_filter.mp (hf _ (mem_product.mp hi).1 r hr)).2.2
  have ht : (T.biUnion (fun j => ordered (i.1+j+1))).card ≤ 2*h := by
    apply le_trans card_biUnion_le
    apply le_trans (sum_le_card_nsmul T _ 2 he)
    rw [smul_eq_mul,mul_comm]
    exact Nat.mul_le_mul_left _ (card_image_le.trans hr.le)
  let I := range (depth (order N))
  have hd : (Grid.discard N T i.1 i.2).card ≤ 2*depth (order N)+2*h := by
    apply le_trans (card_union_le ..)
    apply Nat.add_le_add _ ht
    apply le_trans (card_union_le ..)
    have : (Triple.reflectAt t I).card ≤ depth (order N) := card_image_le.trans (card_range _).le
    change I.card+(Triple.reflectAt t I).card ≤ _
    unfold I at *
    rw [card_range]
    omega
  have hh : ends t ⊆ thick t h ∪ thin t h := by
    intro x hx
    simp only [thick,thin,mem_union,mem_filter,hx,true_and]
    tauto
  have h₁ := (card_le_card hh).trans (card_union_le ..)
  have h₂ := le_card_sdiff (Grid.discard N T i.1 i.2) (thick t h)
  change (ends t).card ≤ (thick t h \ Grid.discard N T i.1 i.2).card + (thin t h).card + _
  omega
end A239428.Valley

namespace A239428.Valley
open A239428.Grid A239428.Ramp OMA.S_oeis_a239428
open Finset
open scoped Classical

noncomputable def points (N h q : ℕ) (L R : Finset ℕ) (c : Color) :=
  (L ×ˢ R).biUnion (cloud N h (shifts R q) c)

theorem gap {A : ℝ} {N h q u v : ℕ} {L R : Finset ℕ} {c : Color}
    (hf : rectangleAt A N q L R) (hq : 0 < q)
    (hu : u ∈ points N h q L R c) (hv : v ∈ points N h q L R c)
    (hlt : u < v) (he : u%q=v%q) : u+h < v := by
  obtain ⟨i,hi,hu⟩ := mem_biUnion.mp hu
  obtain ⟨j,hj,hv⟩ := mem_biUnion.mp hv
  obtain ⟨_,x,y,_,_,hy,_,_,_,_,hd,_⟩ := label_info (endpoints hf hi).1.2 hu
  obtain ⟨_,a,b,_,ha,_,_,_,_,_,_,hp,hn⟩ := label_info (endpoints hf hj).1.2 hv
  have ht : q ≤ v-u := Nat.le_of_dvd (by omega) ((Nat.modEq_iff_dvd' hlt.le).mp he)
  by_contra! hh
  apply hn (i.2+(q-1)) (mem_image.mpr ⟨i.2,(mem_product.mp hi).2,rfl⟩)
  apply mem_ordered.mpr
  exact ⟨hp,by rw [show j.1+(i.2+(q-1))+1-a=y-(v-u-q) by omega];exact hd _ (by omega)⟩

theorem packing {A : ℝ} {N h q : ℕ} {L R : Finset ℕ} (c : Color)
    (hf : rectangleAt A N q L R) (hq : 0 < q) (hh : h ≤ N) :
    (points N h q L R c).card * h ≤ 5*N*q := by
  let U := points N h q L R c
  let f := fun z : ℕ × ℕ => (z.1+z.2,z.1%q)
  have hm : Set.MapsTo f ↑(U ×ˢ range h) ↑(range (5*N) ×ˢ range q) := by
    intro z hz
    obtain ⟨hu,hv⟩ := mem_product.mp hz
    obtain ⟨i,hi,hu⟩ := mem_biUnion.mp hu
    have he := (label_info (endpoints hf hi).1.2 hu).1
    have ht := mem_range.mp hv
    exact mem_product.mpr ⟨mem_range.mpr (by dsimp [f];omega),mem_range.mpr (Nat.mod_lt _ hq)⟩
  have hi : Set.InjOn f ↑(U ×ˢ range h) := by
    intro z hz w hw he
    obtain ⟨hu,hv⟩ := mem_product.mp hz
    obtain ⟨hu',hv'⟩ := mem_product.mp hw
    have := mem_range.mp hv
    have := mem_range.mp hv'
    simp only [f,Prod.mk.injEq] at he
    rcases lt_trichotomy z.1 w.1 with h₀|h₀|h₀
    · have := gap hf hq hu hu' h₀ he.2
      omega
    · exact Prod.ext h₀ (by omega)
    · have := gap hf hq hu' hu h₀ he.2.symm
      omega
  have ht := card_le_card_of_injOn _ hm hi
  rw [card_product,card_product,card_range,card_range,card_range] at ht
  exact ht

theorem pack_total {A : ℝ} {N h q : ℕ} {L R : Finset ℕ}
    (hf : rectangleAt A N q L R) (hq : 0 < q) (hh : h ≤ N) :
    (∑ i ∈ L ×ˢ R, free N h L R (shifts R q) i) * h ≤ 20*N*q := by
  unfold free
  rw [sum_comm,sum_mul]
  have he (c : Color) (_ : c ∈ univ) :=
    (Nat.mul_le_mul_right h (solo_packing (L ×ˢ R)
      (cloud N h (shifts R q) c))).trans (packing c hf hq hh)
  apply le_trans (sum_le_sum he)
  rw [sum_const,smul_eq_mul,show (univ : Finset Color).card = 4 by decide]
  exact le_of_eq (by ring)
end A239428.Valley

namespace A239428.Valley
open A239428.Grid A239428.Ramp
open Finset Filter
open Triple (order order_tends depth)

theorem bill_scale (N k : ℕ) :
    (len k:ℝ)^3 * bill N (width k) ≤ bill N (side k) := by
  rw [← size_eq k,bill,bill,Nat.cast_mul,Nat.cast_pow]
  have ht : 1 ≤ (len k:ℝ) := by exact_mod_cast len_pos k
  have hh : (len k:ℝ)^3 ≤ ((len k:ℝ)^3)^2 := le_self_pow₀ (one_le_pow₀ ht) (by decide)
  have he : 0 ≤ err4 N := by unfold err4 Four.error;positivity
  linarith only [mul_le_mul_of_nonneg_right hh
    (show 0 ≤ (width k:ℝ)^2*err4 N by positivity)]

theorem weighed {A : ℝ} (ha : 0 < A) :
    ∀ᶠ N : ℕ in atTop, let k := order N
      ∀ t, N < t → t ≤ 2*N →
        A*(k:ℝ)^2 * (len k:ℝ)^3 *
        ((thin t (width k)).card + (2*(depth k:ℝ)+2*width k) + 4*bill N (width k)) ≤ N := by
  filter_upwards [plain (by positivity : 0 < 16*A),small_bill ha,
    weighted_thin (by positivity : 0 < 4*A),order_tends.eventually
    (eventually_ge_atTop 1600)] with N hp hb ht hk
  intro k t hl hu
  have hk' : 0 < k := by unfold k;omega
  obtain ⟨hv,hh,_⟩ := sizes hk'
  have hd : k ≤ depth k := by
    have := Triple.deep_enough hk
    unfold Triple.large at this
    unfold k
    omega
  have h₁ : (len k:ℝ)^3 * (2*(depth k:ℝ)+2*width k) ≤ k*(4*(depth k:ℝ)) := by
    exact_mod_cast Nat.mul_le_mul hv
      (show 2*depth k+2*width k ≤ 4*depth k by omega)
  have h₂ := mul_le_mul_of_nonneg_left (bill_scale N k)
    (by positivity : 0 ≤ A*(k:ℝ)^2)
  have h₃ := ht t hl hu
  have h₄ := hb _ (side_small hk')
  change 16*A*(k:ℝ)^3*depth k ≤ N at hp
  change 4*A*(k:ℝ)^2*(len k:ℝ)^3*(thin t (width k)).card ≤ N at h₃
  change 64*A*(k:ℝ)^2*bill N (side k) ≤ N at h₄
  linarith only [hp,h₂,h₃,h₄,Nat.cast_nonneg (α := ℝ) N,
    mul_le_mul_of_nonneg_left h₁ (by positivity : 0 ≤ A*(k:ℝ)^2)]
end A239428.Valley

namespace A239428.Valley
open A239428.Grid A239428.Ramp
open Finset Filter
open Triple (order order_tends depth)
open scoped Classical

theorem no_rectangle {A : ℝ} (ha : 0 < A) :
    ∀ᶠ N : ℕ in atTop, let k := order N
      ∀ q, 0 < q → q ≤ len k → ∀ L R : Finset ℕ,
        L.card = width k → R.card = width k → ¬ rectangleAt A N q L R := by
  filter_upwards [order_tends.eventually (enough_space ha),order_tends.eventually
    (eventually_ge_atTop 1600),weighed (by positivity : 0 < 4*A)] with N hs hk hw
  intro k q hq hq' L R hl hr hf
  let h := width k
  let v := len k
  let F := free N h L R (shifts R q)
  have hp : 0 < h := width_pos _
  have h₁ : h ≤ N := (sizes (by unfold k;omega : 0 < k)).2.1.trans (Nat.log_le_self _ _)
  have h₂ (i) (hi : i ∈ L ×ˢ R) : (N:ℝ) < 4*A*(k:ℝ)^2*(v:ℝ)^3*F i := by
    obtain ⟨⟨ht,hu⟩,he,_⟩ := endpoints hf hi
    have hm := Nat.cast_le (α := ℝ) |>.mpr (remaining hf hq hr hi)
    push_cast at hm
    have hb := row_bill (T := shifts R q) hk (fun _ hj => (endpoints hf hj).1.2) hl hr hi
    have hg := hw _ ht hu
    have ha' : 0 ≤ A*(k:ℝ)^2*(v:ℝ)^3 := by positivity
    unfold F h v k at *
    linarith only [he,hg,mul_le_mul_of_nonneg_left hm ha',
      mul_le_mul_of_nonneg_left hb ha']
  have ht := sum_lt_sum_of_nonempty (card_pos.mp (by rw [card_product,hl,hr];exact Nat.mul_pos hp hp
    : 0 < (L ×ˢ R).card)) h₂
  rw [sum_const,nsmul_eq_mul,card_product,hl,hr,Nat.cast_mul,← sq,← mul_sum,
    ← Nat.cast_sum] at ht
  have hu : ((↑(∑ i ∈ L ×ˢ R, F i : ℕ)):ℝ) * h ≤ 20*N*(v:ℝ) := by
    exact_mod_cast (pack_total hf hq h₁).trans (Nat.mul_le_mul_left (20*N) hq')
  change 80*A*(k:ℝ)^2*(v:ℝ)^4 ≤ (h:ℝ)^3 at hs
  change (h:ℝ)^2*N < _ at ht
  linarith only [mul_le_mul_of_nonneg_right hs (Nat.cast_nonneg (α := ℝ) N),
    mul_lt_mul_of_pos_right ht (by positivity : (0:ℝ)<h),
    mul_le_mul_of_nonneg_left hu (by positivity : 0 ≤ A*(k:ℝ)^2*(v:ℝ)^3)]
end A239428.Valley

namespace A239428.Valley
open A239428.Grid A239428.Ramp OMA.S_oeis_a239428
open Finset Filter
open Triple (order order_tends depth)
open scoped Classical

theorem rare_poles {A : ℝ} (ha : 0 < A) :
    ∀ᶠ N : ℕ in atTop, ∀ q, 0 < q → q ≤ len (order N) →
      (poles A N q).card * saving (order N) < N := by
  filter_upwards [no_rectangle ha,order_tends.eventually (eventually_gt_atTop 0),
    eventually_gt_atTop 0,(root_tends.comp order_tends).eventually (eventually_ge_atTop 8)]
    with N hf hk hn hu
  intro q hq hq'
  by_contra! hd
  have hc : width (order N) * (6*saving (order N))^width (order N) ≤ N := by
    apply le_trans _ (capacity hn hk hu)
    exact Nat.mul_le_mul (width_le _) (Nat.pow_le_pow_right
      (by unfold saving;positivity) (width_le _))
  obtain ⟨L,R,hl,hr,he⟩ := rectangle hn (by unfold saving;positivity)
    (show poles A N q ⊆ Ioc N (2*N) from filter_subset ..) hd (width_pos _) hc
  exact hf q hq hq' L R hl hr he

theorem light {A : ℝ} (ha : 0 < A) :
    ∀ᶠ N : ℕ in atTop, let k := order N
      4*A*(k:ℝ)^2*len k*(↑(len k)+1) ≤ N := by
  filter_upwards [plain (by positivity : 0 < 8*A),
    order_tends.eventually (eventually_ge_atTop 1600)] with N hp hk
  intro k
  have hv : len k ≤ k := (Nat.le_self_pow (by decide : 3 ≠ 0) _).trans
    (sizes (show 0 < k by unfold k;omega)).1
  have hd : k ≤ depth k := by
    have := Triple.deep_enough hk
    unfold Triple.large at this
    unfold k
    omega
  have hh : (len k:ℝ) * (↑(len k)+1) ≤ k*(2*(depth k:ℝ)) := by
    have := len_pos k
    exact_mod_cast Nat.mul_le_mul hv (show len k+1 ≤ 2*depth k by omega)
  change 8*A*(k:ℝ)^3*depth k ≤ N at hp
  linarith only [hp,mul_le_mul_of_nonneg_left hh (by positivity : 0 ≤ A*(k:ℝ)^2)]

noncomputable def irregular (A : ℝ) (N : ℕ) :=
  (Ioc N (2*N)).filter fun n => a n ≤ 1 ∧ ∃ d, 1 ≤ d ∧ d ≤ len (order N) ∧
    (N:ℝ) < A*(order N:ℝ)^2*len (order N)*(ordered (n-d)).card

theorem shift_to_pole {A : ℝ} (ha : 0 < A) :
    ∀ᶠ N : ℕ in atTop, ∀ n ∈ irregular A N, N + len (order N) < n →
      ∃ q ∈ Icc 1 (len (order N)), n-q ∈ poles A N q := by
  filter_upwards [light ha] with N hp
  intro n hn hl
  obtain ⟨ht,he,d,hd,hu,hm⟩ := mem_filter.mp hn
  let v := len (order N)
  have hh := (mem_Ioc.mp ht).2
  obtain ⟨i,hi,hi'⟩ := low_tail (m := n-d) hd hu (by rwa [Nat.sub_add_cancel (by omega)])
  let q := d-i
  refine ⟨q,mem_Icc.mpr ⟨by unfold q;omega,by unfold q;omega⟩,
    mem_filter.mpr ⟨mem_Ioc.mpr ⟨by unfold q;omega,by omega⟩,?_,?_⟩⟩
  · have h₀ := Nat.cast_le (α := ℝ) |>.mpr hi'
    rw [show n-d+i=n-q by unfold q;omega] at h₀
    push_cast at h₀
    dsimp only at hp
    linarith only [hp,hm,mul_le_mul_of_nonneg_left h₀
      (show 0 ≤ A*(order N:ℝ)^2*len (order N) by positivity)]
  · rwa [Nat.sub_add_cancel (by unfold q;omega)]
end A239428.Valley

namespace A239428.Valley
open A239428.Grid OMA.S_oeis_a239428
open Finset Filter
open Triple (order order_tends)
open scoped Classical

theorem saving_le {N : ℕ} (hn : 0 < N) (hk : 0 < order N) : saving (order N) ≤ N :=
  (Nat.pow_le_pow_right (by decide : 0 < 2)
    ((Nat.div_le_self _ 2).trans ((Nat.le_self_pow (by decide : 4 ≠ 0) _).trans
      (root_low hk)))).trans (Nat.pow_log_le_self 2 hn.ne')

theorem rare {A : ℝ} (ha : 0 < A) :
    ∀ᶠ N : ℕ in atTop, (irregular A N).card * saving (order N) ≤ 2*len (order N)*N := by
  filter_upwards [shift_to_pole ha,rare_poles ha,order_tends.eventually
    (eventually_gt_atTop 0),eventually_gt_atTop 0] with N ht hp hk hn
  let v := len (order N)
  let F := fun q => (poles A N q).image (·+q)
  have hs : irregular A N ⊆ Ioc N (N+v) ∪ (Icc 1 v).biUnion F := by
    intro n h
    by_cases hl : N+v < n
    · obtain ⟨q,hq,he⟩ := ht _ h hl
      have hq' : q ≤ v := (mem_Icc.mp hq).2
      exact mem_union_right _ (mem_biUnion.mpr ⟨q,hq,
        mem_image.mpr ⟨n-q,he,Nat.sub_add_cancel (by omega)⟩⟩)
    · exact mem_union_left _ (mem_Ioc.mpr
        ⟨(mem_Ioc.mp (mem_filter.mp h).1).1,by omega⟩)
  have h₁ := (card_le_card hs).trans ((card_union_le ..).trans (Nat.add_le_add
    (le_refl _) card_biUnion_le))
  rw [Nat.card_Ioc,Nat.add_sub_cancel_left] at h₁
  have h₂ (q) (h : q ∈ Icc 1 v) : (F q).card*saving (order N) ≤ N :=
    (Nat.mul_le_mul_right _ card_image_le).trans
      (hp _ (mem_Icc.mp h).1 (mem_Icc.mp h).2).le
  have h₃ := sum_le_sum h₂
  rw [← sum_mul,sum_const,smul_eq_mul,Nat.card_Icc,Nat.add_sub_cancel] at h₃
  change (irregular A N).card * saving (order N) ≤ 2*v*N
  linarith only [h₃,Nat.mul_le_mul_right (saving (order N)) h₁,
    Nat.mul_le_mul_left v (saving_le hn hk)]

theorem alternative {A : ℝ} (ha : 0 < A) :
    ∀ᶠ N : ℕ in atTop, ∃ D ⊆ Ioc N (2*N),
      D.card * saving (order N) ≤ 2*len (order N)*N ∧
      ∀ n ∈ Ioc N (2*N), n ∉ D → a n ≤ 1 →
      ∀ d ∈ Icc 1 (len (order N)),
        A*(order N:ℝ)^2*len (order N)*(ordered (n-d)).card ≤ N := by
  filter_upwards [rare ha] with N hn
  refine ⟨irregular A N,filter_subset ..,hn,?_⟩
  intro n hn hh hc d hd
  by_contra! h
  exact hh (mem_filter.mpr ⟨hn,hc,d,(mem_Icc.mp hd).1,(mem_Icc.mp hd).2,h⟩)
end A239428.Valley

namespace A239428.Fan
open A239428.Ramp OMA.S_oeis_a239428
open Finset
open scoped Classical

abbrev Index := Σ _ : ℕ, Σ _ : ℕ, ℕ

def basket (n d : ℕ) (F : ℕ → Finset ℕ) : Finset Index :=
  (Icc 1 d).sigma (fun i => (range (d+1-i)).sigma (fun _ => F (n-i)))

def value (z : Index) := z.2.2-z.2.1

def weighted (n d : ℕ) (F : ℕ → Finset ℕ) :=
  ∑ i ∈ Icc 1 d, (d+1-i)*(F (n-i)).card

theorem basket_size (n d : ℕ) (F : ℕ → Finset ℕ) :
    (basket n d F).card = weighted n d F := by
  simp [basket,card_sigma,weighted]

noncomputable def profile (n d : ℕ) := weighted n d ends
noncomputable def cost (n d : ℕ) := weighted n d (fun m => thin m d)

theorem upper {n d : ℕ} (hd : d ≤ n) :
    (ordered (n-d)).card ≤ (d+1)*(ordered n).card + profile n d := by
  have he : (Valley.extended (n-d) d).card ≤ (d+1)*(ordered n).card := by
    unfold Valley.extended
    rw [Nat.sub_add_cancel hd]
    apply le_trans card_biUnion_le
    apply le_trans (sum_le_sum (fun i _ => card_image_le (s := ordered n) (f := fun x : ℕ => x-i)))
    rw [sum_const,smul_eq_mul,card_range]
  have hs : ordered (n-d) ⊆ Valley.extended (n-d) d ∪ (basket n d ends).image value := by
    intro x hx
    rcases mem_union.mp (Valley.cover (n-d) d hx) with h|h
    · exact mem_union_left _ h
    obtain ⟨⟨a,b⟩,hab,h⟩ := mem_biUnion.mp h
    have ht : a+b<d := (mem_filter.mp hab).2
    obtain ⟨y,hy,hx⟩ := mem_image.mp h
    apply mem_union_right
    let i := d-(a+b)
    refine mem_image.mpr ⟨⟨i,a,y⟩,mem_sigma.mpr ⟨mem_Icc.mpr
      ⟨by change 1 ≤ i;unfold i;omega,by change i ≤ d;unfold i;omega⟩,
      mem_sigma.mpr ⟨mem_range.mpr ?_,?_⟩⟩,hx⟩
    · change a < d+1-i
      unfold i
      omega
    · change y ∈ ends (n-i)
      rw [show n-i=n-d+a+b by unfold i;omega]
      exact hy
  exact (card_le_card hs).trans ((card_union_le ..).trans
    (Nat.add_le_add he (card_image_le.trans (basket_size ..).le)))

theorem criterion (h : ∀ n > 1000001, ∃ d ≤ n,
    2*(d+1)+profile n d < (ordered (n-d)).card) :
    (∀ n : ℕ, 9 < n → 0 < a n) ∧
    (∀ n : ℕ, 1 ≤ n → (a n = 1 ↔ n ∈ ([8, 10, 11, 26, 33, 50, 52] : List ℕ))) := by
  apply reduction.mpr
  intro n hn
  rcases le_or_gt n 1000001 with hi|hi
  · exact Seg.through_million hn hi
  obtain ⟨d,hd,he⟩ := h n hi
  by_contra! hc
  have ht := upper hd
  linarith only [ht,he,Nat.mul_le_mul_left (d+1) (ordered_small hc)]
end A239428.Fan

namespace A239428.Fan
open A239428.Ramp OMA.S_oeis_a239428
open Finset
open scoped Classical

theorem unique_end {d x y z : ℕ}
    (hx : endsAt x ∧ deep d x) (hy : endsAt y ∧ deep d y)
    (hh : z ≤ x ∧ x ≤ z+d) (hh' : z ≤ y ∧ y ≤ z+d) : x=y := by
  rcases lt_trichotomy x y with h|h|h
  · have := spacing hx.1 hy.2 h
    omega
  · exact h
  · have := spacing hy.1 hx.2 h
    omega

noncomputable def full (d m : ℕ) := thick m d

theorem trace_info {n d i a x : ℕ} (hd : d ≤ n)
    (hx : (⟨i,a,x⟩ : Index) ∈ basket n d (full d)) :
    x-a ∈ ordered (n-d) ∧
    (endsAt x ∧ deep d x) ∧ (x-a ≤ x ∧ x ≤ x-a+d) ∧
    (endsAt (n-i-x) ∧ deep d (n-i-x)) ∧
    (n-d-(x-a) ≤ n-i-x ∧ n-i-x ≤ n-d-(x-a)+d) ∧
    i+x ≤ n ∧ a ≤ x := by
  obtain ⟨hi,h⟩ := mem_sigma.mp hx
  obtain ⟨ha,h⟩ := mem_sigma.mp h
  change x ∈ thick (n-i) d at h
  obtain ⟨he,h₁,h₂⟩ := mem_filter.mp h
  obtain ⟨_,h₃,h₄⟩ := mem_filter.mp he
  have hi : 1 ≤ i ∧ i ≤ d := mem_Icc.mp hi
  have ha : a < d+1-i := mem_range.mp ha
  have ht := deep_gt h₁
  have hu := deep_gt h₂
  refine ⟨mem_ordered.mpr ⟨h₁ _ (by omega),?_⟩,⟨h₃,h₁⟩,⟨by omega,by omega⟩,
    ⟨h₄,h₂⟩,⟨by omega,by omega⟩,by omega,by omega⟩
  rw [show n-d-(x-a)=n-i-x-(d-i-a) by omega]
  exact h₂ _ (by omega)

theorem full_bound {n d : ℕ} (hd : d ≤ n) :
    weighted n d (full d) ≤ (ordered (n-d)).card := by
  rw [← basket_size]
  apply card_le_card_of_injOn value
  · rintro ⟨i,a,x⟩ hx
    exact (trace_info hd hx).1
  rintro ⟨i,a,x⟩ hx ⟨j,b,y⟩ hy he
  change x-a=y-b at he
  obtain ⟨_,hx,h₁,hx',h₂,h₃,h₄⟩ := trace_info hd hx
  obtain ⟨_,hy,g₁,hy',g₂,g₃,g₄⟩ := trace_info hd hy
  rw [he] at h₁ h₂
  have hu := unique_end hx hy h₁ g₁
  have hv := unique_end hx' hy' h₂ g₂
  have : a=b := by omega
  have : i=j := by omega
  subst y b j
  rfl

theorem lower {n d : ℕ} (hd : d ≤ n) :
    profile n d ≤ (ordered (n-d)).card + cost n d := by
  apply le_trans _ (Nat.add_le_add_right (full_bound hd) _)
  unfold profile cost weighted
  rw [← sum_add_distrib]
  apply sum_le_sum
  intro i hi
  have hs : ends (n-i) ⊆ full d (n-i) ∪ thin (n-i) d := by
    intro x hx
    simp only [full,thick,thin,mem_union,mem_filter,hx,true_and]
    tauto
  rw [← mul_add]
  exact Nat.mul_le_mul_left _ ((card_le_card hs).trans (card_union_le ..))
end A239428.Fan

namespace A239428.Fan
open OMA.S_oeis_a239428 A239428.Ramp
open Finset Filter
open Triple (order order_tends count)

theorem largest {n d : ℕ} (hd : 0 < d) :
    ∃ i ∈ Icc 1 d, cost n d ≤ d^2*(thin (n-i) d).card := by
  obtain ⟨i,hi,he⟩ := exists_max_image (Icc 1 d) (fun j => (thin (n-j) d).card)
    ⟨d,mem_Icc.mpr ⟨hd,le_rfl⟩⟩
  have ht (j) (hj : j ∈ Icc 1 d) :
      (d+1-j)*(thin (n-j) d).card ≤ d*(thin (n-i) d).card :=
    Nat.mul_le_mul (by have := mem_Icc.mp hj;omega) (he j hj)
  refine ⟨i,hi,(sum_le_sum ht).trans ?_⟩
  rw [sum_const,smul_eq_mul,Nat.card_Icc,Nat.add_sub_cancel,← mul_assoc,sq]

theorem small {A : ℝ} (ha : 0 < A) :
    ∀ᶠ n : ℕ in atTop, ∀ d : ℕ, d^4 ≤ order n →
      A * (order n:ℝ)^2 * cost n d ≤ n := by
  filter_upwards [Valley.scaled_thin ha,order_tends.eventually
    (eventually_ge_atTop 1600)] with n h hk
  intro d hd
  rcases Nat.eq_zero_or_pos d with he|he
  · simp [he,cost,weighted]
  obtain ⟨i,hi,h₁⟩ := largest (n := n) he
  have ht := Triple.radius_le hd
  have hv := (Nat.pow_le_pow_right he (by decide : 2 ≤ 4)).trans hd
  have hn := (Four.canonical hk ht).2
  have hi' := mem_Icc.mp hi
  have h₂ := h (d^2) d (n-i) hv ht (by
    rw [← pow_succ,← pow_mul,mul_comm 3 4,pow_mul]
    exact Nat.pow_le_pow_left hd _) (by omega) (by omega)
  rw [mul_assoc,Nat.cast_pow] at h₂
  exact le_trans (mul_le_mul_of_nonneg_left
    (show (cost n d:ℝ) ≤ (d:ℝ)^2*(thin (n-i) d).card by exact_mod_cast h₁) (by positivity)) h₂

theorem approx {A : ℝ} (ha : 0 < A) :
    ∀ᶠ n : ℕ in atTop, a n ≤ 1 → ∀ d : ℕ, d^4 ≤ order n →
      A * (order n:ℝ)^2 * |count (n-d) - profile n d| ≤ n := by
  filter_upwards [small ha,Triple.plain_small ha,order_tends.eventually
    (eventually_ge_atTop 1600)] with n h hp hk
  intro he d hd
  have hd' := Triple.radius_le hd
  have h₁ : d ≤ n := hd'.trans (Nat.log_le_self _ _)
  rcases le_total (count (n-d)) (profile n d) with hh|hh
  · rw [abs_of_nonpos (sub_nonpos.mpr hh)]
    have ht : (profile n d:ℝ) ≤ count (n-d)+cost n d := by unfold count;exact_mod_cast lower h₁
    exact (mul_le_mul_of_nonneg_left (by linarith : -(count (n-d)-profile n d) ≤ cost n d)
      (by positivity)).trans (h d hd)
  · rw [abs_of_nonneg (sub_nonneg.mpr hh)]
    have ht := upper h₁
    have hs : (ordered (n-d)).card ≤ (d+1)*2 + profile n d :=
      ht.trans (Nat.add_le_add_right (Nat.mul_le_mul_left _ (ordered_small he)) _)
    have hu : count (n-d) ≤ ((d:ℝ)+1)*2 + profile n d := by unfold count;exact_mod_cast hs
    have hr := Triple.deep_enough hk
    unfold Triple.large at hr
    have hv : (d:ℝ) ≤ Triple.depth (order n) := by exact_mod_cast (show d ≤ Triple.depth (order n) by omega)
    refine le_trans (mul_le_mul_of_nonneg_left ?_ (by positivity)) (hp d hd)
    linarith
end A239428.Fan

namespace A239428.Fan
open A239428.Ramp
open Finset

theorem hinge {a b c : ℕ} (hab : a ≤ b) (hbc : b ≤ c) (i : ℕ) :
    (c-a)*(b+1-i) ≤ (c-b)*(a+1-i) + (b-a)*(c+1-i) := by
  by_cases h : i ≤ b+1
  · have h₁ : (c-b)*(b+1-i) ≤ (c-b)*(a+1-i+(b-a)) :=
      Nat.mul_le_mul_left _ (by omega)
    have h₂ : (b-a)*((b+1-i)+(c-b)) = (b-a)*(c+1-i) := by congr 1; omega
    rw [show c-a=(c-b)+(b-a) by omega]
    linarith only [h₁,h₂]
  · rw [Nat.sub_eq_zero_of_le (by omega : b+1 ≤ i),mul_zero]
    exact Nat.zero_le _

theorem padded (n : ℕ) {d c : ℕ} (hd : d ≤ c) :
    profile n d = ∑ i ∈ Icc 1 c, (d+1-i)*(ends (n-i)).card := by
  apply sum_subset (Icc_subset_Icc_right hd)
  intro i hi hi'
  have := mem_Icc.mp hi
  rw [mem_Icc] at hi'
  rw [Nat.sub_eq_zero_of_le (by omega : d+1 ≤ i),zero_mul]

theorem convex (n : ℕ) {a b c : ℕ} (hab : a ≤ b) (hbc : b ≤ c) :
    (c-a)*profile n b ≤ (c-b)*profile n a + (b-a)*profile n c := by
  rw [padded n hbc,padded n (hab.trans hbc),padded n (le_refl c),
    mul_sum,mul_sum,mul_sum,← sum_add_distrib]
  apply sum_le_sum
  intro i _
  simp only [← mul_assoc,← add_mul]
  exact Nat.mul_le_mul_right _ (hinge hab hbc i)

theorem convex_real (n : ℕ) {a b c : ℕ} (hab : a ≤ b) (hbc : b ≤ c) :
    ((c:ℝ)-a)*profile n b ≤ ((c:ℝ)-b)*profile n a + ((b:ℝ)-a)*profile n c := by
  have ht := Nat.cast_le (α := ℝ) |>.mpr (convex n hab hbc)
  rwa [Nat.cast_mul,Nat.cast_add,Nat.cast_mul,Nat.cast_mul,Nat.cast_sub hab,
    Nat.cast_sub hbc,Nat.cast_sub (hab.trans hbc)] at ht
end A239428.Fan

namespace A239428.Fan
open OMA.S_oeis_a239428
open Finset Filter
open Triple (order count)

theorem chord {n u v w : ℕ} (hu : u ≤ v) (hv : v ≤ w) (hw : w ≤ n) :
    (w-u)*(ordered (n-v)).card ≤
      (w-v)*((ordered (n-u)).card+cost n u) +
      (v-u)*((ordered (n-w)).card+cost n w) +
      (w-u)*(v+1)*(ordered n).card := by
  have h₀ := Nat.mul_le_mul_left (w-u) (upper (hv.trans hw))
  have h₁ := Nat.mul_le_mul_left (w-v) (lower (hu.trans (hv.trans hw)))
  have h₂ := Nat.mul_le_mul_left (v-u) (lower hw)
  linarith only [h₀,h₁,h₂,convex n hu hv]

noncomputable def excess (n u v w : ℕ) :=
    ((w:ℝ)-u)*count (n-v)-((w:ℝ)-v)*count (n-u)-((v:ℝ)-u)*count (n-w)

theorem below_chord {A : ℝ} (ha : 0 < A) :
    ∀ᶠ n : ℕ in atTop, a n ≤ 1 → ∀ u v w : ℕ, u ≤ v → v ≤ w → w^4 ≤ order n →
      A*(order n:ℝ)^2*excess n u v w ≤ ((w:ℝ)-u)*n := by
  filter_upwards [approx (by positivity : 0 < 2*A)] with n h
  intro hn u v w hu hv hw
  have h₁ : (u:ℝ) ≤ v := by exact_mod_cast hu
  have h₂ : (v:ℝ) ≤ w := by exact_mod_cast hv
  let B := A*(order n:ℝ)^2
  have hb : 0 ≤ B := by unfold B;positivity
  have he (i : ℕ) (hi : i ≤ w) :
      -(n:ℝ) ≤ 2*B*(count (n-i)-profile n i) ∧ 2*B*(count (n-i)-profile n i) ≤ n := by
    rw [← abs_le,abs_mul,abs_of_nonneg (by positivity : 0 ≤ 2*B)]
    unfold B
    rw [← mul_assoc 2 A]
    exact h hn i ((Nat.pow_le_pow_left hi 4).trans hw)
  have he₁ := mul_le_mul_of_nonneg_left (he u (hu.trans hv)).1 (sub_nonneg.mpr h₂)
  have he₂ := mul_le_mul_of_nonneg_left (he v hv).2 (sub_nonneg.mpr (h₁.trans h₂))
  have he₃ := mul_le_mul_of_nonneg_left (he w le_rfl).1 (sub_nonneg.mpr h₁)
  change B * _ ≤ _
  unfold excess
  linarith only [he₁,he₂,he₃,mul_le_mul_of_nonneg_left (convex_real n hu hv) hb]
end A239428.Fan

namespace A239428.Valley
open A239428.Grid A239428.Translates
open Triple (order order_tends)
open Filter Finset

theorem square_exp {r : ℕ} (hr : 4 ≤ r) : r^2 ≤ 2^r := by
  induction r, hr using Nat.le_induction with
  | base => decide
  | succ r h ih =>
    rw [pow_succ 2]
    nlinarith

theorem power_saving (p : ℕ) : ∀ᶠ k : ℕ in atTop, 2*len k*k^(p+2) ≤ saving k := by
  filter_upwards [order_tends.eventually (eventually_ge_atTop (64*(p+4))),
    eventually_gt_atTop 0] with k hk hk'
  let r := order k / 4
  have hr : 16*(p+4) ≤ r := by unfold r;omega
  have ht : rank k ≤ 8*r := by unfold rank r;omega
  have hu : 2*(rank k*(p+4)) ≤ root k := by
    apply le_trans _ (square_exp (by omega : 4 ≤ r))
    linarith only [Nat.mul_le_mul_right (p+4) ht,Nat.mul_le_mul_left r hr]
  have hv : len k ≤ k := (Nat.le_self_pow (by decide : 3 ≠ 0) _).trans (sizes hk').1
  have hp : 2 ≤ 2^rank k := le_self_pow₀ (by decide) (rank_pos k).ne'
  calc
    _ ≤ 2^rank k * 2^rank k * (2^rank k)^(p+2) :=
      Nat.mul_le_mul (Nat.mul_le_mul hp (hv.trans (pow_rank k)))
        (Nat.pow_le_pow_left (pow_rank k) _)
    _ = 2^(rank k*(p+4)) := by rw [← pow_mul,← pow_add,← pow_add];ring_nf
    _ ≤ saving k := Nat.pow_le_pow_right (by decide) (by omega : rank k*(p+4) ≤ root k/2)

theorem fast_decay {A : ℝ} (ha : 0 < A) (p : ℕ) :
    ∀ᶠ k : ℕ in atTop, (irregular A (2^k)).card * k^(p+2) ≤ 2^k := by
  filter_upwards [(tendsto_pow_atTop_atTop_of_one_lt (by decide : 1 < (2:ℕ))).eventually
    (rare ha),power_saving p] with k hk hp
  rw [show order (2^k) = k from Nat.log_pow (by decide) k] at hk
  apply Nat.le_of_mul_le_mul_left _ (show 0 < 2*len k by have := len_pos k;positivity)
  linarith only [hk,Nat.mul_le_mul_left (irregular A (2^k)).card hp]
end A239428.Valley

namespace A239428.Valley
open Triple (order)
open Finset Filter
open scoped Classical

noncomputable def blockSum (A : ℝ) (p k : ℕ) :=
  ∑ n ∈ irregular A (2^k), (k:ℝ)^p / n

theorem blocks {A : ℝ} (ha : 0 < A) (p : ℕ) : Summable (blockSum A p) := by
  apply Summable.of_norm_bounded_eventually_nat
    (Real.summable_one_div_nat_pow.mpr (by decide : 1 < (2:ℕ)))
  filter_upwards [fast_decay ha p,eventually_gt_atTop 0] with k hk h
  rw [Real.norm_of_nonneg (show 0 ≤ blockSum A p k by
    exact sum_nonneg fun _ _ => by positivity)]
  let S := irregular A (2^k)
  calc
    _ ≤ ∑ _ ∈ S, (k:ℝ)^p / ↑(2^k:ℕ) := by
      apply sum_le_sum
      intro n hn
      have ht : 2^k < n := (mem_Ioc.mp (mem_filter.mp hn).1).1
      exact div_le_div_of_nonneg_left (by positivity) (by positivity) (by exact_mod_cast ht.le)
    _ ≤ _ := by
      rw [sum_const,nsmul_eq_mul,← mul_div_assoc,div_le_div_iff₀ (by positivity) (by positivity),one_mul,
        mul_assoc,← pow_add]
      exact_mod_cast hk

abbrev Site (A : ℝ) := Σ k : ℕ, ↥(irregular A (2^k))

theorem sites {A : ℝ} (ha : 0 < A) (p : ℕ) :
    Summable (fun z : Site A => (z.1:ℝ)^p / z.2.val) := by
  refine (summable_sigma_of_nonneg (fun _ => by positivity)).mpr ⟨fun _ => (hasSum_fintype _).summable,?_⟩
  have h (k : ℕ) : (∑' n : ↥(irregular A (2^k)), (k:ℝ)^p / n.val) = blockSum A p k := by
    simp only [tsum_fintype,← Finset.attach_eq_univ]
    exact sum_attach (irregular A (2^k)) (fun n => (k:ℝ)^p / n)
  simp only [h]
  exact blocks ha p

def level (n : ℕ) := order (n-1)
def rareSet (A : ℝ) : Set ℕ := {n | n ∈ irregular A (2^level n)}

theorem weighted_summable {A : ℝ} (ha : 0 < A) (p : ℕ) :
    Summable ((rareSet A).indicator fun n => (level n:ℝ)^p / n) := by
  let f := fun n : rareSet A => (⟨level n.val,n.val,n.property⟩ : Site A)
  have hf : Function.Injective f := by
    intro x y he
    exact Subtype.ext (congrArg (fun z : Site A => z.2.val) he)
  apply summable_subtype_iff_indicator.mp
  have h := (sites ha p).comp_injective hf
  simpa only [Function.comp_def, f] using h

theorem summable {A : ℝ} (ha : 0 < A) :
    Summable ((rareSet A).indicator fun n => 1/(n:ℝ)) := by
  simpa only [pow_zero] using weighted_summable ha 0
end A239428.Valley

namespace A239428.Valley
open Triple (order)
open OMA.S_oeis_a239428
open Finset Filter
open scoped Classical

theorem outside {A : ℝ} {n : ℕ} (hn : 1 < n) (hc : a n ≤ 1) (hr : n ∉ rareSet A) :
    ∀ d ∈ Icc 1 (len (level n)),
      A*(level n:ℝ)^2*len (level n)*(ordered (n-d)).card ≤ n := by
  have h₁ : 2^(level n) ≤ n-1 := Nat.pow_log_le_self 2 (by omega)
  have h₂ : n-1 < 2^(level n+1) := Nat.lt_pow_succ_log_self (by decide) _
  rw [pow_succ] at h₂
  have hh : order (2^level n)=level n := Nat.log_pow (by decide) _
  intro d hd
  by_contra! h
  apply hr
  simp only [rareSet,Set.mem_ofPred_eq]
  refine mem_filter.mpr ⟨mem_Ioc.mpr ⟨by omega,by omega⟩,hc,d,(mem_Icc.mp hd).1,?_,?_⟩
  · rw [hh]
    exact (mem_Icc.mp hd).2
  · rw [hh]
    exact lt_trans (by exact_mod_cast (show 2^level n < n by omega)) h

theorem reciprocal_alternative {A : ℝ} (ha : 0 < A) :
    ∃ D : Set ℕ, (∀ p : ℕ, Summable (D.indicator fun n => (level n:ℝ)^p / n)) ∧
      (∀ n ∈ D, a n ≤ 1) ∧ ∀ n > 1, n ∉ D → a n ≤ 1 →
      ∀ d ∈ Icc 1 (len (level n)),
        A*(level n:ℝ)^2*len (level n)*(ordered (n-d)).card ≤ n := by
  refine ⟨rareSet A,weighted_summable ha,?_,fun _ hn hr hc => outside hn hc hr⟩
  intro n hn
  simp only [rareSet,Set.mem_ofPred_eq] at hn
  exact (mem_filter.mp hn).2.1

theorem if_windows {A : ℝ} (ha : 0 < A)
    (h : ∀ᶠ n : ℕ in atTop, ∃ d ∈ Icc 1 (len (level n)),
      (n:ℝ) < A*(level n:ℝ)^2*len (level n)*(ordered (n-d)).card) (p : ℕ) :
    Summable ({n : ℕ | a n ≤ 1}.indicator fun n => (level n:ℝ)^p / n) := by
  apply Summable.of_norm_bounded_eventually_nat (weighted_summable ha p)
  filter_upwards [h,eventually_gt_atTop 1] with n hw hn
  by_cases hc : a n ≤ 1
  · obtain ⟨d,hd,hg⟩ := hw
    have hr : n ∈ rareSet A := by
      by_contra he
      exact hg.not_ge (outside hn hc he d hd)
    rw [Set.indicator_of_mem (show n ∈ {j | a j ≤ 1} from hc),Set.indicator_of_mem hr,
      Real.norm_of_nonneg (by positivity)]
  · rw [Set.indicator_of_notMem (show n ∉ {j | a j ≤ 1} from hc),norm_zero]
    exact Set.indicator_nonneg (fun _ _ => by positivity) _
end A239428.Valley

namespace A239428.Search
open OMA.S_oeis_a239428 A239428.Sift A239428.Residues
open Triple (order depth base)
open Finset Filter
open Real (log)

def sieveSet (b k : ℕ) := (range (2*k)).filter (fun i => (b+1+i).Prime)

theorem counting (b k : ℕ) :
    Nat.primeCounting (b+2*k) = Nat.primeCounting b + (sieveSet b k).card := by
  unfold Nat.primeCounting Nat.primeCounting'
  rw [show b+2*k+1=b+1+2*k by omega,Nat.count_add,Nat.count_eq_card_filter_range _ (2*k)]
  rfl

theorem exclude {p b k : ℕ} (hp : p.Prime) (hb : p ≤ b) :
    (support (sieveSet b k) p).card+1 ≤ p := by
  let u := back p 0 ((b+1)%p)
  have hu : u < p := Nat.mod_lt _ hp.pos
  have he : u ∉ support (sieveSet b k) p := by
    intro h
    obtain ⟨x,hx,h⟩ := mem_image.mp h
    have hd : p ∣ b+1+x := by
      rw [Nat.dvd_iff_mod_eq_zero,Nat.add_mod,h]
      exact back_add hp.pos (Nat.mod_lt _ hp.pos)
    exact Nat.not_prime_of_dvd_of_lt hd hp.two_le (by omega) (mem_filter.mp hx).2
  have hs : insert u (support (sieveSet b k) p) ⊆ range p := by
    intro a ha
    rcases mem_insert.mp ha with h|h
    · exact mem_range.mpr (by omega)
    obtain ⟨i,_,rfl⟩ := mem_image.mp h
    exact mem_range.mpr (Nat.mod_lt _ hp.pos)
  have hh := card_le_card hs
  rwa [card_insert_of_notMem he,card_range] at hh

theorem uniform :
    ∃ D : ℕ, ∀ k b : ℕ, 1600 ≤ order k → k ≤ b →
      order k*(sieveSet b k).card ≤ D*k := by
  have h₀ := Triple.base_pos 8
  obtain ⟨D,hD⟩ := exists_nat_gt ((20480:ℝ)*(1+10*log 8)/base 8)
  rw [div_lt_iff₀ h₀] at hD
  refine ⟨D,?_⟩
  intro k b hk hb
  have h₁ : order k ≤ k := Nat.log_le_self _ _
  have h₂ := Triple.depth_pow (by omega : 0 < k)
  have h₃ := Triple.deep_enough hk
  unfold Triple.large at h₃
  let Y := depth (order k)
  have hy : 8 ≤ Y := by unfold Y;omega
  have hh : Y ≤ k := (Nat.le_self_pow (by decide : 80 ≠ 0) _).trans h₂
  have ht := Translates.general_bound (K := 8) (s := 1) (P := primes 8 Y)
    (X := 2*k) (A := sieveSet b k) le_rfl hy le_rfl (by decide) Subset.rfl
    (by simp;norm_num) (by
      rw [pow_one]
      exact (Nat.pow_le_pow_right (by omega : 0 < Y) (by decide : 40 ≤ 80)).trans
        (h₂.trans (by omega))) (filter_subset ..)
    (fun p h => exclude (prime_info.mp h).1 ((prime_info.mp h).2.2.trans (hh.trans hb)))
  simp only [Nat.cast_mul,Nat.cast_ofNat,pow_one] at ht
  have hl : (order k:ℝ) ≤ 320*log Y := Triple.depth_log hk
  have he : (order k:ℝ)*(sieveSet b k).card ≤ (D:ℝ)*k := by
    apply le_of_mul_le_mul_right _ h₀
    linarith only [ht,mul_le_mul_of_nonneg_right hD.le (Nat.cast_nonneg (α := ℝ) k),
      mul_le_mul_of_nonneg_right hl (show 0 ≤ (sieveSet b k).card * base 8 by positivity)]
  exact_mod_cast he
end A239428.Search

namespace A239428.Search
open OMA.S_oeis_a239428
open Triple (order order_tends)
open Filter Finset Topology
open Real (log)

theorem pnt_lower :
    ∀ᶠ n : ℕ in atTop, n ≤ 4*intervalCount n * order n := by
  have hl := Short.interval_rate (k := 1) (by decide)
  unfold Short.rate at hl
  simp only [one_mul,pow_one,Nat.cast_one] at hl
  filter_upwards [hl.eventually (lt_mem_nhds (show (1:ℝ)/2 < 1 by norm_num)),
    eventually_gt_atTop 0,order_tends.eventually (eventually_ge_atTop 1)] with n hh hn hk
  rw [lt_div_iff₀ (by positivity : (0:ℝ)<n)] at hh
  have ht := Nat.lt_pow_succ_log_self (by decide : 1 < 2) n
  have he := Real.log_le_log (by positivity : (0:ℝ)<n)
    (show (n:ℝ) ≤ (2:ℝ)^(order n+1) by exact_mod_cast ht.le)
  rw [Real.log_pow] at he
  have hm : (1:ℝ) ≤ order n := by exact_mod_cast hk
  rw [Nat.cast_add_one] at he
  have hg : log n ≤ 2*(order n:ℝ) := by
    linarith only [he,hm,mul_le_mul_of_nonneg_left Real.log_two_lt_d9.le
      (by positivity : (0:ℝ) ≤ order n + 1)]
  have : (n:ℝ) ≤ 4*(intervalCount n:ℝ)*order n := by
    linarith only [hh,mul_le_mul_of_nonneg_left hg (Nat.cast_nonneg (α := ℝ) (intervalCount n))]
  exact_mod_cast this

theorem first_size :
    ∀ᶠ n : ℕ in atTop, n ≤ 4*intervalCount n * order n ∧ n ≤ (intervalCount n)^2 := by
  filter_upwards [pnt_lower,order_tends.eventually Translates.rank_small,
    order_tends.eventually (eventually_ge_atTop 1),eventually_gt_atTop 0] with n hn hr hk hu
  have h₀ := Translates.size_lower hu hr
  have ht := Translates.rank_pos (order n)
  have h₁ : 16*(order n)^2 ≤ n := by
    apply le_trans _ h₀
    have := Nat.pow_le_pow_right hk (by decide : 2 ≤ 4)
    nlinarith
  refine ⟨hn,?_⟩
  apply Nat.le_of_mul_le_mul_left _ hu
  linarith only [Nat.pow_le_pow_left hn 2,Nat.mul_le_mul_right (intervalCount n ^ 2) h₁]

theorem distance :
    ∃ D : ℕ, ∀ n k g : ℕ, 1600 ≤ order g → k ≤ n/2 →
      intervalCount (n-k) + g ≤ intervalCount n → order g*g ≤ D*k := by
  obtain ⟨D,hD⟩ := uniform
  refine ⟨D,?_⟩
  intro n k g hg hk hh
  have he := interval_le_add (n-k) k
  rw [Nat.sub_add_cancel (by omega)] at he
  have h₀ : g ≤ k := by omega
  have ho : order g ≤ order k := Nat.log_mono_right h₀
  have hv := hD k (2*(n-k)) (hg.trans ho) (by omega)
  have ht := counting (2*(n-k)) k
  rw [show 2*(n-k)+2*k=2*n by omega] at ht
  have hm := Nat.monotone_primeCounting (Nat.sub_le n k)
  have h₁ := Nat.monotone_primeCounting (show n ≤ 2*n by omega)
  unfold intervalCount at hh
  exact (Nat.mul_le_mul ho (by omega : g ≤ (sieveSet (2*(n-k)) k).card)).trans hv
end A239428.Search

namespace A239428.Search
open OMA.S_oeis_a239428
open Triple (order order_tends)
open Finset Filter

theorem square_index {n r : ℕ} (hr : 0 < order r)
    (hn : n ≤ 4*intervalCount n * order n) (hs : n ≤ (intervalCount n)^2)
    (hp : intervalCount n ≤ 4*r^2) : n ≤ 192*r^2*order r := by
  have ht : n ≤ 2^(4+(order r+1)*4) := by
    have hu : r ≤ 2^(order r+1) := (Nat.lt_pow_succ_log_self (by decide) _).le
    apply le_trans (hs.trans (Nat.pow_le_pow_left
      (hp.trans (Nat.mul_le_mul_left 4 (Nat.pow_le_pow_left hu 2))) 2))
    rw [pow_add (2:ℕ) 4,pow_mul]
    exact le_of_eq (by ring)
  have hb := Nat.log_mono_right (b := 2) ht
  rw [Nat.log_pow (by decide)] at hb
  have hm : order n ≤ 12*order r := by unfold order at *;omega
  exact hn.trans ((Nat.mul_le_mul (Nat.mul_le_mul_left _ hp) hm).trans (by exact le_of_eq (by ring)))

theorem growth_clash {r n k C D : ℕ} (hr : 0 < r) (ho : 192*D^2*C^2 < order r)
    (hn : n ≤ 192*r^2*order r) (hk : k ≤ C*n.sqrt) (hg : order r*r ≤ D*k) :
    False := by
  have ht : k^2 ≤ C^2*n := by
    apply le_trans (Nat.pow_le_pow_left hk 2)
    rw [mul_pow,pow_two n.sqrt]
    exact Nat.mul_le_mul_left _ (Nat.sqrt_le _)
  have h₁ := Nat.pow_le_pow_left hg 2
  rw [mul_pow D] at h₁
  have h₂ := h₁.trans (Nat.mul_le_mul_left _ (ht.trans (Nat.mul_le_mul_left _ hn)))
  have hh : 0 < order r := by omega
  linarith only [h₂,Nat.mul_lt_mul_of_pos_right ho (show 0 < order r*r^2 by positivity)]

theorem legendre_of_sqrt (C : ℕ)
    (h : ∀ᶠ n : ℕ in atTop, ∃ k ∈ reps n, k ≤ C*n.sqrt) :
    ∀ᶠ r : ℕ in atTop, ∃ p, p.Prime ∧ r^2 < p ∧ p < (r+1)^2 := by
  obtain ⟨D,hD⟩ := distance
  obtain ⟨N,hN⟩ := eventually_atTop.mp (h.and first_size)
  filter_upwards [eventually_ge_atTop N,order_tends.eventually (eventually_ge_atTop 1600),
    order_tends.eventually (eventually_gt_atTop (192*D^2*C^2)),eventually_gt_atTop 0]
    with r hn hk ho hr
  obtain ⟨n,hn',he,hf⟩ := first_hit (r^2+2*r)
  obtain ⟨⟨k,hk',hl⟩,hs,hs'⟩ := hN n (by omega)
  obtain ⟨hi,_,hp⟩ := mem_filter.mp hk'
  obtain ⟨hi,hj⟩ := mem_Icc.mp hi
  have hu := square_index (r := r) (by omega) hs hs' (by rw [he];nlinarith)
  have hh : intervalCount n < intervalCount (n-k)+r := by
    by_contra! hx
    exact growth_clash hr ho hu hl (hD n k r hk hj hx)
  have ht := hf (n-k) (by omega)
  exact ⟨_,hp,by omega,by nlinarith⟩
end A239428.Search

namespace A239428.Search
open OMA.S_oeis_a239428
open Triple (order order_tends)
open Finset Filter

def wheel (r : ℕ) := ∏ p ∈ r.primesLE, p

theorem wheel_pos (r : ℕ) : 0 < wheel r :=
  prod_pos fun _ h => (Nat.mem_primesLE.mp h).2.pos

theorem composite {r p : ℕ} (hl : wheel r+2 ≤ p) (hu : p ≤ wheel r+r) :
    ¬ p.Prime := by
  let d := p-wheel r
  have hd : 2 ≤ d := by unfold d;omega
  have hv : d ≤ r := by unfold d;omega
  have hp : d.minFac.Prime := Nat.minFac_prime (by omega)
  have hx : d.minFac ≤ d := Nat.minFac_le (by omega)
  have ht : d.minFac ∣ wheel r := dvd_prod_of_mem (fun i => i)
    (Nat.mem_primesLE.mpr ⟨hx.trans hv,hp⟩)
  have hh : d.minFac ∣ p := by
    have he := dvd_add ht (Nat.minFac_dvd d)
    rwa [show wheel r+d=p by unfold d;omega] at he
  have := wheel_pos r
  exact Nat.not_prime_of_dvd_of_lt hh hp.two_le (by unfold d at *;omega)

theorem wheel_bound {n g : ℕ} (hg : 2 ≤ g) (hk : 1 ≤ order g)
    (hn : n ≤ (wheel (g+1)+(g+1))^2) :
    order n * order (order n) ≤ 32*(order g * g) := by
  let r := g+1
  have he : wheel r+r ≤ 2^(2*r+1) := by
    have hw : wheel r ≤ 4^r := primorial_le_four_pow r
    have hh : r ≤ 4^r := Nat.lt_two_pow_self.le.trans (Nat.pow_le_pow_left (by decide) _)
    rw [pow_succ,pow_mul,show (2:ℕ)^2=4 by decide]
    omega
  have hx := hn.trans (Nat.pow_le_pow_left he 2)
  rw [← pow_mul] at hx
  have h₀ := Nat.log_mono_right (b := 2) hx
  rw [Nat.log_pow (by decide)] at h₀
  have h₁ : order n ≤ 8*g := by unfold order;unfold r at h₀;omega
  have h₂ := Nat.log_mono_right (b := 2) h₁
  rw [show 8*g=g*2*2*2 by ring,Nat.log_mul_base (by decide) (by omega),
    Nat.log_mul_base (by decide) (by omega),Nat.log_mul_base (by decide) (by omega)] at h₂
  have h₃ : order (order n) ≤ 4*order g := by
    change order (order n) ≤ order g+1+1+1 at h₂
    omega
  exact (Nat.mul_le_mul h₁ h₃).trans (le_of_eq (by ring))
end A239428.Search

namespace A239428.Search
open OMA.S_oeis_a239428
open Triple (order order_tends)
open Finset Filter

theorem long_desert :
    ∃ B : ℕ, ∀ N : ℕ, ∃ n > N, ∀ k ≤ n/2, (intervalCount (n-k)).Prime →
      order n*order (order n) ≤ B*k := by
  obtain ⟨D,hD⟩ := distance
  obtain ⟨M,hM⟩ := eventually_atTop.mp first_size
  refine ⟨32*D,?_⟩
  intro N
  obtain ⟨g,ho,hg,hn,hm⟩ := ((order_tends.eventually (eventually_ge_atTop 1600)).and
    ((eventually_ge_atTop 2).and ((eventually_gt_atTop N).and (eventually_ge_atTop M)))).exists
  obtain ⟨n,hu,he,hf⟩ := first_hit (wheel (g+1)+(g+1))
  have hs := (hM n (by omega)).2
  rw [he] at hs
  have hh := wheel_bound hg (by omega : 1 ≤ order g) hs
  refine ⟨n,by omega,?_⟩
  intro k hk hp
  have hl : intervalCount (n-k) ≤ wheel (g+1)+(g+1) := by
    rcases Nat.eq_zero_or_pos k with h|h
    · simp [h,he]
    · exact (hf (n-k) (by omega)).le
  have h₁ : intervalCount (n-k)+g ≤ intervalCount n := by
    rw [he]
    by_contra! h
    exact composite (by omega) hl hp
  exact hh.trans ((Nat.mul_le_mul_left 32 (hD _ _ _ ho hk h₁)).trans_eq
    (mul_assoc _ _ _).symm)

theorem no_log_witness (C : ℕ) :
    ∀ N : ℕ, ∃ n > N, ∀ k ∈ reps n, C*order n < k := by
  obtain ⟨B,hB⟩ := long_desert
  have ht := (order_tends.comp order_tends).eventually (eventually_gt_atTop (B*C))
  obtain ⟨M,hM⟩ := eventually_atTop.mp (ht.and (order_tends.eventually (eventually_gt_atTop 0)))
  intro N
  obtain ⟨n,hn,hh⟩ := hB (M+N)
  obtain ⟨ho,hp⟩ := hM n (by omega)
  change B*C < order (order n) at ho
  refine ⟨n,by omega,?_⟩
  intro k hk
  obtain ⟨hi,_,h⟩ := mem_filter.mp hk
  have he := hh k (mem_Icc.mp hi).2 h
  by_contra! h
  linarith only [he,Nat.mul_le_mul_left B h,Nat.mul_lt_mul_of_pos_left ho hp]
end A239428.Search

namespace A239428.Search
open OMA.S_oeis_a239428
open Triple (order order_tends)
open Finset Filter

theorem interval_good :
    ∀ᶠ t : ℕ in atTop, ∃ x, t < x ∧ x ≤ 2*t ∧ (intervalCount x).Prime := by
  filter_upwards [Frequency.enough,eventually_gt_atTop 0] with t h ht
  have hc : 0 < (Sift.enters t).card := by
    by_contra! he
    rw [Nat.eq_zero_of_le_zero he,mul_zero] at h
    omega
  obtain ⟨x,hx⟩ := card_pos.mp hc
  obtain ⟨h₁,h₂,h₃,_⟩ := Sift.enter_info ht hx
  exact ⟨x,h₁,h₂,h₃⟩

theorem before {n : ℕ} (h : ∃ x, n/2 < x ∧ x ≤ 2*(n/2) ∧ (intervalCount x).Prime) :
    ∃ y, n/2 < y ∧ y ≤ n ∧ (intervalCount y).Prime ∧
      ∀ t, y < t → t ≤ n → ¬(intervalCount t).Prime := by
  obtain ⟨x,hl,hu,hx⟩ := h
  have ht : x ∈ good (n/2) n := mem_filter.mpr ⟨mem_Ioc.mpr ⟨hl,by omega⟩,hx⟩
  obtain ⟨y,hy,he⟩ := exists_max_image (good (n/2) n) id ⟨x,ht⟩
  obtain ⟨hy,hg⟩ := mem_filter.mp hy
  obtain ⟨h₁,h₂⟩ := mem_Ioc.mp hy
  refine ⟨y,h₁,h₂,hg,?_⟩
  intro t ht hu hh
  exact ht.not_ge (he t (mem_filter.mpr ⟨mem_Ioc.mpr ⟨by omega,hu⟩,hh⟩))

def Least (t s : ℕ) := s ∈ reps t ∧ ∀ k ∈ reps t, s ≤ k

theorem least_of_gap {n y s : ℕ} (hy : (intervalCount y).Prime)
    (he : ∀ t, y < t → t ≤ n → ¬(intervalCount t).Prime)
    (hl : s ≤ y) (hu : y+s ≤ n) (hs : (intervalCount s).Prime) : Least (y+s) s := by
  have := pos_of_good hs
  constructor
  · exact mem_filter.mpr ⟨mem_Icc.mpr ⟨by omega,by omega⟩,hs,by rwa [Nat.add_sub_cancel]⟩
  intro k hk
  by_contra! h
  exact he (y+s-k) (by omega) (by omega) (mem_filter.mp hk).2.2
end A239428.Search

namespace A239428.Search
open OMA.S_oeis_a239428
open Triple (order order_tends)
open Finset Filter

theorem least_family :
    ∃ B : ℕ, ∀ M : ℕ, ∃ y H : ℕ, M < y ∧ M ≤ H ∧
      (∀ s ≤ 2*H, (intervalCount s).Prime → Least (y+s) s) ∧
      ∀ s ∈ Ioc H (2*H), order (y+s)*order (order (y+s)) < B*s := by
  obtain ⟨D,hD⟩ := long_desert
  let B := 4*(D+1)
  have hb : 0 < B := by unfold B;omega
  refine ⟨B,?_⟩
  intro M
  obtain ⟨T,hT⟩ := eventually_atTop.mp interval_good
  obtain ⟨U,hU⟩ := eventually_atTop.mp ((order_tends.eventually (eventually_ge_atTop (B*M))).and
    ((order_tends.comp order_tends).eventually (eventually_ge_atTop 1)))
  obtain ⟨n,hn,he⟩ := hD (U+2*T+2*M)
  obtain ⟨hk,hl⟩ := hU n (by omega)
  change 1 ≤ order (order n) at hl
  let L := order n * order (order n)
  let H := L/B
  have hH : M ≤ H := by
    rw [show H=L/B from rfl,Nat.le_div_iff_mul_le hb,mul_comm M]
    exact hk.trans (Nat.le_mul_of_pos_right _ hl)
  obtain ⟨y,hy',hu,hy,hg⟩ := before (n := n) (hT _ (by omega))
  have hd : L ≤ D*(n-y) := he _ (by omega) (by rwa [show n-(n-y)=y by omega])
  have h₁ : B*H ≤ L := Nat.mul_div_le _ _
  have h₂ : y+2*H ≤ n := by
    have he' : B*(2*H) ≤ B*(n-y) := by
      unfold B at *
      linarith only [hd,h₁,Nat.zero_le (n-y),Nat.zero_le (D*(n-y))]
    have ht := Nat.le_of_mul_le_mul_left he' hb
    omega
  refine ⟨y,H,by omega,hH,fun s hs hp => least_of_gap hy hg (by omega) (by omega) hp,?_⟩
  intro s hs
  obtain ⟨hs,ht⟩ := mem_Ioc.mp hs
  have ho : order (y+s) ≤ order n := Nat.log_mono_right (by omega)
  have he : L < B*(H+1) := Nat.lt_mul_div_succ L hb
  exact lt_of_le_of_lt (Nat.mul_le_mul ho (Nat.log_mono_right (b := 2) ho))
    (he.trans_le (Nat.mul_le_mul_left B hs))

theorem fixed_least {s : ℕ} (hs : (intervalCount s).Prime) (M : ℕ) :
    ∃ n > M, Least n s := by
  obtain ⟨_,hh⟩ := least_family
  obtain ⟨y,H,hy,hH,he,_⟩ := hh (M+s)
  exact ⟨y+s,by omega,he s (by omega) hs⟩

theorem large_least :
    ∃ B : ℕ, ∀ M : ℕ, ∃ n > M, ∃ s, Least n s ∧ order n * order (order n) < B*s := by
  obtain ⟨B,hh⟩ := least_family
  obtain ⟨T,hT⟩ := eventually_atTop.mp interval_good
  refine ⟨B,?_⟩
  intro M
  obtain ⟨y,H,hy,hH,he,hg⟩ := hh (M+T)
  obtain ⟨s,hl,hu,hp⟩ := hT H (by omega)
  exact ⟨y+s,by omega,s,he s hu hp,hg s (mem_Ioc.mpr ⟨hl,hu⟩)⟩
end A239428.Search

namespace A239428.Scale
open OMA.S_oeis_a239428 Nat Finset

theorem half_mass {m n : ℕ} (hm : 32 ≤ m) (hn : 2^m ≤ n) :
    2^(m+1) < 64*(m+1)^2*(good 0 (n/2)).card := by
  let j := m/2
  have hj : 16 ≤ j := by unfold j; omega
  have he : 2*j ≤ m := by unfold j; omega
  have hu : m ≤ 2*j+1 := by unfold j; omega
  let b := 2^(2*j-9)
  have hb : 512*b = 2^(2*j) := by
    unfold b
    rw [show 512 = 2^9 by decide, ← pow_add, Nat.add_sub_of_le (by omega)]
  have hN := (Nat.pow_le_pow_right (by decide : 0 < 2) he).trans hn
  let R := (good 0 (n/2)).card
  have hs : 2^(2*j) ≤ 16*(2*j)^2*R := by
    have hd := dyadic_mass hj hb
    rw [hb] at hd
    apply le_trans hd
    apply Nat.mul_le_mul_left
    apply card_le_card
    intro k hk
    obtain ⟨h,hg⟩ := mem_filter.mp hk
    obtain ⟨hl,hr⟩ := mem_Ioc.mp h
    exact mem_filter.mpr ⟨mem_Ioc.mpr ⟨by omega,by omega⟩,hg⟩
  have hr : 0 < R := Nat.pos_of_mul_pos_left (lt_of_lt_of_le (by positivity) hs)
  calc
    _ ≤ 2^(2*j+2) := Nat.pow_le_pow_right (by decide) (by omega)
    _ = 4*2^(2*j) := by rw [pow_add]; ring
    _ ≤ 4*(16*(2*j)^2*R) := Nat.mul_le_mul_left _ hs
    _ = 64*(2*j)^2*R := by ring
    _ < 64*(m+1)^2*R := by gcongr; omega

end A239428.Scale

namespace A239428.Scale
open OMA.S_oeis_a239428 Nat Finset
open Triple (order order_tends)

def G (n i : ℕ) := F n i + 2^i

theorem quadratic {n : ℕ} (hm : 32 ≤ order n) :
    4^(order n+1) < 4096*(order n+1)^4*G n (order n+1) := by
  have hn : n ≠ 0 := by
    intro h
    simp [order,h] at hm
  have h := half_mass hm (pow_log_le_self 2 hn)
  have ht : (good 0 (n/2)).card^2 ≤ G n (order n+1) :=
    (top_sum (lt_pow_succ_log_self (by decide : 1 < 2) n)).trans (Nat.le_add_right _ _)
  calc
    _ = (2^(order n+1))^2 := by rw [← pow_mul, mul_comm, pow_mul]; rfl
    _ < (64*(order n+1)^2*(good 0 (n/2)).card)^2 := by gcongr
    _ = 4096*(order n+1)^4*(good 0 (n/2)).card^2 := by ring
    _ ≤ _ := Nat.mul_le_mul_left _ ht

theorem grow {n : ℕ} (ha : a n ≤ 1) {j : ℕ} {c : ℝ} (hc : 0 < c)
    (h : ∀ i < j, (G n (i+1) : ℝ) ≤ c * G n i) :
    (G n j : ℝ) ≤ 3*c^j := by
  induction j with
  | zero =>
    have hh := ordered_small ha
    simp [G,F]
    norm_cast
    omega
  | succ j ih =>
    apply (h j (by omega)).trans
    rw [pow_succ, ← mul_assoc, mul_comm _ c]
    exact mul_le_mul_of_nonneg_left (ih (fun i hi => h i (by omega))) hc.le

end A239428.Scale

namespace A239428.Scale
open OMA.S_oeis_a239428 Filter
open Triple (order order_tends)

theorem jump {n : ℕ} (hm : 32 ≤ order n) (ha : a n ≤ 1)
    {c : ℝ} (hc : 0 < c)
    (hp : 12288*((order n:ℝ)+1)^4*c^(order n+1) ≤ 4^(order n+1)) :
    ∃ i ≤ order n, c*G n i < (G n (i+1):ℝ) := by
  by_contra! h
  have hq : (4:ℝ)^(order n+1) < 4096*((order n:ℝ)+1)^4*G n (order n+1) := by
    exact_mod_cast quadratic hm
  apply hq.not_ge
  calc
    _ ≤ 4096*((order n:ℝ)+1)^4*(3*c^(order n+1)) :=
      mul_le_mul_of_nonneg_left (grow ha hc fun i hi => h i (by omega)) (by positivity)
    _ = 12288*((order n:ℝ)+1)^4*c^(order n+1) := by ring
    _ ≤ _ := hp

theorem factor {c : ℝ} (hc : 0 < c) (hc' : c < 4) :
    ∀ᶠ J : ℕ in atTop, 12288*(J:ℝ)^4*c^J ≤ 4^J := by
  have h := tendsto_pow_const_div_const_pow_of_one_lt 4 ((one_lt_div hc).mpr hc')
  filter_upwards [h.eventually (gt_mem_nhds (by norm_num : (0:ℝ) < 1/12288))] with J hJ
  rw [div_pow, div_div_eq_mul_div] at hJ
  have ht := (div_lt_iff₀ (by positivity : (0:ℝ) < 4^J)).mp hJ
  linarith

theorem eventual_jump {c : ℝ} (hc : 0 < c) (hc' : c < 4) :
    ∀ᶠ n : ℕ in atTop, a n ≤ 1 → ∃ i ≤ order n, c*G n i < (G n (i+1):ℝ) := by
  have ht : Tendsto (fun n => order n+1) atTop atTop :=
    tendsto_atTop_mono (fun n => Nat.le_succ (order n)) order_tends
  filter_upwards [order_tends.eventually (eventually_ge_atTop 32),
    ht.eventually (factor hc hc')] with n hn hp
  intro ha
  apply jump hn ha hc
  simpa using hp

end A239428.Scale

namespace A239428.Scale
open OMA.S_oeis_a239428
open Triple (order)

theorem three_step (J : ℕ) (hJ : 128 ≤ J) : 3*(J+1)^4 ≤ 4*J^4 := by
  obtain ⟨t,rfl⟩ := Nat.exists_eq_add_of_le hJ
  ring_nf
  gcongr <;> norm_num

theorem factor_three (J : ℕ) (hJ : 128 ≤ J) : 12288*J^4*3^J ≤ 4^J := by
  induction J, hJ using Nat.le_induction with
  | base => decide +kernel
  | succ J hJ ih =>
    calc
      _ = 12288*(3*(J+1)^4)*3^J := by rw [pow_succ 3]; ring
      _ ≤ 12288*(4*J^4)*3^J := by exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 12288 (three_step J hJ))
      _ = (12288*J^4*3^J)*4 := by ring
      _ ≤ _ := by rw [pow_succ 4]; exact Nat.mul_le_mul_right 4 ih

theorem triple_jump {n : ℕ} (hm : 127 ≤ order n) (ha : a n ≤ 1) :
    ∃ i ≤ order n, 3*F n i + 2^i < F n (i+1) := by
  obtain ⟨i,hi,h⟩ := jump (by omega : 32 ≤ order n) ha (by norm_num : (0:ℝ) < 3)
    (by exact_mod_cast factor_three (order n+1) (by omega))
  refine ⟨i,hi,?_⟩
  have h' : 3*G n i < G n (i+1) := by exact_mod_cast h
  unfold G at h'
  rw [pow_succ] at h'
  omega

end A239428.Scale

namespace A239428.Scale
open OMA.S_oeis_a239428 Filter
open Triple (order order_tends)

theorem margin_iteration {n : ℕ} (ha : a n ≤ 1) {j : ℕ} {B c : ℝ}
    (hb : 1 ≤ B) (hc : 2 ≤ c)
    (h : ∀ i < j, (F n (i+1):ℝ) ≤ c*F n i + (c-2)*B*2^i) :
    (F n j:ℝ)+B*2^j ≤ 3*B*c^j := by
  induction j with
  | zero =>
    have h₀ : F n 0 ≤ 2 := by simpa [F] using ordered_small ha
    have h' : (F n 0:ℝ) ≤ 2 := by exact_mod_cast h₀
    simp only [pow_zero,mul_one]
    linarith
  | succ j ih =>
    have hu := ih (fun i hi => h i (by omega))
    calc
      _ ≤ c*((F n j:ℝ)+B*2^j) := by rw [pow_succ]; linarith only [h j (by omega)]
      _ ≤ c*(3*B*c^j) := mul_le_mul_of_nonneg_left hu (by linarith)
      _ = _ := by rw [pow_succ]; ring

theorem margin {n : ℕ} (hm : 32 ≤ order n) (ha : a n ≤ 1)
    {c r : ℝ} (hc : 2 ≤ c) (hr : 1 ≤ r)
    (hp : 12288*((order n:ℝ)+1)^4*(c*r)^(order n+1) ≤ 4^(order n+1)) :
    ∃ i ≤ order n, c*F n i+(c-2)*r^(order n+1)*2^i < (F n (i+1):ℝ) := by
  by_contra! h
  have hq : (4:ℝ)^(order n+1) < 4096*((order n:ℝ)+1)^4*G n (order n+1) := by
    exact_mod_cast quadratic hm
  have hb := one_le_pow₀ hr (n := order n+1)
  have ht := margin_iteration ha hb hc (j := order n+1) fun i hi => h i (by omega)
  have hg : (G n (order n+1):ℝ) ≤ 3*r^(order n+1)*c^(order n+1) := by
    unfold G
    push_cast
    exact le_trans (add_le_add_right (le_mul_of_one_le_left (by positivity) hb) _) ht
  apply hq.not_ge
  calc
    _ ≤ 4096*((order n:ℝ)+1)^4*(3*r^(order n+1)*c^(order n+1)) :=
      mul_le_mul_of_nonneg_left hg (by positivity)
    _ = 12288*((order n:ℝ)+1)^4*(c*r)^(order n+1) := by rw [mul_pow]; ring
    _ ≤ _ := hp

end A239428.Scale

namespace A239428.Scale
open Finset Triple

def shell (n i : ℕ) := Ico (n+1-2^(i+1)) (n+1-2^i)

theorem mem_shell {n i m : ℕ} : m ∈ shell n i ↔ m+2^i ≤ n ∧ n < m+2*2^i := by
  rw [shell,mem_Ico,pow_succ]
  omega

theorem shell_size (n i : ℕ) : (shell n i).card ≤ 2^i := by
  rw [shell,Nat.card_Ico,pow_succ]
  omega

theorem split (n i : ℕ) :
    (F n (i+1):ℝ) = (∑ m ∈ shell n i, count m) + F n i := by
  have hd : Disjoint (shell n i) (Icc (n+1-2^i) n) := by
    simp only [disjoint_left,mem_shell,mem_Icc]
    intros
    omega
  have h : Icc (n+1-2^(i+1)) n = shell n i ∪ Icc (n+1-2^i) n := by
    ext m
    rw [mem_union,mem_shell,mem_Icc,mem_Icc,pow_succ]
    omega
  unfold F count
  rw [h,sum_union hd,Nat.cast_add,Nat.cast_sum]

theorem shift_le (n i : ℕ) :
    (∑ m ∈ shell n i, count (m+2^i)) ≤ (F n i:ℝ) := by
  have he : (shell n i).image (fun m => m+2^i) ⊆ Icc (n+1-2^i) n := by
    intro k hk
    obtain ⟨m,hm,rfl⟩ := mem_image.mp hk
    have := mem_shell.mp hm
    exact mem_Icc.mpr ⟨by omega,by omega⟩
  have hinj : Set.InjOn (fun m => m+2^i) ↑(shell n i) := fun _ _ _ _ h => Nat.add_right_cancel h
  rw [← sum_image (f := count) hinj]
  unfold F count
  rw [Nat.cast_sum]
  exact sum_le_sum_of_subset_of_nonneg he (fun _ _ _ => by positivity)

end A239428.Scale

namespace A239428.Scale
open Triple OMA.S_oeis_a239428 Filter Finset

theorem drop {n i : ℕ} {c B : ℝ} (hc : 2 ≤ c) (hb : 0 ≤ B)
    (h : c*F n i+(c-2)*B*2^i < (F n (i+1):ℝ)) :
    ∃ m ∈ shell n i, (c-1)*count (m+2^i)+(c-2)*B < count m := by
  by_contra! hh
  have ht := sum_le_sum hh
  rw [sum_add_distrib, ← mul_sum, sum_const, nsmul_eq_mul] at ht
  have hs : ((shell n i).card:ℝ) ≤ 2^i := by exact_mod_cast shell_size n i
  have hu := mul_le_mul_of_nonneg_left (shift_le n i) (show 0 ≤ c-1 by linarith)
  have hv := mul_le_mul_of_nonneg_right hs (mul_nonneg (sub_nonneg.mpr hc) hb)
  rw [split] at h
  linarith

theorem drops {c r : ℝ} (hc : 2 ≤ c) (hr : 1 ≤ r) (hcr : c*r < 4) :
    ∀ᶠ n : ℕ in atTop, a n ≤ 1 → ∃ i ≤ order n, ∃ m : ℕ,
      m+2^i ≤ n ∧ n < m+2*2^i ∧
      (c-1)*count (m+2^i)+(c-2)*r^(order n+1) < count m := by
  have ht : Tendsto (fun n => order n+1) atTop atTop :=
    tendsto_atTop_mono (fun n => Nat.le_succ (order n)) order_tends
  have hr' : 0 < r := by linarith
  have hc' : 0 < c := by linarith
  filter_upwards [order_tends.eventually (eventually_ge_atTop 32),
    ht.eventually (factor (mul_pos hc' hr') hcr)] with n hn hp
  intro ha
  obtain ⟨i,hi,h⟩ := margin hn ha hc hr (by simpa using hp)
  obtain ⟨m,hm,hh⟩ := drop hc (by positivity) h
  exact ⟨i,hi,m,(mem_shell.mp hm).1,(mem_shell.mp hm).2,hh⟩

end A239428.Scale

namespace A239428.Scale
open OMA.S_oeis_a239428 Nat Finset
open Triple (order)

theorem factor_ratio211 (J : ℕ) (hJ : 41 ≤ J) :
    8192*J^4*211^J ≤ 400^J := by
  induction J, hJ using Nat.le_induction with
  | base => decide +kernel
  | succ J hJ ih =>
    have hs : 211*(J+1)^4 ≤ 400*J^4 := by
      obtain ⟨t,rfl⟩ := Nat.exists_eq_add_of_le hJ
      ring_nf
      gcongr <;> norm_num
    calc
      _ = 8192*(211*(J+1)^4)*211^J := by rw [pow_succ 211];ring
      _ ≤ 8192*(400*J^4)*211^J := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hs)
      _ = (8192*J^4*211^J)*400 := by ring
      _ ≤ _ := by rw [pow_succ 400]; exact Nat.mul_le_mul_right _ ih

set_option maxRecDepth 4096 in
theorem middle_ratio211 : ∀ i : Fin 16,
    2*211^(i.val+24+1) < (estimate (i.val+24))^2*100^(i.val+24+1) := by
  decide +kernel

theorem low_ratio211 {m n : ℕ} (hn : 1000001 < n) (hp : 2^m ≤ n) (hm : m < 40) :
    2*211^(m+1) < (good 0 (n/2)).card^2*100^(m+1) := by
  by_cases hl : m ≤ 23
  · have hs : 12168 ≤ (good 0 (n/2)).card := by
      apply head_lower.trans
      apply card_le_card
      exact filter_subset_filter _ (Ioc_subset_Ioc_right (by omega))
    have h : ∀ j : Fin 24, 2*211^(j.val+1) < 12168^2*100^(j.val+1) := by decide +kernel
    exact lt_of_lt_of_le (h ⟨m,by omega⟩)
      (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left hs _))
  have h := middle_ratio211 ⟨m-24,by omega⟩
  dsimp only at h
  rw [Nat.sub_add_cancel (by omega : 24 ≤ m)] at h
  exact lt_of_lt_of_le h
    (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (estimate_lower (by omega) hp) _))

end A239428.Scale

namespace A239428.Scale
open OMA.S_oeis_a239428 Nat Finset
open Triple (order)

theorem high_ratio211 {m n : ℕ} (hm : 40 ≤ m) (hn : 2^m ≤ n) :
    2*211^(m+1) < (good 0 (n/2)).card^2*100^(m+1) := by
  let R := (good 0 (n/2)).card
  have hs : 4^(m+1) < 4096*(m+1)^4*R^2 := by
    calc
      _ = (2^(m+1))^2 := by rw [← pow_mul,mul_comm,pow_mul];rfl
      _ < (64*(m+1)^2*R)^2 := Nat.pow_lt_pow_left (half_mass (by omega) hn) (by decide)
      _ = _ := by ring
  apply lt_of_mul_lt_mul_left _ (by positivity : 0 ≤ 4096*(m+1)^4)
  calc
    _ = 8192*(m+1)^4*211^(m+1) := by ring
    _ ≤ 400^(m+1) := factor_ratio211 _ (by omega)
    _ = 4^(m+1)*100^(m+1) := by rw [← mul_pow];rfl
    _ < (4096*(m+1)^4*R^2)*100^(m+1) := Nat.mul_lt_mul_of_pos_right hs (by positivity)
    _ = _ := by unfold R;ring

theorem top_ratio211 {n : ℕ} (hn : 1000001 < n) :
    2*211^(order n+1) < F n (order n+1)*100^(order n+1) := by
  have ht := top_sum (lt_pow_succ_log_self (by decide : 1 < 2) n)
  have hp := pow_log_le_self 2 (by omega : n ≠ 0)
  apply lt_of_lt_of_le _ (Nat.mul_le_mul_right _ ht)
  rcases lt_or_ge (order n) 40 with hm|hm
  · exact low_ratio211 hn hp hm
  · exact high_ratio211 hm hp

theorem ratio211_iteration {n : ℕ} (ha : a n ≤ 1) {j : ℕ}
    (h : ∀ i < j, 100*F n (i+1) ≤ 211*F n i) :
    F n j*100^j ≤ 2*211^j := by
  induction j with
  | zero => simpa [F] using ordered_small ha
  | succ j ih =>
    have ht := Nat.mul_le_mul_right (100^j) (h j (by omega))
    have hs := Nat.mul_le_mul_left 211 (ih fun i hi => h i (by omega))
    rw [pow_succ 100,pow_succ 211]
    linarith only [ht,hs]

theorem ratio211_jump {n : ℕ} (hn : 1000001 < n) (ha : a n ≤ 1) :
    ∃ i ≤ order n, 211*F n i < 100*F n (i+1) := by
  by_contra! h
  exact (top_ratio211 hn).not_ge (ratio211_iteration ha (fun i hi => h i (by omega)))

end A239428.Scale

namespace A239428.Scale
open OMA.S_oeis_a239428 Triple

theorem ratio211_drop {n : ℕ} (hn : 1000001 < n) (ha : a n ≤ 1) :
    ∃ i ≤ order n, ∃ m ∈ shell n i, 111*(ordered (m+2^i)).card < 100*(ordered m).card := by
  obtain ⟨i,hi,h⟩ := ratio211_jump hn ha
  have h' : 211*(F n i:ℝ) < 100*F n (i+1) := by exact_mod_cast h
  obtain ⟨m,hm,ht⟩ := drop (n := n) (i := i) (by norm_num : (2:ℝ) ≤ 211/100)
    (by norm_num : (0:ℝ) ≤ 0) (by linarith)
  refine ⟨i,hi,m,hm,?_⟩
  have hu : 111*count (m+2^i) < 100*count m := by linarith
  unfold count at hu
  exact_mod_cast hu

theorem triple_drop {n : ℕ} (hn : 127 ≤ order n) (ha : a n ≤ 1) :
    ∃ i ≤ order n, ∃ m ∈ shell n i, 2*(ordered (m+2^i)).card + 1 < (ordered m).card := by
  obtain ⟨i,hi,h⟩ := triple_jump hn ha
  have h' : 3*(F n i:ℝ)+2^i < F n (i+1) := by exact_mod_cast h
  obtain ⟨m,hm,ht⟩ := drop (n := n) (i := i) (by norm_num : (2:ℝ) ≤ 3)
    (by norm_num : (0:ℝ) ≤ 1) (by linarith)
  refine ⟨i,hi,m,hm,?_⟩
  have hu : 2*count (m+2^i)+1 < count m := by linarith
  unfold count at hu
  exact_mod_cast hu

end A239428.Scale

namespace A239428.Scale
open OMA.S_oeis_a239428 Triple Lag

def abrupt (n : ℕ) : Prop :=
  (∃ i ≤ order n, 211*F n i < 100*F n (i+1)) ∧
  (127 ≤ order n → ∃ i ≤ order n, 3*F n i + 2^i < F n (i+1))

theorem obstruction {i : ℕ} (hi : 53 ≤ i) (ha : a i ≤ 1) :
    ∃ n > 1000001, abrupt n ∧
      (∀ d ≤ n, (ordered (n-d)).card ≤ 2*(d+1) + Fan.profile n d) ∧
      (∀ D, (pool n D).card ≤ 2) ∧
      ∀ d, 1 ≤ d → d + 53 ≤ n → 2 * (opposite n d).card < (same n d).card := by
  let T : Set ℕ := {v | ∃ k ≥ 53, (ordered k).card = v}
  have hm : (ordered i).card ∈ T := ⟨i,hi,rfl⟩
  let s := sInf T
  have hs : s ≤ 2 := (Nat.sInf_le hm).trans (ordered_small ha)
  have hmin : ∀ j ≥ 53, s ≤ (ordered j).card :=
    fun j hj => Nat.sInf_le (show (ordered j).card ∈ T from ⟨j,hj,rfl⟩)
  have hex : ∃ k, 53 ≤ k ∧ (ordered k).card = s := Nat.sInf_mem ⟨_,hm⟩
  let n := Nat.find hex
  have hn : 53 ≤ n ∧ (ordered n).card = s := Nat.find_spec hex
  have hbad : a n ≤ 1 := le_of_not_gt fun h => (ordered_large h).not_ge (hn.2.le.trans hs)
  have hl : 1000001 < n := lt_of_not_ge fun h => hbad.not_gt (Seg.through_million hn.1 h)
  refine ⟨n,hl,⟨ratio211_jump hl hbad,fun h => triple_jump h hbad⟩,?_,
    fun D => (Finset.card_le_card (pool_sub n D)).trans (hn.2.le.trans hs),?_⟩
  · intro d hd
    exact (Fan.upper hd).trans (Nat.add_le_add_right
      ((Nat.mul_le_mul_left _ (hn.2.le.trans hs)).trans_eq (mul_comm _ _)) _)
  intro d hd hu
  have hc : (ordered (n-d)).card ≠ s :=
    fun h => Nat.find_min hex (show n-d < n by omega) ⟨by omega,h⟩
  have h₁ := hmin (n-d) (by omega)
  have h₂ := hmin (n+d) (by omega)
  have h₃ := lag_diff (by omega : d ≤ n)
  omega

theorem criterion
    (h : ∀ n > 1000001, abrupt n →
      (∃ d ≤ n, 2*(d+1)+Fan.profile n d < (ordered (n-d)).card) ∨
      (∃ D, 2 < (pool n D).card) ∨
      ∃ d, 1 ≤ d ∧ d+53 ≤ n ∧ (same n d).card ≤ 2 * (opposite n d).card) :
    (∀ n : ℕ, 9 < n → 0 < a n) ∧
    (∀ n : ℕ, 1 ≤ n → (a n = 1 ↔ n ∈ ([8, 10, 11, 26, 33, 50, 52] : List ℕ))) := by
  apply reduction.mpr
  intro i hi
  by_contra! ha
  obtain ⟨n,hn,hj,hf,h₁,h₂⟩ := obstruction hi ha
  rcases h n hn hj with ⟨d,hd,he⟩ | ⟨D,hD⟩ | ⟨d,hd,hu,he⟩
  · exact he.not_ge (hf d hd)
  · exact hD.not_ge (h₁ D)
  · exact he.not_gt (h₂ d hd hu)

end A239428.Scale

namespace A239428.Scale
open Edge Finset

theorem reflection_bound (v : ℕ → ℤ) (n : ℕ) :
    2*(∑ j ∈ range (n+1), v j)^2 ≤
    ((n:ℤ)+1)*((∑ j ∈ range (n+1), (v j)^2) + conv v v n) := by
  have h := sq_sum_le_card_mul_sum_sq (s := range (n+1)) (f := fun j => v j+v (n-j))
  have hr (f : ℕ → ℤ) :
      (∑ j ∈ range (n+1), f (n-j)) = ∑ j ∈ range (n+1), f j := by
    simpa using sum_range_reflect f (n+1)
  have ht := hr (fun j => (v j)^2)
  simp only [add_sq,sum_add_distrib,card_range,Nat.cast_add,Nat.cast_one,hr v,ht,
    mul_assoc,← mul_sum] at h
  unfold conv
  linarith only [h]

end A239428.Scale

namespace A239428.Scale
open Edge Lag Finset

def moving (h x : ℕ) : ℤ := ∑ i ∈ range h, delay i Q x

theorem moving_left (h n : ℕ) (f : ℕ → ℤ) :
    conv (moving h) f n = ∑ i ∈ range h, conv (delay i Q) f n := by
  simp only [conv,moving,sum_mul]
  rw [sum_comm]

theorem moving_square {h n : ℕ} (hn : 2*h ≤ n) :
    conv (moving h) (moving h) n =
    ∑ i ∈ range h, ∑ j ∈ range h, ((ordered (n-i-j)).card:ℤ) := by
  rw [moving_left]
  apply sum_congr rfl
  intro i hi
  have hi' := mem_range.mp hi
  rw [conv_comm,moving_left]
  apply sum_congr rfl
  intro j hj
  have hj' := mem_range.mp hj
  have hq : Q 0 = 0 := by decide
  rw [← count_conv,← conv_delay hq Q i,show n-i-j+i=n-j by omega,conv_comm (delay i Q) Q,
    ← conv_delay hq (delay i Q) j,show n-j+j=n by omega]

theorem moving_bound {h n : ℕ} (hn : 2*h ≤ n) :
    2*(∑ j ∈ range (n+1), moving h j)^2 ≤
    ((n:ℤ)+1)*((∑ j ∈ range (n+1), (moving h j)^2) +
      ∑ i ∈ range h, ∑ j ∈ range h, ((ordered (n-i-j)).card:ℤ)) := by
  rw [← moving_square hn]
  exact reflection_bound _ _

end A239428.Scale

namespace A239428.Triangle
open Finset Lag Edge Scale

def T (h n : ℕ) := conv (moving h) (moving h) n
def U (h n : ℕ) := ∑ j ∈ range (n+1), moving h j ^ 2
def S (h n : ℕ) := ∑ j ∈ range (n+1), moving h j

theorem delayed {f : ℕ → ℤ} (hf : f 0 = 0) (g : ℕ → ℤ) (d n : ℕ) :
    conv (delay d f) g n = conv f g (n-d) := by
  rcases le_total d n with h|h
  · simpa only [Nat.sub_add_cancel h] using conv_delay hf g d (n-d)
  rw [Nat.sub_eq_zero_of_le h]
  have hz : conv f g 0 = 0 := by simp [conv,hf]
  rw [hz]
  apply sum_eq_zero
  intro i hi
  have := mem_range.mp hi
  simp [delay,show i-d=0 by omega,hf]

theorem table (h n : ℕ) : T h n =
    ∑ i ∈ range h, ∑ j ∈ range h, ((ordered (n-i-j)).card:ℤ) := by
  rw [T,moving_left]
  apply sum_congr rfl
  intro i hi
  have hq : Q 0 = 0 := by decide
  rw [delayed hq,conv_comm,moving_left]
  apply sum_congr rfl
  intro j hj
  rw [delayed hq, count_conv]

theorem nonneg (h n : ℕ) : 0 ≤ T h n := by
  rw [table]
  positivity

theorem one (n : ℕ) : T 1 n = (ordered n).card := by simp [table]

theorem double (h n : ℕ) :
    T (2*h) n = T h n + 2*T h (n-h) + T h (n-2*h) := by
  simp only [two_mul,table,sum_range_add,sum_add_distrib]
  have h₁ (i j : ℕ) : n-(h+i)-j = n-h-i-j := by omega
  have h₂ (i j : ℕ) : n-i-(h+j) = n-h-i-j := by omega
  have h₃ (i j : ℕ) : n-h-i-(h+j) = n-(h+h)-i-j := by omega
  simp only [h₁,h₂,h₃]
  ring

end A239428.Triangle

namespace A239428.Triangle
open Finset Lag Edge Scale

theorem U_mono (h : ℕ) {m n : ℕ} (hm : m ≤ n) : U h m ≤ U h n :=
  sum_le_sum_of_subset_of_nonneg (range_mono (by omega)) (fun _ _ _ => sq_nonneg _)

theorem upper (h n : ℕ) : T h n ≤ U h n := by
  have hr : (∑ j ∈ range (n+1), (moving h (n-j))^2) = U h n := by
    simpa [U] using sum_range_reflect (fun j => (moving h j)^2) (n+1)
  have hs : ∀ j ∈ range (n+1), 2*(moving h j*moving h (n-j)) ≤
      (moving h j)^2+(moving h (n-j))^2 := by
    intro j hj
    linarith only [sq_nonneg (moving h j-moving h (n-j))]
  have ht := sum_le_sum hs
  rw [← mul_sum,sum_add_distrib,hr] at ht
  change 2*T h n ≤ U h n + U h n at ht
  omega

theorem bound (h n : ℕ) : T (2*h) n ≤ T h n + 3*U h n := by
  rw [double]
  have hh := (upper h (n-h)).trans (U_mono h (Nat.sub_le ..))
  have hh' := (upper h (n-2*h)).trans (U_mono h (Nat.sub_le ..))
  omega

theorem lower (h n : ℕ) : 2*(S h n)^2 ≤ ((n:ℤ)+1)*(U h n+T h n) :=
  reflection_bound _ _

theorem variance {a b : ℤ} (hb : 0 < b) (ha : b ≤ a)
    {h n : ℕ} (hj : a*T h n < b*T (2*h) n) :
    2*(a-b)*(S h n)^2 < (a+2*b)*((n:ℤ)+1)*U h n := by
  have hs : (a-b)*T h n < 3*b*U h n := by
    linarith only [hj,mul_le_mul_of_nonneg_left (bound h n) hb.le]
  linarith only [mul_le_mul_of_nonneg_left (lower h n) (sub_nonneg.mpr ha),
    mul_lt_mul_of_pos_left hs (by positivity : 0 < (n:ℤ)+1)]

theorem tame {h n : ℕ} (hv : 10*((n:ℤ)+1)*U h n ≤ 11*(S h n)^2) :
    3*T (2*h) n ≤ 14*T h n := by
  by_contra! hf
  linarith only [hv,variance (by decide : (0:ℤ)<3) (by decide : (3:ℤ)≤14) hf]

end A239428.Triangle

namespace A239428.Triangle
open Finset Lag Edge Scale

theorem row {n h i : ℕ} (hn : n < h) (hi : i ≤ n/2) :
    (∑ k ∈ range (n/2+1), ((ordered k).card:ℤ)) ≤
      ∑ j ∈ range h, ((ordered (n-i-j)).card:ℤ) := by
  let I := range (n/2+1)
  let f := fun k => n-i-k
  have hf : I.image f ⊆ range h := by
    intro x hx
    obtain ⟨k,hk,rfl⟩ := mem_image.mp hx
    rw [mem_range]
    unfold f
    omega
  have hinj : Set.InjOn f ↑I := by
    intro x hx y hy he
    have h₁ : x < n/2+1 := mem_range.mp hx
    have h₂ : y < n/2+1 := mem_range.mp hy
    unfold f at he
    omega
  apply le_trans _ (sum_le_sum_of_subset_of_nonneg hf (fun _ _ _ => by positivity))
  rw [sum_image hinj]
  apply le_of_eq
  apply sum_congr rfl
  intro k hk
  have := mem_range.mp hk
  rw [show n-i-f k=k by unfold f;omega]

theorem top {n h : ℕ} (hn : n < h) :
    (n/2+1:ℕ)*((good 0 (n/4)).card:ℤ)^2 ≤ T h n := by
  let j := Nat.log 2 (n/2)+1
  have hj : n/2 < 2^j := Nat.lt_pow_succ_log_self (by decide) _
  have hl := top_sum hj
  rw [Nat.div_div_eq_div_mul,show 2*2 = 4 by rfl,F,Nat.sub_eq_zero_of_le hj,
    show Icc 0 (n/2)=range (n/2+1) by ext; simp only [mem_Icc,mem_range];omega] at hl
  have he : ((good 0 (n/4)).card:ℤ)^2 ≤
      ∑ k ∈ range (n/2+1), ((ordered k).card:ℤ) := by exact_mod_cast hl
  rw [table]
  have hs : range (n/2+1) ⊆ range h := range_mono (by omega)
  apply le_trans _ (sum_le_sum_of_subset_of_nonneg hs (fun _ _ _ => by positivity))
  have ht := sum_le_sum (s := range (n/2+1)) (fun i hi =>
    he.trans (row hn (show i ≤ n/2 by have := mem_range.mp hi;omega)))
  simpa only [sum_const,card_range,nsmul_eq_mul] using ht

end A239428.Triangle

namespace A239428.Triangle
open Finset Lag Edge Scale

theorem mass {m n : ℕ} (hm : 33 ≤ m) (hn : 2^m ≤ n) (hn' : n < 2^(m+1)) :
    (8:ℤ)^(m+1) < 65536*((m:ℤ)+1)^4*T (2^(m+1)) n := by
  have hn₂ : 2^(m-1) ≤ n/2 := by
    rw [Nat.le_div_iff_mul_le (by decide),← pow_succ, Nat.sub_add_cancel (by omega)]
    exact hn
  have hh := half_mass (by omega : 32 ≤ m-1) hn₂
  rw [Nat.sub_add_cancel (by omega),Nat.div_div_eq_div_mul] at hh
  let R := (good 0 (n/4)).card
  have hs : (2:ℤ)^m < 64*((m:ℤ)+1)^2*R := by
    exact_mod_cast lt_of_lt_of_le hh (show 64*m^2*R ≤ 64*(m+1)^2*R by gcongr;omega)
  have hu : (2:ℤ)^m ≤ 2*((n/2+1:ℕ):ℤ) := by exact_mod_cast (show 2^m ≤ 2*(n/2+1) by omega)
  calc
    _ = 8*(2:ℤ)^m*((2:ℤ)^m)^2 := by
      rw [pow_succ,show (8:ℤ) = 2^3 by rfl,← pow_mul,mul_comm 3,pow_mul]
      ring
    _ < 8*(2:ℤ)^m*(64*((m:ℤ)+1)^2*R)^2 := by gcongr
    _ ≤ 8*(2*((n/2+1:ℕ):ℤ))*(64*((m:ℤ)+1)^2*R)^2 := by gcongr
    _ = 65536*((m:ℤ)+1)^4*(((n/2+1:ℕ):ℤ)*(R:ℤ)^2) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (top hn') (by positivity)

end A239428.Triangle

namespace A239428.Triangle
open Finset Lag Edge Scale OMA.S_oeis_a239428
open Triple (order)

theorem six (J : ℕ) (hJ : 128 ≤ J) : (262144:ℤ)*(J:ℤ)^4*6^J ≤ 8^J := by
  suffices 262144*J^4*6^J ≤ 8^J by exact_mod_cast this
  induction J, hJ using Nat.le_induction with
  | base => decide +kernel
  | succ J hJ ih =>
    have hs : 6*(J+1)^4 ≤ 8*J^4 := by
      obtain ⟨t,rfl⟩ := Nat.exists_eq_add_of_le hJ
      ring_nf
      gcongr <;> norm_num
    calc
      _ = 262144*(6*(J+1)^4)*6^J := by rw [pow_succ 6];ring
      _ ≤ 262144*(8*J^4)*6^J := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hs)
      _ = (262144*J^4*6^J)*8 := by ring
      _ ≤ _ := by rw [pow_succ 8]; exact Nat.mul_le_mul_right _ ih

def surge (n h : ℕ) := 6*T h n + 4*(h:ℤ)^2 < T (2*h) n

theorem iterate {n : ℕ} (ha : a n ≤ 1) {J : ℕ} (h : ∀ i < J, ¬surge n (2^i)) :
    T (2^J) n + 2*((2:ℤ)^J)^2 ≤ 4*6^J := by
  induction J with
  | zero =>
    have hs : ((ordered n).card:ℤ) ≤ 2 := by exact_mod_cast ordered_small ha
    rw [pow_zero,one,pow_zero,pow_zero]
    linarith
  | succ J ih =>
    have ht := ih (fun i hi => h i (by omega))
    have hu := h J (by omega)
    unfold surge at hu
    push_cast at hu
    rw [pow_succ' (2:ℕ) J,pow_succ (2:ℤ) J,pow_succ (6:ℤ) J]
    linarith

theorem jump {n : ℕ} (hn : 127 ≤ order n) (ha : a n ≤ 1) :
    ∃ i ≤ order n, surge n (2^i) := by
  have hp : 2^order n ≤ n := Nat.pow_log_le_self 2 (by
    rintro rfl
    simp [order] at hn)
  have hq := mass (by omega : 33 ≤ order n) hp
    (Nat.lt_pow_succ_log_self (by decide) n)
  have hs := six (order n+1) (by omega)
  push_cast at hs
  by_contra! h
  have ht := iterate ha (J := order n+1) (fun i hi => h i (by omega))
  have hu : T (2^(order n+1)) n ≤ 4*6^(order n+1) :=
    (le_add_of_nonneg_right (by positivity)).trans ht
  linarith only [hq,hs,mul_le_mul_of_nonneg_left hu
    (by positivity : (0:ℤ) ≤ 65536*((order n:ℤ)+1)^4)]

end A239428.Triangle

namespace A239428.Triangle
open Finset Lag Edge Scale OMA.S_oeis_a239428
open Triple (order)

theorem surge_variance {h n : ℕ} (hj : surge n h) :
    5*(S h n)^2 + 2*((n:ℤ)+1)*h^2 < 4*((n:ℤ)+1)*U h n := by
  unfold surge at hj
  have hs : 5*T h n + 4*(h:ℤ)^2 < 3*U h n := by linarith only [hj,bound h n]
  linarith only [lower h n,mul_lt_mul_of_pos_left hs (by positivity : 0 < (n:ℤ)+1)]

theorem surge_offset {h n : ℕ} (hj : surge n h) :
    ∃ d ∈ ({h,2*h} : Finset ℕ), 5*T h n + 4*(h:ℤ)^2 < 3*T h (n-d) := by
  unfold surge at hj
  rw [double] at hj
  by_cases ht : 5*T h n + 4*(h:ℤ)^2 < 3*T h (n-h)
  · exact ⟨_,mem_insert_self ..,ht⟩
  exact ⟨2*h,by simp,by linarith⟩

theorem wide_jump {n : ℕ} (hn : 127 ≤ order n) (ha : a n ≤ 1) :
    ∃ h ≤ n, 0 < h ∧ surge n h ∧
      5*(S h n)^2 + 2*((n:ℤ)+1)*h^2 < 4*((n:ℤ)+1)*U h n ∧
      (∃ d ∈ ({h,2*h} : Finset ℕ), 5*T h n + 4*(h:ℤ)^2 < 3*T h (n-d)) := by
  obtain ⟨i,hi,hj⟩ := jump hn ha
  have hp : 2^order n ≤ n := Nat.pow_log_le_self 2 (by rintro rfl; simp [order] at hn)
  exact ⟨2^i,(Nat.pow_le_pow_right (by decide) hi).trans hp,by positivity,hj,
    surge_variance hj,surge_offset hj⟩

end A239428.Triangle

namespace A239428.Runs
open Finset Ramp OMA.S_oeis_a239428
open scoped Classical

noncomputable def sites (n i : ℕ) :=
  if i = 0 then ordered n else ends (n-i)

noncomputable def choices (m t x : ℕ) :=
  (range (t+1)).filter fun a =>
    deep a x ∧ deep (t-a) (m-x) ∧ (a=t ∨ endsAt x)

abbrev Entry := Σ _ : ℕ, Σ _ : ℕ, ℕ

noncomputable def records (n d : ℕ) : Finset Entry :=
  (range (d+1)).sigma fun i =>
    (sites n i).sigma fun x => choices (n-i) (d-i) x

def start (e : Entry) := e.2.1-e.2.2

theorem mem_sites {n i x : ℕ} :
    x ∈ sites n i ↔ x ∈ ordered (n-i) ∧
      (i=0 ∨ endsAt x ∧ endsAt (n-i-x)) := by
  by_cases hi : i=0 <;> simp [sites,hi,ends]

theorem mem_choices {m t x a : ℕ} :
    a ∈ choices m t x ↔
      a ≤ t ∧ deep a x ∧ deep (t-a) (m-x) ∧ (a=t ∨ endsAt x) := by
  simp [choices]

theorem mem_records {n d i x a : ℕ} :
    (⟨i,x,a⟩ : Entry) ∈ records n d ↔
      i ≤ d ∧ x ∈ sites n i ∧ a ∈ choices (n-i) (d-i) x := by
  simp [records]

theorem deep_of_forward {x a : ℕ} (h : ∀ j ≤ a, (intervalCount (x+j)).Prime) :
    deep a (x+a) := by
  intro i hi
  rw [show x+a-i=x+(a-i) by omega]
  exact h _ (by omega)

theorem unique_advance {x y a b t : ℕ}
    (hx : deep a x) (hy : deep b y) (he : x-a=y-b)
    (ha : a ≤ t) (hb : b ≤ t) (hx' : a=t ∨ endsAt x) (hy' : b=t ∨ endsAt y) :
    x=y ∧ a=b := by
  have := deep_gt hx
  have := deep_gt hy
  rcases lt_trichotomy x y with h | h | h
  · have := spacing (hx'.resolve_left (by omega)) hy h
    omega
  · omega
  · have := spacing (hy'.resolve_left (by omega)) hx h
    omega

end A239428.Runs

namespace A239428.Runs
open Finset Ramp OMA.S_oeis_a239428
open scoped Classical

theorem record_info {n d i x a : ℕ} (h : (⟨i,x,a⟩ : Entry) ∈ records n d) :
    i ≤ d ∧ a ≤ d-i ∧ deep a x ∧ deep (d-i-a) (n-i-x) ∧
      (a=d ∨ endsAt x) ∧ (d-i-a=d-a ∨ endsAt (n-i-x)) := by
  obtain ⟨hi,hx,ha⟩ := mem_records.mp h
  obtain ⟨hl,h₁,h₂,h₃⟩ := mem_choices.mp ha
  refine ⟨hi,hl,h₁,h₂,?_⟩
  rcases (mem_sites.mp hx).2 with rfl|⟨ht,hu⟩
  · exact ⟨h₃,Or.inl rfl⟩
  · exact ⟨Or.inr ht,Or.inr hu⟩

theorem valid {n d : ℕ} (e : Entry) (h : e ∈ records n d) :
    start e ∈ ordered (n-d) := by
  obtain ⟨i,x,a⟩ := e
  obtain ⟨hi,ha,hx,hy,_⟩ := record_info h
  have := deep_gt hx
  have := deep_gt hy
  apply mem_ordered.mpr
  refine ⟨hx a le_rfl,?_⟩
  change (intervalCount (n-d-(x-a))).Prime
  rw [show n-d-(x-a) = n-i-x-(d-i-a) by omega]
  exact hy _ le_rfl

theorem injective (n d : ℕ) : Set.InjOn start ↑(records n d) := by
  rintro ⟨i,x,a⟩ he ⟨j,y,b⟩ hf heq
  change x-a=y-b at heq
  obtain ⟨hi,ha,hx,hx',hx₁,hx₂⟩ := record_info he
  obtain ⟨hj,hb,hy,hy',hy₁,hy₂⟩ := record_info hf
  obtain ⟨rfl,rfl⟩ := unique_advance hx hy heq (by omega : a ≤ d) (by omega) hx₁ hy₁
  have := deep_gt hx'
  have := deep_gt hy'
  have hh := unique_advance hx' hy' (by omega) (by omega : d-i-a ≤ d-a) (by omega) hx₂ hy₂
  rw [show i=j by omega]

end A239428.Runs

namespace A239428.Runs
open Finset Ramp OMA.S_oeis_a239428
open scoped Classical

theorem onto (n d : ℕ) : (records n d).image start = ordered (n-d) := by
  apply Subset.antisymm
  · intro z hz
    obtain ⟨e,he,rfl⟩ := mem_image.mp hz
    exact valid _ he
  intro z hz
  obtain ⟨hx,hy⟩ := mem_ordered.mp hz
  have := pos_of_good hy
  obtain ⟨a,ha,h₁,h₂⟩ := Valley.advance hx d
  obtain ⟨b,hb,h₃,h₄⟩ := Valley.advance hy (d-a)
  let i := d-a-b
  have hi : i ≤ d := by unfold i; omega
  have he : n-i-(z+a) = n-d-z+b := by unfold i; omega
  have ht : d-i-a=b := by unfold i; omega
  refine mem_image.mpr ⟨⟨i,z+a,a⟩,mem_records.mpr ⟨hi,?_,?_⟩,Nat.add_sub_cancel _ _⟩
  · rw [mem_sites,mem_ordered,he]
    refine ⟨⟨h₁ a le_rfl,h₃ b le_rfl⟩,?_⟩
    by_cases h : i=0
    · exact Or.inl h
    · unfold i at h
      exact Or.inr ⟨h₂.resolve_left (by omega),h₄.resolve_left (by omega)⟩
  · rw [mem_choices,ht,he]
    refine ⟨by unfold i;omega,deep_of_forward h₁,deep_of_forward h₃,?_⟩
    exact h₂.imp_left (fun h => by unfold i;omega)

noncomputable def term (n d i : ℕ) : ℕ :=
  ∑ x ∈ sites n i, (choices (n-i) (d-i) x).card
noncomputable def past (n d : ℕ) := ∑ i ∈ Icc 1 d, term n d i
noncomputable def alive (n d : ℕ) := ∑ x ∈ ordered n, (choices n d x).card

theorem partition (n d : ℕ) :
    (ordered (n-d)).card = alive n d + past n d := by
  rw [← onto n d,card_image_of_injOn (injective n d)]
  simp only [records,card_sigma]
  change (∑ i ∈ range (d+1), term n d i) = _
  have he : range (d+1) = insert 0 (Icc 1 d) := by
    ext i
    simp only [mem_insert,mem_range,mem_Icc]
    omega
  rw [he,sum_insert (by simp),past]
  simp [term,sites,alive]

end A239428.Runs

namespace A239428.Runs
open Finset Ramp OMA.S_oeis_a239428
open scoped Classical

theorem previous_gap (x : ℕ) : ∃ i : ℕ, ¬(intervalCount (x-i)).Prime :=
  ⟨x,fun h => (by have := pos_of_good h;omega)⟩

noncomputable def back (x : ℕ) := Nat.find (previous_gap x)

theorem depth {x a : ℕ} : deep a x ↔ a < back x := by
  constructor
  · intro h
    by_contra! hl
    exact Nat.find_spec (previous_gap x) (h _ hl)
  intro h i hi
  exact not_not.mp (Nat.find_min (previous_gap x) (hi.trans_lt h))

theorem back_pos {x : ℕ} (h : (intervalCount x).Prime) : 0 < back x := by
  apply depth.mp
  intro i hi
  simpa [show i=0 by omega]

theorem back_le (x : ℕ) : back x ≤ x := by
  by_contra! h
  exact lt_irrefl _ (deep_gt (depth.mpr h))

def tent (l r t : ℕ) := min l (t+1) - (t+1-r)

theorem choices_end {m t x : ℕ} (hx : endsAt x) :
    (choices m t x).card = tent (back x) (back (m-x)) t := by
  have he : choices m t x = Ico (t+1-back (m-x)) (min (back x) (t+1)) := by
    ext a
    simp only [mem_choices,depth,mem_Ico,hx,or_true,and_true]
    omega
  rw [he,Nat.card_Ico,tent]

theorem choices_inner {m t x : ℕ} (hx : ¬endsAt x) (hy : (intervalCount (m-x)).Prime) :
    (choices m t x).card = if t < back x then 1 else 0 := by
  have he : choices m t x = if t < back x then {t} else ∅ := by
    ext a
    rw [mem_choices,depth,depth]
    have := back_pos hy
    simp only [hx,or_false]
    split
    · rw [mem_singleton];omega
    · exact iff_of_false (fun h => by omega) (notMem_empty _)
  rw [he]
  split <;> simp

end A239428.Runs

namespace A239428.Runs
open Finset Ramp OMA.S_oeis_a239428
open scoped Classical

theorem past_formula (n d : ℕ) : past n d =
    ∑ i ∈ Icc 1 d, ∑ x ∈ ends (n-i),
      tent (back x) (back (n-i-x)) (d-i) := by
  apply sum_congr rfl
  intro i hi
  have h : i ≠ 0 := by have := mem_Icc.mp hi;omega
  rw [term,sites,if_neg h]
  apply sum_congr rfl
  intro x hx
  exact choices_end (mem_filter.mp hx).2.1

theorem past_le (n d : ℕ) : past n d ≤ Fan.profile n d := by
  rw [past_formula]
  apply sum_le_sum
  intro i hi
  calc
    _ ≤ ∑ _ ∈ ends (n-i), (d+1-i) := by
      apply sum_le_sum
      intro x hx
      have := mem_Icc.mp hi
      unfold tent
      omega
    _ = _ := by rw [sum_const,smul_eq_mul,mul_comm]

theorem choices_step {m x : ℕ} (hx : x ∈ ordered m) (t : ℕ) :
    (choices m (t+1) x).card ≤ (choices m t x).card+1 ∧
    (choices m t x).card ≤ (choices m (t+1) x).card+1 := by
  by_cases he : endsAt x
  · rw [choices_end he,choices_end he]
    unfold tent
    omega
  · have hy := (mem_ordered.mp hx).2
    rw [choices_inner he hy,choices_inner he hy]
    split_ifs <;> omega

theorem alive_step (n d : ℕ) :
    alive n (d+1) ≤ alive n d + (ordered n).card ∧
    alive n d ≤ alive n (d+1) + (ordered n).card := by
  have h := sum_le_sum (s := ordered n) fun _ hx => (choices_step hx d).1
  have h' := sum_le_sum (s := ordered n) fun _ hx => (choices_step hx d).2
  simp only [sum_add_distrib,sum_const,smul_eq_mul,mul_one] at h h'
  exact ⟨h,h'⟩

theorem slopes (n d : ℕ) :
    (ordered (n-(d+1))).card + past n d ≤
      (ordered (n-d)).card + past n (d+1) + (ordered n).card ∧
    (ordered (n-d)).card + past n (d+1) ≤
      (ordered (n-(d+1))).card + past n d + (ordered n).card := by
  have := alive_step n d
  have := partition n d
  have := partition n (d+1)
  omega

end A239428.Runs

namespace A239428.Runs
open Finset Ramp OMA.S_oeis_a239428
open scoped Classical

def bend (f : ℕ → ℤ) (t : ℕ) := f (t+2) + f t - 2*f (t+1)

def spike (c j t : ℕ) : ℤ := if t+j=c then 1 else 0

def hinge (c t : ℕ) : ℤ := (↑(t+1-c:ℕ))

theorem tent_eq (l r t : ℕ) :
    (tent l r t : ℤ) = (t:ℤ)+1-hinge l t-hinge r t+hinge (l+r) t := by
  unfold tent hinge
  omega

theorem hinge_bend (c t : ℕ) : bend (hinge c) t = spike c 2 t := by
  unfold bend hinge spike
  split <;> omega

theorem tent_bend (l r t : ℕ) :
    bend (fun i => (tent l r i:ℤ)) t = spike (l+r) 2 t - spike l 2 t - spike r 2 t := by
  have h₁ := hinge_bend l t
  have h₂ := hinge_bend r t
  have h₃ := hinge_bend (l+r) t
  simp only [bend,tent_eq,Nat.cast_add,Nat.cast_one,Nat.cast_ofNat] at *
  linarith

theorem step_bend (l t : ℕ) :
    bend (fun i => if i<l then 1 else 0) t = spike l 1 t - spike l 2 t := by
  simp only [bend,spike]
  split_ifs <;> omega

theorem spike_nonneg (c j t : ℕ) : 0 ≤ spike c j t := by unfold spike;split <;> decide

theorem spike_sum (c j : ℕ) (D : Finset ℕ) : ∑ t ∈ D, spike c j t ≤ 1 := by
  calc
    _ ≤ ∑ t ∈ D, (if t=c-j then (1:ℤ) else 0) := by
      apply sum_le_sum
      intro t ht
      unfold spike
      split_ifs <;> omega
    _ ≤ _ := by rw [sum_ite_eq'];split <;> decide

end A239428.Runs

namespace A239428.Runs
open Finset Ramp OMA.S_oeis_a239428
open scoped Classical

noncomputable def profile (n x t : ℕ) : ℤ := (choices n t x).card
noncomputable def residual (n d : ℕ) : ℤ := ↑(ordered (n-d)).card - (past n d:ℤ)

theorem residual_sum (n d : ℕ) : residual n d = ∑ x ∈ ordered n, profile n x d := by
  rw [residual,partition n d,Nat.cast_add,add_sub_cancel_right,alive,Nat.cast_sum]
  rfl

theorem bend_sum (n t : ℕ) : bend (residual n) t =
    ∑ x ∈ ordered n, bend (profile n x) t := by
  simp only [bend,residual_sum,sum_sub_distrib,sum_add_distrib,mul_sum]

theorem end_bend {n x : ℕ} (he : endsAt x) (t : ℕ) :
    bend (profile n x) t =
      spike (back x + back (n-x)) 2 t - spike (back x) 2 t - spike (back (n-x)) 2 t := by
  have hf : profile n x = fun d => (tent (back x) (back (n-x)) d:ℤ) := by
    ext d
    rw [profile,choices_end he]
  rw [hf,tent_bend]

theorem inner_bend {n x : ℕ} (hx : x ∈ ordered n) (he : ¬endsAt x) (t : ℕ) :
    bend (profile n x) t = spike (back x) 1 t - spike (back x) 2 t := by
  have hf : profile n x = fun d => if d < back x then 1 else 0 := by
    ext d
    rw [profile,choices_inner he (mem_ordered.mp hx).2]
    split <;> simp
  rw [hf,step_bend]

theorem profile_total {n x : ℕ} (hx : x ∈ ordered n) (D : Finset ℕ) :
    -2 ≤ ∑ t ∈ D, bend (profile n x) t ∧ ∑ t ∈ D, bend (profile n x) t ≤ 1 := by
  have h (c j : ℕ) : 0 ≤ ∑ t ∈ D, spike c j t := sum_nonneg (fun _ _ => spike_nonneg ..)
  have hu := spike_sum (back x) 2 D
  have hl := h (back x) 2
  by_cases he : endsAt x
  · simp only [end_bend he,sum_sub_distrib]
    have := spike_sum (back x+back (n-x)) 2 D
    have := spike_sum (back (n-x)) 2 D
    have := h (back x+back (n-x)) 2
    have := h (back (n-x)) 2
    omega
  · simp only [inner_bend hx he,sum_sub_distrib]
    have := spike_sum (back x) 1 D
    have := h (back x) 1
    omega

end A239428.Runs

namespace A239428.Runs
open Finset Ramp OMA.S_oeis_a239428
open scoped Classical

theorem total (n : ℕ) (D : Finset ℕ) :
    -2*((ordered n).card:ℤ) ≤ ∑ t ∈ D, bend (residual n) t ∧
    ∑ t ∈ D, bend (residual n) t ≤ ((ordered n).card:ℤ) := by
  simp only [bend_sum]
  rw [sum_comm]
  have hl := sum_le_sum (s := ordered n) (fun _ hx => (profile_total hx D).1)
  have hu := sum_le_sum (s := ordered n) (fun _ hx => (profile_total hx D).2)
  rw [sum_const,nsmul_eq_mul,mul_comm] at hl
  rw [sum_const,nsmul_eq_mul,mul_one] at hu
  exact ⟨hl,hu⟩

theorem curvature (n : ℕ) (D : Finset ℕ) :
    ∑ t ∈ D, |bend (residual n) t| ≤ 3*((ordered n).card:ℤ) := by
  let f := bend (residual n)
  let A := D.filter (fun t => 0 ≤ f t)
  let B := D.filter (fun t => ¬0 ≤ f t)
  have ha : ∑ t ∈ A, |f t| = ∑ t ∈ A, f t := by
    apply sum_congr rfl
    exact fun t ht => abs_of_nonneg (mem_filter.mp ht).2
  have hb : ∑ t ∈ B, |f t| = -∑ t ∈ B, f t := by
    rw [← sum_neg_distrib]
    apply sum_congr rfl
    exact fun t ht => abs_of_neg (lt_of_not_ge (mem_filter.mp ht).2)
  have ht : (∑ t ∈ A, |f t|) + ∑ t ∈ B, |f t| = ∑ t ∈ D, |f t| :=
    sum_filter_add_sum_filter_not D (fun t => 0 ≤ f t) _
  rw [ha,hb] at ht
  unfold f at ht
  linarith only [ht,(total n A).2,(total n B).1]

theorem rare_bends {n : ℕ} (hn : a n ≤ 1) (D : Finset ℕ) :
    ∑ t ∈ D, |bend (residual n) t| ≤ 6 := by
  have ht : ((ordered n).card:ℤ) ≤ 2 := by exact_mod_cast ordered_small hn
  linarith only [ht,curvature n D]

end A239428.Runs

namespace A239428.Runs
open Finset Ramp OMA.S_oeis_a239428
open scoped Classical

theorem back_succ {x : ℕ} (hx : (intervalCount (x+1)).Prime) :
    back (x+1)=back x+1 := by
  have hl : back x < back (x+1) := by
    apply depth.mp
    intro i hi
    cases i with
    | zero => simpa
    | succ i =>
      rw [Nat.succ_sub_succ_eq_sub]
      exact (depth.mpr (show i < back x by omega)) i le_rfl
  have hu := Nat.find_spec (previous_gap x)
  by_contra! he
  have hh := depth.mpr (show back x+1 < back (x+1) by omega) (back x+1) le_rfl
  rw [Nat.succ_sub_succ_eq_sub] at hh
  exact hu hh

theorem before_iff {x : ℕ} (hx : (intervalCount x).Prime) :
    (intervalCount (x-1)).Prime ↔ 1 < back x := by
  rw [← depth]
  constructor
  · intro h i hi
    interval_cases i <;> assumption
  · exact fun h => h 1 le_rfl

theorem next_iff {n x : ℕ} (hx : x ∈ ordered n) :
    x+1 ∈ ordered n ↔ ¬endsAt x ∧ 1 < back (n-x) := by
  obtain ⟨h₁,h₂⟩ := mem_ordered.mp hx
  rw [mem_ordered,← Nat.sub_sub,← before_iff h₂]
  simp [endsAt,h₁]

theorem prior_iff {n x : ℕ} (hx : x ∈ ordered n) :
    x-1 ∈ ordered n ↔ ¬endsAt (n-x) ∧ 1 < back x := by
  obtain ⟨h₁,h₂⟩ := mem_ordered.mp hx
  have := pos_of_good h₁
  have := pos_of_good h₂
  rw [mem_ordered,show n-(x-1) = n-x+1 by omega,← before_iff h₁]
  simp [endsAt,h₂,and_comm]

def predSet (n : ℕ) := (ordered n).filter fun x => x-1 ∈ ordered n
def succSet (n : ℕ) := (ordered n).filter fun x => x+1 ∈ ordered n
def tails (n : ℕ) := (ordered n).filter fun x => x+1 ∉ ordered n

theorem pred_eq (n : ℕ) : predSet n = (succSet n).image (·+1) := by
  ext x
  simp only [predSet,succSet,mem_image,mem_filter]
  constructor
  · rintro ⟨h₁,h₂⟩
    have := pos_of_good (mem_ordered.mp h₁).1
    exact ⟨x-1,⟨h₂,by rwa [Nat.sub_add_cancel (by omega)]⟩,by omega⟩
  · rintro ⟨x,⟨h₁,h₂⟩,rfl⟩
    exact ⟨h₂,by simpa⟩

end A239428.Runs

namespace A239428.Runs
open Finset Ramp OMA.S_oeis_a239428
open scoped Classical

theorem cancel (n t : ℕ) :
    ∑ x ∈ predSet n, spike (back x) 2 t = ∑ x ∈ succSet n, spike (back x) 1 t := by
  rw [pred_eq,sum_image (by intro i hi j hj he;exact Nat.add_right_cancel he)]
  apply sum_congr rfl
  intro x hx
  rw [back_succ (mem_ordered.mp (mem_filter.mp hx).2).1]
  simp [spike]

noncomputable def edgeHit (n t x : ℕ) :=
  if endsAt x then spike (back (n-x)) 2 t else 0

theorem reflect (n t : ℕ) : ∑ x ∈ ordered n, edgeHit n t (n-x) =
    ∑ x ∈ ordered n, edgeHit n t x := by
  apply sum_bij' (fun x _ => n-x) (fun x _ => n-x)
  · exact fun _ hx => swap hx
  · exact fun _ hx => swap hx
  · intro x hx
    have := pos_of_good (mem_ordered.mp hx).2
    omega
  · intro x hx
    have := pos_of_good (mem_ordered.mp hx).2
    omega
  · exact fun _ _ => rfl

theorem pieces {n x : ℕ} (hx : x ∈ ordered n) (t : ℕ) :
    bend (profile n x) t =
      (if x+1 ∉ ordered n then spike (back x + back (n-x)) 2 t else 0) +
      (if x+1 ∈ ordered n then spike (back x) 1 t else 0) -
      (if x-1 ∈ ordered n then spike (back x) 2 t else 0) -
      edgeHit n t x - edgeHit n t (n-x) := by
  obtain ⟨h₁,h₂⟩ := mem_ordered.mp hx
  have := pos_of_good h₂
  have hp := back_pos h₁
  have hq := back_pos h₂
  have he : (if x-1 ∈ ordered n then spike (back x) 2 t else 0) + edgeHit n t (n-x) =
      spike (back x) 2 t := by
    simp only [edgeHit,show n-(n-x)=x by omega,prior_iff hx]
    by_cases h : endsAt (n-x)
    · simp [h]
    · simp [h,spike]
      omega
  by_cases h : endsAt x
  · rw [end_bend h]
    have hn : x+1 ∉ ordered n := fun hu => (next_iff hx |>.mp hu).1 h
    rw [if_pos hn,if_neg hn,edgeHit,if_pos h]
    omega
  rw [inner_bend hx h,edgeHit,if_neg h]
  by_cases hn : x+1 ∈ ordered n
  · rw [if_neg (not_not.mpr hn),if_pos hn]
    omega
  rw [if_pos hn,if_neg hn]
  have hr : back (n-x) = 1 := by
    have : ¬ 1 < back (n-x) := fun hl => hn ((next_iff hx).mpr ⟨h,hl⟩)
    omega
  rw [hr,show spike (back x+1) 2 t = spike (back x) 1 t by simp [spike]]
  omega

end A239428.Runs

namespace A239428.Runs
open Finset Ramp OMA.S_oeis_a239428
open scoped Classical

noncomputable def corners (n t : ℕ) := ∑ x ∈ tails n, spike (back x + back (n-x)) 2 t
noncomputable def turns (n t : ℕ) := ∑ x ∈ ordered n, edgeHit n t x

theorem decomposition (n t : ℕ) :
    bend (residual n) t = corners n t - 2*turns n t := by
  rw [bend_sum]
  rw [sum_congr rfl (fun x hx => pieces hx t)]
  simp only [sum_sub_distrib,sum_add_distrib,reflect]
  have he := cancel n t
  rw [predSet,succSet,sum_filter,sum_filter] at he
  rw [he,corners,tails,sum_filter,turns]
  ring

theorem turns_nonneg (n t : ℕ) : 0 ≤ turns n t := by
  apply sum_nonneg
  intro x hx
  unfold edgeHit
  split
  · exact spike_nonneg ..
  · exact le_rfl

theorem positive {n t : ℕ} (h : 0 < bend (residual n) t) :
    ∃ x ∈ tails n, back x + back (n-x) = t+2 := by
  rw [decomposition] at h
  by_contra! he
  have hz : corners n t = 0 := sum_eq_zero fun x hx => if_neg (Ne.symm (he x hx))
  have := turns_nonneg n t
  omega

theorem unique_positive {n r s : ℕ} (ha : a n ≤ 1)
    (hr : 0 < bend (residual n) r) (hs : 0 < bend (residual n) s) : r = s := by
  obtain ⟨x,hx,h₁⟩ := positive hr
  obtain ⟨y,hy,h₂⟩ := positive hs
  rcases collapse ha (mem_filter.mp hx).1 (mem_filter.mp hy).1 with h|h
  · subst y
    omega
  · rw [show n-x=y by omega] at h₁
    rw [show n-y=x by omega] at h₂
    omega

end A239428.Runs

namespace A239428.Runs
open Finset Ramp OMA.S_oeis_a239428
open scoped Classical

theorem residual_nonneg (n d : ℕ) : 0 ≤ residual n d := by
  rw [residual_sum]
  exact sum_nonneg fun x _ => by unfold profile;positivity

theorem reached {n d : ℕ} (h : 0 < residual n d) :
    ∃ x ∈ ordered n, d+2 ≤ back x + back (n-x) := by
  rw [residual_sum] at h
  by_contra! hn
  apply h.not_ge
  apply sum_nonpos
  intro x hx
  have he : choices n d x = ∅ := by
    apply eq_empty_of_forall_notMem
    intro a ha
    obtain ⟨hl,hu,hv,_⟩ := mem_choices.mp ha
    have := depth.mp hu
    have := depth.mp hv
    have := hn x hx
    omega
  simp [profile,he]

theorem terminal_bend {n d t : ℕ} (ha : a n ≤ 1) (hd : t < d)
    (hp : 0 < residual n d) : bend (residual n) t ≤ 0 := by
  by_contra! h
  obtain ⟨x,hx,h₁⟩ := positive h
  obtain ⟨y,hy,h₂⟩ := reached hp
  rcases collapse ha (mem_filter.mp hx).1 hy with he|he
  · subst y
    omega
  rw [show n-x=y by omega] at h₁
  rw [show n-y=x by omega] at h₂
  omega

theorem concave {n d i j : ℕ} (ha : a n ≤ 1) (hi : i ≤ j) (hj : j ≤ d)
    (hp : 0 < residual n d) :
    residual n (j+1)-residual n j ≤ residual n (i+1)-residual n i := by
  induction j,hi using Nat.le_induction with
  | base => exact le_rfl
  | succ j _ ih =>
    have ht := terminal_bend ha (show j < d by omega) hp
    unfold bend at ht
    specialize ih (by omega)
    rw [show j+1+1=j+2 by rfl]
    omega

theorem criterion
    (h : ∀ n > 1000001, (∃ d t : ℕ, t < d ∧ 0 < residual n d ∧ 0 < bend (residual n) t)
      ∨ ∃ D : Finset ℕ, 6 < ∑ t ∈ D, |bend (residual n) t|) :
    (∀ n : ℕ, 9 < n → 0 < a n) ∧
    (∀ n : ℕ, 1 ≤ n → (a n = 1 ↔ n ∈ ([8, 10, 11, 26, 33, 50, 52] : List ℕ))) := by
  apply reduction.mpr
  intro n hn
  rcases le_or_gt n 1000001 with hi|hi
  · exact Seg.through_million hn hi
  by_contra! ha
  rcases h n hi with ⟨d,t,ht,hp,hb⟩|⟨D,hD⟩
  · exact hb.not_ge (terminal_bend ha ht hp)
  · exact hD.not_ge (rare_bends ha D)

end A239428.Runs

namespace A239428.Classes
open Finset Filter OMA.S_oeis_a239428 A239428.Sift A239428.Residues
open Real (log)
open scoped Classical


noncomputable def tax (q : ℕ) := ∑ p ∈ q.primeFactors, 2/(p:ℝ)

theorem buckets_total (A : Finset ℕ) {p : ℕ} (hp : 0 < p) :
    ∑ r ∈ range p, (bucket A p r).card = A.card :=
  (card_eq_sum_card_fiberwise (f := fun x => x%p) (s := A) (t := range p)
    (fun _ _ => mem_range.mpr (Nat.mod_lt _ hp))).symm

theorem cheapest {f : ℕ → ℕ} {p : ℕ} (hp : 2 ≤ p) :
    ∃ a < p, ∃ b < p, a ≠ b ∧ p*(f a+f b) ≤ 2*∑ i ∈ range p, f i := by
  obtain ⟨a,ha,hle⟩ := exists_min_image (range p) f (by simp;omega)
  have he : ((range p).erase a).card = p-1 := by rw [card_erase_of_mem ha,card_range]
  obtain ⟨b,hb,hmin⟩ := exists_min_image ((range p).erase a) f
    (card_pos.mp (by rw [he];omega))
  obtain ⟨hne,hb⟩ := mem_erase.mp hb
  refine ⟨a,mem_range.mp ha,b,mem_range.mp hb,hne.symm,?_⟩
  have hl := sum_le_sum hmin
  rw [sum_const,smul_eq_mul,he] at hl
  rw [← add_sum_erase _ _ ha]
  have hv := Nat.mul_le_mul_left (p-2) (hle b hb)
  have h₀ := Nat.sub_add_cancel (by omega : 2 ≤ p)
  have h₁ : p-1=p-2+1 := by omega
  rw [h₁] at hl
  conv_lhs => lhs; rw [← h₀]
  linarith only [hl,hv]

theorem remove_two (A : Finset ℕ) {p : ℕ} (hp : p.Prime) :
    ∃ B ⊆ A, (support B p).card+2 ≤ p ∧
      (A.card:ℝ) ≤ B.card+2/(p:ℝ)*A.card := by
  obtain ⟨a,ha,b,hb,hab,ht⟩ := cheapest (f := fun r => (bucket A p r).card) hp.two_le
  rw [buckets_total A hp.pos] at ht
  let B := A \ (bucket A p a ∪ bucket A p b)
  have hl : A ⊆ B ∪ (bucket A p a ∪ bucket A p b) := by
    intro x hx
    by_cases h : x ∈ bucket A p a ∪ bucket A p b
    · exact mem_union_right _ h
    · exact mem_union_left _ (mem_sdiff.mpr ⟨hx,h⟩)
  refine ⟨B,sdiff_subset, support_two ha hb hab ?_,?_⟩
  · intro x hx
    obtain ⟨hx,h⟩ := mem_sdiff.mp hx
    exact ⟨fun he => h (mem_union_left _ (mem_filter.mpr ⟨hx,he⟩)),
      fun he => h (mem_union_right _ (mem_filter.mpr ⟨hx,he⟩))⟩
  have hs := (card_le_card hl).trans
    ((card_union_le ..).trans (Nat.add_le_add_left (card_union_le ..) _))
  rw [div_mul_eq_mul_div]
  refine le_trans (by exact_mod_cast hs : (A.card:ℝ) ≤ B.card +
    (((bucket A p a).card:ℝ)+(bucket A p b).card)) (add_le_add le_rfl ?_)
  rw [le_div_iff₀ (by exact_mod_cast hp.pos : 0 < (p:ℝ)),mul_comm]
  exact_mod_cast ht

end A239428.Classes

namespace A239428.Classes
open Finset Filter OMA.S_oeis_a239428 A239428.Sift A239428.Residues
open Real (log)
open scoped Classical


theorem thin_primes (A P : Finset ℕ) (hp : ∀ p ∈ P, p.Prime) :
    ∃ B ⊆ A, (∀ p ∈ P, (support B p).card+2 ≤ p) ∧
      (A.card:ℝ) ≤ B.card + (∑ p ∈ P, 2/(p:ℝ))*A.card := by
  induction P using Finset.induction_on with
  | empty => exact ⟨A,by simp⟩
  | @insert p P h ih =>
    obtain ⟨B,hb,hs,ht⟩ := ih fun q hq => hp q (mem_insert_of_mem hq)
    obtain ⟨C,hc,hu,hv⟩ := remove_two B (hp _ (mem_insert_self ..))
    refine ⟨C,hc.trans hb,?_,?_⟩
    · intro q hq
      rcases mem_insert.mp hq with rfl|hq
      · exact hu
      exact (Nat.add_le_add_right (card_le_card (support_sub hc q)) _).trans (hs q hq)
    · rw [sum_insert h]
      have hw : (B.card:ℝ) ≤ A.card := by exact_mod_cast card_le_card hb
      linarith only [ht,hv,mul_le_mul_of_nonneg_left hw (by positivity : (0:ℝ) ≤ 2/p)]

theorem thin_single (A : Finset ℕ) (q : ℕ) :
    ∃ B ⊆ A, (∀ p ∈ q.primeFactors, (support B p).card+2 ≤ p) ∧
      (1-tax q)*(A.card:ℝ) ≤ B.card := by
  obtain ⟨B,hb,hs,ht⟩ := thin_primes A q.primeFactors fun _ h => (Nat.mem_primeFactors.mp h).1
  exact ⟨B,hb,hs,by unfold tax; linarith⟩

theorem thin_family (A : Finset ℕ) (T : Finset ℕ)
    (he : ∀ q ∈ T, tax q ≤ 1/8) :
    ∃ B ⊆ A, (∀ q ∈ T, ∀ p ∈ q.primeFactors, (support B p).card+2 ≤ p) ∧
      (7/8:ℝ)^T.card*A.card ≤ B.card := by
  induction T using Finset.induction_on with
  | empty => exact ⟨A,by simp⟩
  | @insert q T h ih =>
    obtain ⟨B,hb,hs,ht⟩ := ih fun p hp => he _ (mem_insert_of_mem hp)
    obtain ⟨C,hc,hu,hv⟩ := thin_single B q
    refine ⟨C,hc.trans hb,?_,?_⟩
    · intro m hm p hp
      rcases mem_insert.mp hm with rfl|hm
      · exact hu p hp
      exact (Nat.add_le_add_right (card_le_card (support_sub hc p)) _).trans (hs m hm p hp)
    · rw [card_insert_of_notMem h,pow_succ',mul_assoc]
      exact (mul_le_mul_of_nonneg_left ht (by norm_num : (0:ℝ) ≤ 7/8)).trans
        ((mul_le_mul_of_nonneg_right (by linarith [he q (mem_insert_self ..)] :
          (7:ℝ)/8 ≤ 1-tax q) (Nat.cast_nonneg _)).trans hv)

end A239428.Classes

namespace A239428.Classes
open Finset Filter OMA.S_oeis_a239428 A239428.Sift A239428.Residues
open Real (log)
open scoped Classical


def quotient (A : Finset ℕ) (m r : ℕ) := (bucket A m r).image (· / m)

theorem quotient_info {A : Finset ℕ} {m N : ℕ} (ha : A ⊆ range (3*N)) (r : ℕ) :
    quotient A m r ⊆ range (3*N/m+1) ∧
    (quotient A m r).card = (bucket A m r).card ∧
    ∀ x ∈ quotient A m r, r+m*x ∈ A := by
  refine ⟨?_,?_,?_⟩
  · intro x hx
    obtain ⟨z,hz,rfl⟩ := mem_image.mp hx
    exact mem_range.mpr (Nat.lt_succ_of_le (Nat.div_le_div_right
      (mem_range.mp (ha (mem_filter.mp hz).1)).le))
  · apply Finset.card_image_of_injOn
    intro x hx y hy hh
    have h₁ : x%m = r := (mem_filter.mp hx).2
    have h₂ : y%m = r := (mem_filter.mp hy).2
    change x/m=y/m at hh
    exact (Nat.mod_add_div x m).symm.trans (by rw [hh,h₁,← h₂,Nat.mod_add_div])
  · intro x hx
    obtain ⟨z,hz,rfl⟩ := mem_image.mp hx
    obtain ⟨hz,h'⟩ := mem_filter.mp hz
    rw [← h',Nat.mod_add_div]
    exact hz

structure Setup (A : Finset ℕ) (N K Y : ℕ) : Prop where
  hk : 8 ≤ K
  hy : K ≤ Y
  hn : Y^80 ≤ N
  ha : A ⊆ range (3*N)
  hs : ∀ p ∈ primes K Y, (support A p).card+2 ≤ p

variable {A : Finset ℕ} {N K Y m r : ℕ}

theorem quotient_bound (s : Setup A N K Y) (hm : 0 < m) (hv : Y^40*m ≤ N)
    {D : Finset ℕ} (hd : D ⊆ quotient A m r)
    (he : ∀ p ∈ m.primeFactors, (support D p).card+2 ≤ p) :
    (D.card:ℝ)*m*(factor K*log Y^2) ≤ 16*N := by
  obtain ⟨h₁,_,h₂⟩ := quotient_info (m := m) s.ha r
  have hh : Y^40 ≤ 3*N/m+1 := by
    apply le_trans _ (Nat.le_succ _)
    rw [Nat.le_div_iff_mul_le hm]
    omega
  have hs := sieve2 s.hk s.hy hh (hd.trans h₁) (by
    intro p hp
    have hp' := (prime_info.mp hp).1
    by_cases hb : p ∣ m
    · exact he _ (Nat.mem_primeFactors.mpr ⟨hp',hb,hm.ne'⟩)
    have hc := hp'.coprime_iff_not_dvd.mpr hb
    exact (Nat.add_le_add_right (divide_support hc (fun x hx => h₂ x (hd hx))) 2).trans
      (s.hs p hp))
  have hY : 0 < Y := by have := s.hk;have := s.hy;omega
  have hm' : m ≤ N := (Nat.le_mul_of_pos_left m (by positivity : 0 < Y^40)).trans hv
  rw [mul_right_comm]
  apply (mul_le_mul_of_nonneg_right hs (Nat.cast_nonneg m)).trans
  exact_mod_cast (show 4*(3*N/m+1)*m ≤ 16*N by linarith [Nat.div_mul_le_self (3*N) m])

end A239428.Classes

namespace A239428.Classes
open Finset Filter OMA.S_oeis_a239428 A239428.Sift A239428.Residues
open Real (log)
open scoped Classical


variable {A : Finset ℕ} {N K Y m r : ℕ}

theorem family_bound (s : Setup A N K Y) (T : Finset ℕ)
    (ht : ∀ q ∈ T, 0 < q ∧ tax q ≤ 1/8)
    (hM : m = ∏ q ∈ T, q) (hv : Y^40*m ≤ N) (r : ℕ) :
    (7/8:ℝ)^T.card*(bucket A m r).card*m*(factor K*log Y^2) ≤ 16*N := by
  have hm : 0 < m := hM.symm ▸ prod_pos (fun q hq => (ht q hq).1)
  obtain ⟨D,hd,he,hc⟩ := thin_family (quotient A m r) T (fun q hq => (ht q hq).2)
  have hb := quotient_bound s hm hv hd (by
    intro p hp
    obtain ⟨hp',hp'',_⟩ := Nat.mem_primeFactors.mp hp
    rw [hM] at hp''
    obtain ⟨q,hq,h⟩ := hp'.prime.exists_mem_finset_dvd hp''
    exact he q hq p (Nat.mem_primeFactors.mpr ⟨hp',h,(ht q hq).1.ne'⟩))
  rw [(quotient_info s.ha r (m := m)).2.1] at hc
  have := factor_pos K
  exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hc (Nat.cast_nonneg m))
    (by positivity)).trans hb

theorem spread_one (s : Setup A N K Y) (hm : 0 < m) (hv : Y^40*m ≤ N)
    (he : tax m ≤ 1/2) (r : ℕ) :
    ((bucket A m r).card:ℝ)*m*(factor K*log Y^2) ≤ 32*N := by
  obtain ⟨D,hd,hg,hc⟩ := thin_single (quotient A m r) m
  have hb := quotient_bound s hm hv hd hg
  rw [(quotient_info s.ha r (m := m)).2.1] at hc
  have := factor_pos K
  have hs : ((bucket A m r).card:ℝ) ≤ 2*D.card := by
    linarith only [hc,mul_le_mul_of_nonneg_right he
      (Nat.cast_nonneg (α := ℝ) (bucket A m r).card)]
  linarith only [hb,mul_le_mul_of_nonneg_right hs
    (show (0:ℝ) ≤ m*(factor K*log Y^2) by positivity)]

end A239428.Classes

namespace A239428.Classes
open Finset Filter OMA.S_oeis_a239428 A239428.Sift A239428.Residues
open Real (log)
open scoped Classical


def fat (A : Finset ℕ) (k q : ℕ) :=
  (range q).filter fun r => A.card ≤ 2*k*q*(bucket A q r).card

def waste (A : Finset ℕ) (k q : ℕ) := A.filter (fun x => x%q ∉ fat A k q)

theorem waste_bound (A : Finset ℕ) (k : ℕ) {q : ℕ} (hq : 0 < q) :
    2*k*(waste A k q).card ≤ A.card := by
  have step (r : ℕ) (hr : r ∈ range q) :
      2*k*q*(bucket (waste A k q) q r).card ≤ A.card := by
    by_cases h : r ∈ fat A k q
    · have hz : bucket (waste A k q) q r = ∅ := by
        apply eq_empty_of_forall_notMem
        intro x hx
        obtain ⟨ha,he⟩ := mem_filter.mp hx
        exact (mem_filter.mp ha).2 (by rwa [he])
      simp [hz]
    have hh : ¬ A.card ≤ 2*k*q*(bucket A q r).card := fun hu => h (mem_filter.mpr ⟨hr,hu⟩)
    exact (Nat.mul_le_mul_left _ (card_le_card (filter_subset_filter _
      (show waste A k q ⊆ A from filter_subset ..)))).trans (le_of_not_ge hh)
  have ht := sum_le_sum step
  rw [← mul_sum,buckets_total _ hq,sum_const,smul_eq_mul,card_range] at ht
  apply le_of_mul_le_mul_left _ hq
  linarith only [ht]

def core (A : Finset ℕ) (T : Finset ℕ) := A \ T.biUnion (waste A T.card)

theorem core_mass {A T : Finset ℕ} (hk : 0 < T.card) (ht : ∀ q ∈ T, 0 < q) :
    A.card ≤ 2*(core A T).card := by
  have hs := sum_le_sum fun q hq => waste_bound A T.card (ht q hq)
  rw [← mul_sum,sum_const,smul_eq_mul] at hs
  have hh : 2*(∑ q ∈ T, (waste A T.card q).card) ≤ A.card := by
    apply le_of_mul_le_mul_left _ hk
    linarith only [hs]
  have hu := card_biUnion_le (s := T) (t := waste A T.card)
  have hv := card_sdiff_add_card_eq_card (show T.biUnion (waste A T.card) ⊆ A by
    intro x hx
    obtain ⟨q,hq,he⟩ := mem_biUnion.mp hx
    exact (mem_filter.mp he).1)
  unfold core
  omega

end A239428.Classes

namespace A239428.Classes
open Finset Filter OMA.S_oeis_a239428 A239428.Sift A239428.Residues
open Real (log)
open scoped Classical


theorem components (A : Finset ℕ) {m n : ℕ} (hm : m.Coprime n) :
    (support A (m*n)).card ≤ (support A m).card*(support A n).card := by
  rw [← card_product]
  apply card_le_card_of_injOn (fun x => (x%m,x%n))
  · intro a ha
    obtain ⟨x,hx,rfl⟩ := mem_image.mp ha
    exact mem_product.mpr ⟨mem_image.mpr ⟨x,hx,(Nat.mod_mod_of_dvd _ (dvd_mul_right m n)).symm⟩,
      mem_image.mpr ⟨x,hx,(Nat.mod_mod_of_dvd _ (dvd_mul_left n m)).symm⟩⟩
  · intro x hx y hy he
    have hh := (Nat.modEq_and_modEq_iff_modEq_mul hm (a := x) (b := y)).mp
      ⟨congrArg Prod.fst he, congrArg Prod.snd he⟩
    obtain ⟨u,hu,rfl⟩ := mem_image.mp hx
    obtain ⟨v,hv,rfl⟩ := mem_image.mp hy
    unfold Nat.ModEq at hh
    rwa [Nat.mod_mod,Nat.mod_mod] at hh

theorem product_support (A : Finset ℕ) {T : Finset ℕ} (ht : (T:Set ℕ).Pairwise Nat.Coprime) :
    (support A (∏ q ∈ T, q)).card ≤ ∏ q ∈ T, (support A q).card := by
  induction T using Finset.induction_on with
  | empty =>
    simp only [prod_empty]
    apply card_le_one.mpr
    intro x hx y hy
    obtain ⟨a,_,rfl⟩ := mem_image.mp hx
    obtain ⟨b,_,rfl⟩ := mem_image.mp hy
    exact (Nat.mod_one a).trans (Nat.mod_one b).symm
  | @insert q T h ih =>
    have hs : q.Coprime (∏ i ∈ T, i) := Nat.coprime_prod_right_iff.mpr fun i hi =>
      ht (mem_insert_self ..) (mem_insert_of_mem hi) (by rintro rfl;contradiction)
    rw [prod_insert h,prod_insert h]
    exact (components A hs).trans (Nat.mul_le_mul_left _
      (ih fun _ hx _ hy => ht (mem_insert_of_mem hx) (mem_insert_of_mem hy)))

theorem core_support (A : Finset ℕ) {T : Finset ℕ} (ht : (T:Set ℕ).Pairwise Nat.Coprime)
    (hb : ∀ q ∈ T, 4*(fat A T.card q).card ≤ 3*q) :
    4^T.card * (support (core A T) (∏ q ∈ T,q)).card ≤ 3^T.card*(∏ q ∈ T,q) := by
  have hs (q) (hq : q ∈ T) : 4*(support (core A T) q).card ≤ 3*q := by
    apply le_trans _ (hb q hq)
    apply Nat.mul_le_mul_left
    apply card_le_card
    intro x hx
    obtain ⟨z,hz,rfl⟩ := mem_image.mp hx
    obtain ⟨ha,he⟩ := mem_sdiff.mp hz
    by_contra hn
    exact he (mem_biUnion.mpr ⟨q,hq,mem_filter.mpr ⟨ha,hn⟩⟩)
  have h := Finset.prod_le_prod' hs
  rw [prod_mul_distrib,prod_mul_distrib,prod_const,prod_const] at h
  exact (Nat.mul_le_mul_left _ (product_support _ ht)).trans h

end A239428.Classes

namespace A239428.Classes
open Finset Filter OMA.S_oeis_a239428 A239428.Sift A239428.Residues
open Real (log)
open scoped Classical


variable {A T : Finset ℕ} {N K Y m : ℕ}

theorem core_upper (s : Setup A N K Y)
    (ht : ∀ q ∈ T, 0 < q ∧ tax q ≤ 1/8)
    (hM : m = ∏ q ∈ T, q) (hv : Y^40*m ≤ N) :
    (7/8:ℝ)^T.card*(core A T).card*m*(factor K*log Y^2) ≤
      (support (core A T) m).card*(16*(N:ℝ)) := by
  have hw : Set.MapsTo (fun x => x%m) (core A T) (support (core A T) m) :=
    fun _ hx => mem_image_of_mem _ hx
  have hu : (core A T).card = ∑ r ∈ support (core A T) m, (bucket (core A T) m r).card :=
    card_eq_sum_card_fiberwise hw
  have hk := factor_pos K
  have hb (r) (_hr : r ∈ support (core A T) m) :
      (7/8:ℝ)^T.card*(bucket (core A T) m r).card*m*(factor K*log Y^2) ≤ 16*N := by
    refine le_trans ?_ (family_bound s T ht hM hv r)
    have hh : (bucket (core A T) m r).card ≤ (bucket A m r).card :=
      card_le_card (filter_subset_filter _ sdiff_subset)
    gcongr
  have hc := sum_le_sum hb
  rw [← sum_mul,← sum_mul,← mul_sum,← Nat.cast_sum,← hu,sum_const,nsmul_eq_mul] at hc
  exact hc

theorem core_fraction (ht : (T:Set ℕ).Pairwise Nat.Coprime)
    (hb : ∀ q ∈ T, 4*(fat A T.card q).card ≤ 3*q) :
    ((support (core A T) (∏ q ∈ T,q)).card:ℝ) ≤ (3/4:ℝ)^T.card*(∏ q ∈ T,q:ℕ) := by
  rw [div_pow,div_mul_eq_mul_div,le_div_iff₀ (by positivity),mul_comm]
  exact_mod_cast core_support A ht hb

theorem cap (s : Setup A N K Y) {c : ℝ} (hc : c*N ≤ A.card*log Y^2)
    (ht : ∀ q ∈ T, 0 < q ∧ tax q ≤ 1/8)
    (hk : 0 < T.card) (hv : Y^40*(∏ q ∈ T,q) ≤ N)
    (hp : (T:Set ℕ).Pairwise Nat.Coprime)
    (hb : ∀ q ∈ T, 4*(fat A T.card q).card ≤ 3*q) :
    c*factor K ≤ 32*(6/7:ℝ)^T.card := by
  let m := ∏ q ∈ T,q
  have hm : 0 < m := prod_pos fun q hq => (ht q hq).1
  have hY : 0 < Y := by have := s.hk;have := s.hy;omega
  have hn : 0 < N := (Nat.pow_pos hY).trans_le s.hn
  have hf := factor_pos K
  have hs : (A.card:ℝ) ≤ 2*(core A T).card := by
    exact_mod_cast core_mass hk (fun q hq => (ht q hq).1)
  have hi : c*N ≤ 2*(core A T).card*log Y^2 :=
    hc.trans (mul_le_mul_of_nonneg_right hs (sq_nonneg _))
  have h₁ := (core_upper s ht rfl hv).trans
    (mul_le_mul_of_nonneg_right (core_fraction hp hb) (by positivity))
  apply le_of_mul_le_mul_right _ (show 0 < (7/8:ℝ)^T.card*m*N by positivity)
  have he : (6/7:ℝ)^T.card * (7/8:ℝ)^T.card = (3/4:ℝ)^T.card := by
    rw [← mul_pow];norm_num
  unfold m
  rw [← he] at h₁
  linarith only [h₁,mul_le_mul_of_nonneg_left hi
    (show 0 ≤ (7/8:ℝ)^T.card*(∏ q ∈ T,q:ℕ)*factor K by positivity)]

end A239428.Classes

namespace A239428.Classes
open Finset Filter OMA.S_oeis_a239428 A239428.Sift A239428.Residues
open Real (log)
open scoped Classical


def admissible (B q : ℕ) : Prop :=
  1 < q ∧ tax q ≤ 1/8 ∧ ∀ p ∈ q.primeFactors, B < p

theorem admissible_prime {B q : ℕ} (hq : q.Prime) (hb : B < q) (hl : 16 ≤ q) :
    admissible B q := by
  refine ⟨hq.one_lt,?_,?_⟩
  · rw [tax,hq.primeFactors,sum_singleton,div_le_iff₀ (by positivity : (0:ℝ) < q)]
    linarith only [show (16:ℝ) ≤ q by exact_mod_cast hl]
  · simpa [hq.primeFactors]

theorem separate {P : ℕ → Prop} (h : ∀ B : ℕ, ∃ q, admissible B q ∧ P q) (k : ℕ) :
    ∃ T : Finset ℕ, T.card = k ∧ (T:Set ℕ).Pairwise Nat.Coprime ∧
      ∀ q ∈ T, 1 < q ∧ tax q ≤ 1/8 ∧ P q := by
  induction k with
  | zero => exact ⟨∅,by simp⟩
  | succ k ih =>
    obtain ⟨T,hk,ht,hT⟩ := ih
    obtain ⟨q,⟨hq,he,hp⟩,hf⟩ := h (T.sup id)
    have hc (r : ℕ) (hr : r ∈ T) : q.Coprime r := by
      apply Nat.coprime_of_dvd
      intro p hpr hd hdr
      have hu : r ≤ T.sup id := le_sup (f := id) hr
      exact (hp p (Nat.mem_primeFactors.mpr ⟨hpr,hd,by omega⟩)).not_ge
        ((Nat.le_of_dvd (by have := (hT r hr).1;omega) hdr).trans hu)
    have hn : q ∉ T := fun hh => (by have := (Nat.coprime_self q).mp (hc q hh);omega)
    refine ⟨insert q T,by rw [card_insert_of_notMem hn,hk],?_,?_⟩
    · intro x hx y hy hne
      rcases mem_insert.mp hx with rfl|hx₁ <;> rcases mem_insert.mp hy with rfl|hy₁
      · exact (hne rfl).elim
      · exact hc y hy₁
      · exact (hc x hx₁).symm
      · exact ht hx₁ hy₁ hne
    · intro x hx
      rcases mem_insert.mp hx with rfl|hx
      · exact ⟨hq,he,hf⟩
      · exact hT x hx

theorem choose_count {c : ℝ} (hc : 0 < c) (K : ℕ) :
    ∃ k : ℕ, 0 < k ∧ 32*(6/7:ℝ)^k < c*factor K := by
  have := factor_pos K
  have ht := tendsto_pow_atTop_nhds_zero_of_lt_one
    (by norm_num : (0:ℝ) ≤ 6/7) (by norm_num : (6:ℝ)/7 < 1)
  obtain ⟨k,hk,h⟩ := ((eventually_gt_atTop 0).and
    (ht.eventually (gt_mem_nhds (by positivity : (0:ℝ) < c*factor K/32)))).exists
  exact ⟨k,hk,by linarith⟩

end A239428.Classes

namespace A239428.Classes
open Finset Filter OMA.S_oeis_a239428 A239428.Sift A239428.Residues
open Real (log)
open scoped Classical


noncomputable def scales := (Ultrafilter.of (atTop : Filter ℕ) : Filter ℕ)

instance scales_ne : scales.NeBot := by unfold scales;infer_instance

theorem scales_le : scales ≤ atTop := Ultrafilter.of_le _

theorem scales_neg {P : ℕ → Prop} (h : ¬∀ᶠ Y in scales, P Y) :
    ∀ᶠ Y in scales, ¬P Y := Ultrafilter.eventually_not.mpr h

theorem rich_scales {A : ℕ → Finset ℕ} {K : ℕ} {c : ℝ} (hc : 0 < c)
    (hs : ∀ᶠ Y in scales, Setup (A Y) (Y^100) K Y ∧ c*↑(Y^100:ℕ) ≤ (A Y).card*log Y^2) :
    ∃ k B : ℕ, 0 < k ∧ ∀ q, admissible B q →
      ∀ᶠ Y in scales, 3*q < 4*(fat (A Y) k q).card := by
  obtain ⟨k,hk,hlt⟩ := choose_count hc K
  refine ⟨k,?_⟩
  by_contra he
  have hn : ∀ B, ∃ q, admissible B q ∧
      ∀ᶠ Y in scales, 4*(fat (A Y) k q).card ≤ 3*q := by
    intro B
    by_contra! hh
    apply he
    refine ⟨B,hk,?_⟩
    intro q hq
    by_contra hb
    have h := scales_neg hb
    exact hh q hq h
  obtain ⟨T,hT,hp,ht⟩ := separate hn k
  have h₁ : ∀ᶠ Y in scales, ∀ q ∈ T, 4*(fat (A Y) k q).card ≤ 3*q :=
    (eventually_all_finset T).mpr fun q hq => (ht q hq).2.2
  have h₂ := (eventually_ge_atTop (∏ q ∈ T,q)).filter_mono scales_le
  obtain ⟨Y,⟨s,hc'⟩,hb,hu⟩ := (hs.and (h₁.and h₂)).exists
  have hY : 0 < Y := by have := s.hk;have := s.hy; omega
  have hv : Y^40*(∏ q ∈ T,q) ≤ Y^100 :=
    (Nat.mul_le_mul_left _ hu).trans (by rw [← pow_succ]; exact Nat.pow_le_pow_right hY (by decide))
  have h₃ := cap s hc' (T := T)
    (fun q hq => ⟨lt_trans Nat.zero_lt_one (ht q hq).1,(ht q hq).2.1⟩)
    (hT.symm ▸ hk) hv hp (by rw [hT];exact hb)
  rw [hT] at h₃
  exact hlt.not_ge h₃

end A239428.Classes

namespace A239428.Classes
open Finset Filter OMA.S_oeis_a239428 A239428.Sift A239428.Residues
open Real (log)
open scoped Classical


variable {A : Finset ℕ} {N K L Y q k p : ℕ} {R : ℕ → Finset ℕ} {c : ℝ}

theorem tax_more (hq : 0 < q) (he : tax q ≤ 1/8) (hp : p.Prime) (hl : 8 ≤ p) :
    tax (q*p) ≤ 1/2 := by
  unfold tax at *
  rw [Nat.primeFactors_mul hq.ne' hp.ne_zero,hp.primeFactors]
  have ht := sum_union_inter (s₁ := q.primeFactors) (s₂ := {p}) (f := fun i => 2/(i:ℝ))
  rw [sum_singleton] at ht
  have hh : 0 ≤ ∑ i ∈ q.primeFactors ∩ {p}, 2/(i:ℝ) := sum_nonneg fun _ _ => by positivity
  have hu : 2/(p:ℝ) ≤ 1/4 := by
    rw [div_le_iff₀ (by positivity : (0:ℝ) < p)]
    linarith only [show (8:ℝ) ≤ p by exact_mod_cast hl]
  linarith

theorem two_classes (A : Finset ℕ) (a b : ℕ) (hc : q.Coprime p) :
    bucket (bucket A q a) p b ⊆
      bucket A (q*p) ((Nat.chineseRemainder hc a b).val%(q*p)) := by
  intro x hx
  obtain ⟨hx,hb⟩ := mem_filter.mp hx
  obtain ⟨hx,ha⟩ := mem_filter.mp hx
  exact mem_filter.mpr ⟨hx,Nat.chineseRemainder_modEq_unique hc
    (show x ≡ a [MOD q] from ha.trans (by rw [← ha,Nat.mod_mod]))
    (show x ≡ b [MOD p] from hb.trans (by rw [← hb,Nat.mod_mod]))⟩

theorem double_bucket (s : Setup A N K Y) (hq : 0 < q) (he : tax q ≤ 1/8) (hv : q ≤ Y)
    (hp : p ∈ primes K Y) (hu : ¬ p ∣ q) (a b : ℕ) :
    ((bucket (bucket A q a) p b).card:ℝ) * (q*(factor K*log Y^2)) ≤ 32*(N:ℝ)/p := by
  obtain ⟨hpr,hpl,hpy⟩ := prime_info.mp hp
  have hc := (hpr.coprime_iff_not_dvd.mpr hu).symm
  have hY : 0 < Y := by omega
  have hh : Y^40*(q*p) ≤ N := calc
    _ ≤ Y^40*Y^2 := by rw [sq]; gcongr
    _ ≤ Y^80 := by rw [← pow_add];exact Nat.pow_le_pow_right hY (by decide)
    _ ≤ _ := s.hn
  have hf := factor_pos K
  rw [le_div_iff₀ (by exact_mod_cast hpr.pos : (0:ℝ) < p)]
  have h := spread_one s (Nat.mul_pos hq hpr.pos) hh
    (tax_more hq he hpr (s.hk.trans hpl.le)) ((Nat.chineseRemainder hc a b).val%(q*p))
  rw [Nat.cast_mul] at h
  have hs := Nat.cast_le (α := ℝ) |>.mpr (card_le_card (two_classes A a b hc))
  linarith only [h,mul_le_mul_of_nonneg_right hs
    (show (0:ℝ) ≤ q*(p:ℝ)*(factor K*log Y^2) by positivity)]

end A239428.Classes

namespace A239428.Classes
open Finset Filter OMA.S_oeis_a239428 A239428.Sift A239428.Residues
open Real (log)
open scoped Classical


variable {A : Finset ℕ} {N K L Y q k p : ℕ} {R : ℕ → Finset ℕ} {c : ℝ}

theorem class_collisions (s : Setup A N K Y) (hq : 0 < q) (he : tax q ≤ 1/8) (hv : q ≤ Y)
    (hp : p ∈ primes K Y) (hu : ¬ p ∣ q) (hr : Avoid A R p) (a x : ℕ) :
    (((bucket A q a).filter (fun y => (x+y)%p ∈ collide R p)).card:ℝ) *
      (q*(factor K*log Y^2)) ≤ 128*(N:ℝ)/p := by
  let B := fun r => bucket (bucket A q a) p (back p r (x%p))
  have ht := (prime_info.mp hp).1.pos
  have hh : (bucket A q a).filter (fun y => (x+y)%p ∈ collide R p) ⊆
      (collide R p).biUnion B := by
    intro y h
    obtain ⟨h,h'⟩ := mem_filter.mp h
    exact mem_biUnion.mpr ⟨_,h',collide_fiber ht x _ (Nat.mod_lt _ ht) (mem_filter.mpr ⟨h,rfl⟩)⟩
  have hf := factor_pos K
  have hd : (collide R p).card ≤ 4 := card_image_le.trans (by rw [card_product,hr.1])
  have hc := (card_le_card hh).trans card_biUnion_le
  calc
    _ ≤ (∑ r ∈ collide R p, ((B r).card:ℝ))*(q*(factor K*log Y^2)) :=
      mul_le_mul_of_nonneg_right (by exact_mod_cast hc) (by positivity)
    _ ≤ ∑ _r ∈ collide R p, 32*(N:ℝ)/p := by
      rw [sum_mul]
      exact sum_le_sum fun r _ => double_bucket s hq he hv hp hu _ _
    _ ≤ _ := by
      rw [sum_const,nsmul_eq_mul]
      have hd' : ((collide R p).card:ℝ) ≤ 4 := by exact_mod_cast hd
      rw [show 128*(N:ℝ)/p = 4*(32*(N:ℝ)/p) by ring]
      exact mul_le_mul_of_nonneg_right hd' (by positivity)

noncomputable def cost (R : ℕ → Finset ℕ) (q L Y n : ℕ) :=
  ∑ p ∈ primes L Y \ q.primeFactors, if n%p ∈ collide R p then 4/(p:ℝ) else 0

theorem cost_nonneg (R : ℕ → Finset ℕ) (q L Y n : ℕ) : 0 ≤ cost R q L Y n := by
  apply sum_nonneg
  intro p hp
  split <;> positivity

theorem cost_cover (R : ℕ → Finset ℕ) (q L Y n : ℕ) :
    loss R L Y n ≤ cost R q L Y n + 2*tax q := by
  let f := fun p : ℕ => if n%p ∈ collide R p then 4/(p:ℝ) else 0
  have hs : primes L Y ⊆ (primes L Y \ q.primeFactors) ∪ q.primeFactors := by
    intro p hp
    by_cases h : p ∈ q.primeFactors
    · exact mem_union_right _ h
    · exact mem_union_left _ (mem_sdiff.mpr ⟨hp,h⟩)
  apply le_trans (sum_le_sum_of_subset_of_nonneg (f := f) hs (by
    intro p _ _;unfold f;split <;> positivity))
  rw [sum_union (by exact sdiff_disjoint),tax,mul_sum]
  apply add_le_add le_rfl
  apply sum_le_sum
  intro p hp
  unfold f
  split
  · exact le_of_eq (by ring)
  · positivity

end A239428.Classes

namespace A239428.Classes
open Finset Filter OMA.S_oeis_a239428 A239428.Sift A239428.Residues
open Real (log)
open scoped Classical


variable {A : Finset ℕ} {N K L Y q k p : ℕ} {R : ℕ → Finset ℕ} {c : ℝ}

structure Block (A : Finset ℕ) (N K L Y k q : ℕ) (c : ℝ) (R : ℕ → Finset ℕ)
    : Prop extends Setup A N K Y where
  hl : K ≤ L
  hly : L ≤ Y
  hq : 0 < q
  he : tax q ≤ 1/8
  hv : q ≤ Y
  hr : ∀ p ∈ primes K Y, Avoid A R p
  hc : c*N ≤ A.card*log Y^2
  hL : 8192*(k:ℝ) ≤ L*(c*factor K)
  hk' : 0 < k

theorem average (s : Block A N K L Y k q c R) (a x : ℕ) :
    (∑ y ∈ bucket A q a, cost R q L Y (x+y)) * (q*(factor K*log Y^2)) ≤ 512*(N:ℝ)/L := by
  unfold cost
  rw [sum_comm,sum_mul]
  have hL := s.hk.trans s.hl
  calc
    _ ≤ ∑ p ∈ primes L Y \ q.primeFactors, 512*(N:ℝ)*(1/(p:ℝ)^2) := by
      apply sum_le_sum
      intro p hp
      obtain ⟨hp,hd⟩ := mem_sdiff.mp hp
      obtain ⟨hp',hl,hy⟩ := prime_info.mp hp
      have ht : p ∈ primes K Y := prime_info.mpr ⟨hp',s.hl.trans_lt hl,hy⟩
      have hu : ¬ p ∣ q := fun h => hd (Nat.mem_primeFactors.mpr ⟨hp',h,s.hq.ne'⟩)
      have h := class_collisions s.toSetup s.hq s.he s.hv ht hu (s.hr p ht) a x
      rw [← sum_filter,sum_const,nsmul_eq_mul]
      refine le_trans (b := (128*(N:ℝ)/p)*(4/(p:ℝ))) ?_ ?_
      · rw [mul_right_comm]
        exact mul_le_mul_of_nonneg_right h (by positivity)
      · exact le_of_eq (by ring)
    _ ≤ _ := by
      rw [← mul_sum,div_eq_mul_one_div (512*(N:ℝ))]
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      exact (sum_le_sum_of_subset_of_nonneg sdiff_subset (fun _ _ _ => by positivity)).trans
        (inverse_square (by omega) s.hly)

theorem few_excess (s : Block A N K L Y k q c R) {a : ℕ} (ha : a ∈ fat A k q) (x : ℕ) :
    ∑ y ∈ bucket A q a, cost R q L Y (x+y) ≤ ((bucket A q a).card:ℝ)/8 := by
  have hf := factor_pos K
  have hq := s.hq
  have hl := s.hk.trans s.hl
  have h₀ : 0 < (L:ℝ) := by exact_mod_cast (show 0 < L by omega)
  have h₁ : 0 < log Y := Real.log_pos (by exact_mod_cast (show 1 < Y by have := s.hly;omega))
  apply le_of_mul_le_mul_right _ (show (0:ℝ) < q*(factor K*log Y^2) by positivity)
  apply (average s a x).trans
  rw [div_le_iff₀ h₀]
  have he : (A.card:ℝ) ≤ 2*k*q*(bucket A q a).card := by
    exact_mod_cast (mem_filter.mp ha).2
  have h := s.hc.trans (mul_le_mul_of_nonneg_right he (sq_nonneg _))
  have hk := s.hk'
  apply le_of_mul_le_mul_left _ (by positivity : 0 < (k:ℝ))
  linarith only [mul_le_mul_of_nonneg_right s.hL (Nat.cast_nonneg (α := ℝ) N),
    mul_le_mul_of_nonneg_right h (mul_nonneg h₀.le hf.le)]

end A239428.Classes

namespace A239428.Classes
open Finset Filter OMA.S_oeis_a239428 A239428.Sift A239428.Residues
open Real (log)
open scoped Classical


variable {A : Finset ℕ} {N K L Y q k p : ℕ} {R : ℕ → Finset ℕ} {c : ℝ}

theorem half_clean (s : Block A N K L Y k q c R) {a : ℕ} (ha : a ∈ fat A k q) (x : ℕ) :
    (bucket A q a).card ≤ 2 * ((bucket A q a).filter (fun y => loss R L Y (x+y) ≤ 1/2)).card := by
  let B := bucket A q a
  have ht : ((B.card:ℝ)-(B.filter (fun y => loss R L Y (x+y) ≤ 1/2)).card) ≤
      4*∑ y ∈ B, cost R q L Y (x+y) := by
    rw [← sum_boole,← show (∑ _x ∈ B, (1:ℝ)) = B.card by simp,← sum_sub_distrib,mul_sum]
    apply sum_le_sum
    intro y _
    have := cost_nonneg R q L Y (x+y)
    have := cost_cover R q L Y (x+y)
    split <;> linarith [s.he]
  have hh := few_excess s ha x
  unfold B at ht
  exact_mod_cast (show ((bucket A q a).card:ℝ) ≤
    2*((bucket A q a).filter (fun y => loss R L Y (x+y) ≤ 1/2)).card by linarith)

def compatible (A : Finset ℕ) (k q r : ℕ) :=
  (fat A k q).filter fun a => back q r a ∈ fat A k q

theorem matched {r : ℕ} (hr : r < q) (hm : 3*q < 4*(fat A k q).card) :
    q ≤ 2*(compatible A k q r).card := by
  let F := fat A k q
  let D := F.filter (fun a => back q r a ∉ F)
  have hs : F ⊆ range q := filter_subset ..
  have he : D.card ≤ (range q \ F).card := by
    apply card_le_card_of_injOn (back q r)
    · intro a ha
      exact mem_sdiff.mpr ⟨mem_range.mpr (Nat.mod_lt _ (by omega)),(mem_filter.mp ha).2⟩
    · intro x hx y hy he
      have hx' := mem_range.mp (hs (mem_filter.mp hx).1)
      have hy' := mem_range.mp (hs (mem_filter.mp hy).1)
      have h : x+back q r x ≡ y+back q r x [MOD q] := by
        unfold Nat.ModEq
        rw [back_add hr hx',he,back_add hr hy']
      have ht := Nat.ModEq.add_right_cancel' _ h
      unfold Nat.ModEq at ht
      rwa [Nat.mod_eq_of_lt hx',Nat.mod_eq_of_lt hy'] at ht
  have ht : (compatible A k q r).card + D.card = F.card :=
    card_filter_add_card_filter_not ..
  have hu := card_sdiff_add_card_eq_card hs
  rw [card_range] at hu
  change 3*q < 4*F.card at hm
  omega

end A239428.Classes

namespace A239428.Classes
open Finset Filter OMA.S_oeis_a239428 A239428.Sift A239428.Residues
open Real (log)
open scoped Classical


variable {A : Finset ℕ} {N K L Y q k p : ℕ} {R : ℕ → Finset ℕ} {c : ℝ}

def active (A : Finset ℕ) (k q r : ℕ) :=
  A.filter fun x => x%q ∈ compatible A k q r

theorem active_large {r : ℕ} (hr : r < q) (hm : 3*q < 4*(fat A k q).card) :
    A.card ≤ 4*k*(active A k q r).card := by
  let D := active A k q r
  let I := compatible A k q r
  have ht : Set.MapsTo (fun x => x%q) D I := fun _ h => (mem_filter.mp h).2
  have he (a) (ha : a ∈ I) : A.card ≤ 2*k*q*(bucket D q a).card := by
    have hh : bucket A q a ⊆ bucket D q a := by
      intro x hx
      obtain ⟨hx,h⟩ := mem_filter.mp hx
      exact mem_filter.mpr ⟨mem_filter.mpr ⟨hx,by rwa [h]⟩,h⟩
    exact ((mem_filter.mp (mem_filter.mp ha).1).2).trans (Nat.mul_le_mul_left _ (card_le_card hh))
  have hu := sum_le_sum he
  rw [sum_const,smul_eq_mul,← mul_sum,show ∑ a ∈ I, (bucket D q a).card = D.card
    from (card_eq_sum_card_fiberwise ht).symm] at hu
  apply le_of_mul_le_mul_left _ (by omega : 0 < q)
  change _ ≤ q*(4*k*D.card)
  have hh : q ≤ 2*I.card := matched hr hm
  linarith only [hu,Nat.mul_le_mul_right A.card hh]

theorem pair_many (s : Block A N K L Y k q c R) {r : ℕ} (hr : r < q)
    (hm : 3*q < 4*(fat A k q).card) :
    A.card^2 ≤ 16*k^2*q*((A ×ˢ A).filter fun z =>
      (z.1+z.2)%q=r ∧ loss R L Y (z.1+z.2) ≤ 1/2).card := by
  let P := fun t => t%q=r ∧ loss R L Y t ≤ 1/2
  let D := active A k q r
  let f := fun x => (A.filter fun y => P (x+y)).card
  have h₁ (x) (hx : x ∈ D) : A.card ≤ 4*k*q*f x := by
    let b := back q r (x%q)
    have hb : b ∈ fat A k q := (mem_filter.mp (mem_filter.mp hx).2).2
    have hs : (bucket A q b).filter (fun y => loss R L Y (x+y) ≤ 1/2) ⊆
        A.filter fun y => P (x+y) := by
      intro y hy
      obtain ⟨hy,hL⟩ := mem_filter.mp hy
      obtain ⟨ha,h⟩ := mem_filter.mp hy
      refine mem_filter.mpr ⟨ha,?_,hL⟩
      rw [Nat.add_mod,h]
      exact back_add hr (Nat.mod_lt _ s.hq)
    have ht : (bucket A q b).card ≤ 2*f x :=
      (half_clean s hb x).trans (Nat.mul_le_mul_left _ (card_le_card hs))
    exact (mem_filter.mp hb).2.trans ((Nat.mul_le_mul_left _ ht).trans_eq (by ring))
  have h₂ := sum_le_sum h₁
  rw [sum_const,smul_eq_mul,← mul_sum] at h₂
  have h₃ : ∑ x ∈ D, f x ≤ ∑ x ∈ A, f x :=
    sum_le_sum_of_subset_of_nonneg (filter_subset ..) fun _ _ _ => Nat.zero_le _
  have he : ((A ×ˢ A).filter fun z => P (z.1+z.2)).card = ∑ x ∈ A, f x := by
    rw [card_eq_sum_ones,sum_filter,sum_product]
    apply sum_congr rfl
    intro x hx
    unfold f
    rw [card_eq_sum_ones,sum_filter]
  rw [he]
  have h₀ : A.card ≤ 4*k*D.card := active_large hr hm
  linarith only [Nat.mul_le_mul_right A.card h₀, Nat.mul_le_mul_left (4*k) h₂,
    Nat.mul_le_mul_left (16*k^2*q) h₃]

end A239428.Classes

namespace A239428.Classes
open Finset Filter OMA.S_oeis_a239428 A239428.Sift A239428.Residues
open Real (log)
open scoped Classical

def segment (N q r : ℕ) := bucket (Ioc (2*N) (4*N)) q r

theorem segment_card {N q : ℕ} (h : q ≤ N) (r : ℕ) :
    (segment N q r).card * q ≤ 5*N := by
  have hh : (segment N q r).card ≤ (range (4*N/q+1)).card := by
    apply card_le_card_of_injOn (fun n => n/q)
    · intro n hn
      exact mem_range.mpr (Nat.lt_succ_of_le (Nat.div_le_div_right
        (mem_Ioc.mp (mem_filter.mp hn).1).2))
    · intro x hx y hy he
      have hx' : x%q=r := (mem_filter.mp hx).2
      have hy' : y%q=r := (mem_filter.mp hy).2
      change x/q=y/q at he
      exact (Nat.mod_add_div x q).symm.trans (by rw [he,hx',← hy',Nat.mod_add_div])
  rw [card_range] at hh
  exact (Nat.mul_le_mul_right _ hh).trans (by linarith only [h,Nat.div_mul_le_self (4*N) q])

theorem segment_high (N M q r : ℕ) :
    (segment N q r).filter (fun n => M < a n) = bucket (high N M) q r := by
  ext x
  simp only [segment,high,bucket,mem_filter]
  tauto

theorem upper_pairs {q r : ℕ} {A : Finset ℕ} {N M : ℕ} {W : ℝ} (hw : 0 ≤ W)
    (ha : A ⊆ good N (2*N)) {P : ℕ → Prop} [DecidablePred P]
    (hp : ∀ n, P n → n%q=r)
    (h : ∀ n, P n → (lefts A n).card * W ≤ 24*(N:ℝ)) :
    (((A ×ˢ A).filter fun z => P (z.1+z.2)).card:ℝ) * W ≤
      (bucket (high N M) q r).card * (24*(N:ℝ)) + (segment N q r).card*(2*M*W) := by
  let T := (A ×ˢ A).filter fun z => P (z.1+z.2)
  let I := segment N q r
  let f := fun z : ℕ × ℕ => z.1+z.2
  let F := fun n => T.filter (fun z => f z=n)
  have ht : Set.MapsTo f T I := by
    rintro ⟨x,y⟩ hxy
    obtain ⟨hx,hy⟩ := mem_product.mp (mem_filter.mp hxy).1
    have hh := mem_Ioc.mp (mem_filter.mp (ha hx)).1
    have hh' := mem_Ioc.mp (mem_filter.mp (ha hy)).1
    exact mem_filter.mpr ⟨mem_Ioc.mpr ⟨by unfold f;dsimp;omega,by unfold f;dsimp;omega⟩,hp _ (mem_filter.mp hxy).2⟩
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
      rw [segment_high]

end A239428.Classes

namespace A239428.Classes
open Finset Filter OMA.S_oeis_a239428 A239428.Sift A239428.Residues
open Real (log)
open scoped Classical


variable {A : Finset ℕ} {N K L Y q k p : ℕ} {R : ℕ → Finset ℕ} {c : ℝ}

theorem class_mass {r M : ℕ} (s : Block A N K L Y k q c R) (hc : 0 < c)
    (ha : A ⊆ good N (2*N)) (hr : r < q) (hm : 3*q < 4*(fat A k q).card)
    (hs : 320*(k:ℝ)^2*M*log Y^4 ≤ c^2*N) :
    c^2 * factor L^2 * N ≤ 768*(k:ℝ)^2*q*(bucket (high N M) q r).card := by
  let W := factor L^2*log Y^4
  let P := fun t => t%q=r ∧ loss R L Y t ≤ 1/2
  have hw : 0 ≤ W := by unfold W;positivity
  have h₁ := upper_pairs (M := M) (P := P) (r := r) (q := q) hw ha
    (fun n hn => hn.1) (fun n hn => fiber_bound s.hk s.hl s.hly s.hn s.ha s.hr hn.2)
  have h₂ := mul_le_mul_of_nonneg_right (Nat.cast_le (α := ℝ) |>.mpr (pair_many s hr hm)) hw
  push_cast at h₂
  have hu : (q:ℝ) ≤ N := by
    exact_mod_cast s.hv.trans ((Nat.le_self_pow (by decide : 80 ≠ 0) Y).trans s.hn)
  have hq := s.hq
  have hn : (0:ℝ) < N := (show (0:ℝ) < q by positivity).trans_le hu
  have h₃ : ((segment N q r).card:ℝ)*q ≤ 5*N := by
    exact_mod_cast segment_card (show q ≤ N by exact_mod_cast hu) r
  have h₄ := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) s.hc 2)
    (sq_nonneg (factor L))
  have h₅ := mul_le_mul_of_nonneg_left h₁ (by positivity : (0:ℝ) ≤ 16*(k:ℝ)^2*q)
  have h₆ := mul_le_mul_of_nonneg_right h₃
    (by positivity : (0:ℝ) ≤ (k:ℝ)^2*M*W)
  have h₇ := mul_le_mul_of_nonneg_right hs (by positivity : (0:ℝ) ≤ N*factor L^2)
  unfold W P at *
  apply le_of_mul_le_mul_right _ hn
  linarith only [h₂,h₄,h₅,h₆,h₇]

end A239428.Classes

namespace A239428.Classes
open Finset Filter OMA.S_oeis_a239428 A239428.Sift A239428.Residues
open Real (log)
open scoped Classical


theorem gates (h : ¬ Sift.Runs) :
    ∃ (K : ℕ) (c : ℝ) (A : ℕ → Finset ℕ), 0 < c ∧ ∀ᶠ Y in scales,
      Setup (A Y) (Y^100) K Y ∧ c*↑(Y^100:ℕ) ≤ (A Y).card*log Y^2 ∧
      A Y ⊆ good (Y^100) (2*Y^100) := by
  unfold Sift.Runs at h
  push Not at h
  obtain ⟨H,hh⟩ := h
  have hp : 0 < H := by
    obtain ⟨i,hi,hn⟩ := hh 4
    by_contra! h
    rw [show i=0 by omega] at hn
    exact hn (by decide)
  let K := 2*H+8
  let c : ℝ := 1/(40000*(H:ℝ))
  let P (Y : ℕ) (A : Finset ℕ) := Setup A (Y^100) K Y ∧
    c*↑(Y^100:ℕ) ≤ A.card*log Y^2 ∧ A ⊆ good (Y^100) (2*Y^100)
  refine ⟨K,c,fun Y => Classical.epsilon (P Y),by unfold c;positivity,?_⟩
  have he := (tendsto_pow_atTop (by decide : 100 ≠ 0)).eventually enter_many
  apply Filter.Eventually.filter_mono scales_le
  filter_upwards [he,eventually_ge_atTop K] with Y hY hK
  apply Classical.epsilon_spec (p := P Y)
  obtain ⟨A,ha,hs,hc⟩ := gate_set hh hp hK rfl hY
  have hy : 0 < Y := by unfold K at hK; omega
  refine ⟨A,⟨by unfold K;omega,hK,Nat.pow_le_pow_right hy (by decide),?_,hs⟩,hc,ha⟩
  intro x hx
  have := mem_Ioc.mp (mem_filter.mp (ha hx)).1
  exact mem_range.mpr (by omega)

theorem threshold {K k : ℕ} {c : ℝ} (hc : 0 < c) :
    ∃ L : ℕ, K ≤ L ∧ 8192*(k:ℝ) ≤ L*(c*factor K) := by
  have := factor_pos K
  obtain ⟨b,hb⟩ := exists_nat_gt (8192*(k:ℝ)/(c*factor K))
  exact ⟨max K b,le_max_left ..,(div_le_iff₀ (by positivity)).mp
    (hb.le.trans (by exact_mod_cast le_max_right K b))⟩

end A239428.Classes

namespace A239428.Classes
open Finset Filter OMA.S_oeis_a239428 A239428.Sift A239428.Residues
open Real (log)
open scoped Classical


theorem class_density (h : ¬ Sift.Runs) :
    ∃ (B : ℕ) (δ η : ℝ), 0 < δ ∧ 0 < η ∧ ∀ q, admissible B q → ∀ᶠ Y : ℕ in scales,
      ∀ M : ℕ, M * log Y^4 ≤ η*↑(Y^100:ℕ) → ∀ r < q,
        δ*↑(Y^100:ℕ) ≤ q * ((bucket (high (Y^100) M) q r).card:ℝ) := by
  obtain ⟨K,c,A,hc,hs⟩ := gates h
  obtain ⟨k,B,hk,hb⟩ := rich_scales (A := A) (K := K) hc (hs.mono fun _ hy => ⟨hy.1,hy.2.1⟩)
  obtain ⟨L,hl,hL⟩ := threshold (K := K) (k := k) hc
  have hf := factor_pos L
  refine ⟨B,c^2*factor L^2/(768*k^2),c^2/(320*k^2),by positivity,by positivity,?_⟩
  intro q hq
  filter_upwards [hs,hb q hq,(eventually_ge_atTop L).filter_mono scales_le,
    (eventually_ge_atTop q).filter_mono scales_le] with Y hy hm hy' hv
  obtain ⟨s,he,ha⟩ := hy
  obtain ⟨R,hr⟩ := choose_avoid s.hs
  have hi : Block (A Y) (Y^100) K L Y k q c R :=
    ⟨s,hl,hy',lt_trans Nat.zero_lt_one hq.1,hq.2.1,hv,hr,he,hL,hk⟩
  intro M hM r h'
  rw [div_mul_eq_mul_div,le_div_iff₀ (by positivity)] at hM
  rw [div_mul_eq_mul_div,div_le_iff₀ (by positivity)]
  linarith only [class_mass (M := M) hi hc ha h' hm (by linarith only [hM])]

theorem fixed_level {η : ℝ} (he : 0 < η) (M : ℕ) :
    ∀ᶠ Y : ℕ in scales, M * log Y^4 ≤ η*↑(Y^100:ℕ) := by
  obtain ⟨B,hB⟩ := exists_nat_gt (M/η)
  apply Filter.Eventually.filter_mono scales_le
  filter_upwards [eventually_ge_atTop B,eventually_gt_atTop 0] with Y hb hy
  have h : (M:ℝ) ≤ (Y:ℝ)*η := (div_le_iff₀ he).mp (hB.le.trans (by exact_mod_cast hb))
  have hl : log Y^4 ≤ (Y:ℝ)^4 := pow_le_pow_left₀ (Real.log_natCast_nonneg Y)
    (Real.log_le_self (by positivity)) _
  calc
    _ ≤ ((Y:ℝ)*η)*Y^4 := mul_le_mul h hl (by positivity) (by positivity)
    _ = η*Y^5 := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left
      (by exact_mod_cast Nat.pow_le_pow_right hy (by decide : 5 ≤ 100)) he.le

end A239428.Classes

namespace A239428.Classes
open Finset Filter OMA.S_oeis_a239428 A239428.Sift A239428.Residues
open Real (log)
open scoped Classical


theorem full_interval {q r b D M : ℕ} (h : ∀ n ∈ Ioc b (b+D), M < a n)
    (hr : r < q) (hd : q ∣ D) :
    D ≤ q * (bucket (hits b D M) q r).card := by
  have hq : 0 < q := by omega
  let z := back q r ((b+1)%q)
  have hz : z < q := Nat.mod_lt _ hq
  have he : (b+1+z)%q = r := by
    rw [← Nat.mod_add_mod]
    exact back_add hr (Nat.mod_lt _ hq)
  obtain ⟨d,hd⟩ := hd
  rw [hd]
  apply Nat.mul_le_mul_left
  conv_lhs => rw [← card_range d]
  apply card_le_card_of_injOn (fun i => b+1+z+i*q)
  · intro i hi
    have hl := Nat.mul_le_mul_left q (mem_range.mp hi)
    rw [Nat.mul_succ,mul_comm q i] at hl
    have hu : b+1+z+i*q ∈ Ioc b (b+D) := mem_Ioc.mpr ⟨by omega,by omega⟩
    have ht := h _ hu
    rw [hd] at hu
    exact mem_filter.mpr ⟨mem_filter.mpr ⟨hu,ht⟩,by rw [Nat.add_mul_mod_self_right,he]⟩
  · intro i hi j hj hh
    exact Nat.eq_of_mul_eq_mul_right hq (Nat.add_left_cancel hh)

theorem simultaneous :
    ∃ (B : ℕ) (δ : ℝ), 0 < δ ∧
      ∀ T : Finset ℕ, (∀ q ∈ T, admissible B q) →
      ∀ M D : ℕ, ∃ b > D, ∃ L > D, ∀ q ∈ T, ∀ r < q,
        δ*L ≤ q*((bucket (hits b L M) q r).card:ℝ) := by
  by_cases h : Sift.Runs
  · refine ⟨0,1,one_pos,?_⟩
    intro T ht M D
    let L := (D+1)*(∏ q ∈ T,q)
    have hp : 0 < ∏ q ∈ T,q := prod_pos fun q hq => lt_trans Nat.zero_lt_one (ht q hq).1
    obtain ⟨b,hb,hh⟩ := many_adjacent h D L M
    refine ⟨b,hb,L,(Nat.le_mul_of_pos_right (D+1) hp),?_⟩
    intro q hq r hr
    rw [one_mul]
    exact_mod_cast full_interval hh hr (dvd_mul_of_dvd_right (dvd_prod_of_mem id hq) _)
  obtain ⟨B,δ,η,hδ,hη,he⟩ := class_density h
  refine ⟨B,δ/2,by positivity,?_⟩
  intro T ht M D
  have hs := (eventually_all_finset T).mpr (fun q hq => he _ (ht q hq))
  obtain ⟨Y,hy,hm,hD⟩ := (hs.and ((fixed_level hη M).and
    ((eventually_gt_atTop D).filter_mono scales_le))).exists
  have hv := Nat.le_self_pow (by decide : 100 ≠ 0) Y
  refine ⟨2*Y^100,by omega,2*Y^100,by omega,?_⟩
  intro q hq r hr
  have hh : hits (2*Y^100) (2*Y^100) M = high (Y^100) M := by
    unfold hits high
    rw [show 2*Y^100+2*Y^100=4*Y^100 by omega]
  rw [hh,Nat.cast_mul,Nat.cast_ofNat]
  linarith only [hy q hq M hm r hr]

end A239428.Classes

namespace A239428.Moment
open Finset Filter OMA.S_oeis_a239428 A239428.Sift
open Triple (unitFactor base unit_pos base_pos base_log)
open Real (log)
open scoped Classical


noncomputable def rest (K Y : ℕ) (P : Finset ℕ) :=
  ∏ p ∈ primes K Y \ P, unitFactor p

theorem rest_pos (K Y : ℕ) (P : Finset ℕ) : 0 < rest K Y P :=
  prod_pos fun _ h => unit_pos (prime_info.mp (mem_sdiff.mp h).1).1

theorem product {K Y : ℕ} {P : Finset ℕ} (hk : 8 ≤ K) (hy : K ≤ Y)
    (hs : P ⊆ primes K Y) :
    (base K*log Y*rest K Y P)^4 ≤ ∏ p ∈ P, (1+Translates.v 4 p) := by
  have hp (p) (h : p ∈ P) : 2*4 < p := hk.trans_lt (prime_info.mp (hs h)).2.1
  have h₀ : 0 ≤ ∏ p ∈ P, (1+Translates.v 4 p) := prod_nonneg fun p h =>
    add_nonneg zero_le_one (Translates.v_bounds (by decide) (hp p h)).1.le
  have h₁ : 1 ≤ (∏ p ∈ P, (1+Translates.v 4 p)) * (∏ p ∈ P, unitFactor p)^4 := by
    rw [← prod_pow,← prod_mul_distrib]
    exact one_le_prod fun p h => Translates.bernoulli (hp p h)
  have h₂ : base Y = rest K Y P * (∏ p ∈ P, unitFactor p) * base K := by
    rw [rest,prod_sdiff hs]
    exact (prod_sdiff (Nat.primesLE_mono hy) (f := unitFactor)).symm
  have h₃ := base_log Y (by omega)
  have hl : base K*log Y*rest K Y P*(∏ p ∈ P, unitFactor p) ≤ 1 := by
    rw [h₂] at h₃
    linarith only [h₃]
  have hu := base_pos K
  have hv := rest_pos K Y P
  have hw := Real.log_natCast_nonneg Y
  have hh := pow_le_pow_left₀ (show 0 ≤ base K*log Y*rest K Y P*(∏ p ∈ P, unitFactor p)
    from mul_nonneg (by positivity) (prod_nonneg fun _ h =>
      (unit_pos (prime_info.mp (hs h)).1).le)) hl 4
  rw [mul_pow (base K*log Y*rest K Y P),one_pow] at hh
  linarith only [mul_le_mul_of_nonneg_left hh h₀,
    mul_le_mul_of_nonneg_left h₁ (show 0 ≤ (base K*log Y*rest K Y P)^4 by positivity)]

end A239428.Moment

namespace A239428.Moment
open Finset Filter OMA.S_oeis_a239428 A239428.Sift
open Triple (unitFactor base unit_pos base_pos base_log)
open Real (log)
open scoped Classical


theorem sieve {K Y X : ℕ} {P A : Finset ℕ} (hk : 8 ≤ K) (hy : K ≤ Y)
    (hs : P ⊆ primes K Y) (hx : Y^160 ≤ X) (hA : A ⊆ range X)
    (ha : ∀ p ∈ P, (support A p).card + 4 ≤ p) :
    A.card*(base K*log Y*rest K Y P)^4 ≤ 4*X := by
  have ht : Tests v4 P (test v4 A) := by
    apply admissible_aux (fun _ h => (prime_info.mp (hs h)).1)
      (fun _ h => v4_bounds (by have := (prime_info.mp (hs h)).2.1;omega))
    intro p h
    have hp := (prime_info.mp (hs h)).2.1
    apply cost_aux (v4_bounds (show 9 ≤ p by omega)).1 (by have := ha p h;omega)
    have hl : (9:ℝ) ≤ p := by exact_mod_cast (show 9 ≤ p by omega)
    have hu : ((support A p).card:ℝ)+4 ≤ p := by exact_mod_cast ha p h
    rw [v4,div_mul_eq_mul_div,div_le_iff₀ (by linarith : (0:ℝ) < p-4)]
    nlinarith
  have hh := sieve_bound ht (Y := Y^4) (Nat.one_le_pow 4 Y (by omega))
    (by rwa [← pow_mul]) hA (by intro x h p _;exact if_pos (mem_image.mpr ⟨x,h,rfl⟩))
  have he := (product hk hy hs).trans (Translates.keep hk hy (by decide : 1≤4) hk hs)
  have hv : Translates.v 4 = v4 := by ext; simp [Translates.v,v4]
  rw [hv] at he
  linarith only [hh,mul_le_mul_of_nonneg_left he (Nat.cast_nonneg (α := ℝ) A.card)]

structure Gate (A : Finset ℕ) (N Y v : ℕ) : Prop where
  small : A ⊆ good N (2*N)
  hy : Y ≤ N
  hv : 0 < v
  prime : ∀ x ∈ A, (2*x-1).Prime ∧
    ((2*x+v-1).Prime ∨ ∃ t : ℕ, Y < t ∧ t.Prime ∧ 2*t = 2*x+v-1)

def offset (j : ℕ) (b : Bool) := if b then 2*j else 2*j+1

theorem affine {j x Y : ℕ} {b : Bool} (hx : Y < x) (hg : gateAt j b x) :
    (2*x+offset j b-1).Prime ∨
      ∃ t : ℕ, Y < t ∧ t.Prime ∧ 2*t = 2*x+offset j b-1 := by
  cases b
  · exact Or.inr ⟨x+j,by omega,hg,by simp [offset];omega⟩
  · left
    rwa [show 2*x+offset j true-1=2*(x+j)-1 by simp [offset];omega]

end A239428.Moment

namespace A239428.Moment
open Finset Filter OMA.S_oeis_a239428 A239428.Sift
open Triple (unitFactor base unit_pos base_pos base_log)
open Real (log)
open scoped Classical


variable {A : Finset ℕ} {N Y v p d K r : ℕ}

def line (p v x : ℕ) := (2*x+(v-1))%p

theorem avoid (g : Gate A N Y v) (hp : p.Prime) (hl : 2 < p) (hu : p ≤ Y)
    {x : ℕ} (hx : x ∈ A) : line p v x ≠ 0 ∧ line p v x ≠ v := by
  have hv := g.hv
  have h := (mem_Ioc.mp (mem_filter.mp (g.small hx)).1).1
  have hy := g.hy
  obtain ⟨h₁,h₂⟩ := g.prime x hx
  unfold line
  constructor
  · intro he
    have hs : p ∣ 2*x+v-1 := by
      rw [show 2*x+v-1=2*x+(v-1) by omega]
      exact Nat.dvd_iff_mod_eq_zero.mpr he
    rcases h₂ with h₂|⟨t,ht,hpr,heq⟩
    · exact Nat.not_prime_of_dvd_of_lt hs hp.two_le (by omega) h₂
    rw [← heq] at hs
    have ht' := (hp.dvd_mul.mp hs).resolve_left (fun hd => hl.not_ge (Nat.le_of_dvd (by decide) hd))
    exact Nat.not_prime_of_dvd_of_lt ht' hp.two_le (by omega) hpr
  · intro he
    have hh : 2*x-1+v ≡ 0+v [MOD p] := by
      rw [show 2*x-1+v=2*x+(v-1) by omega,zero_add]
      exact he.trans (by rw [← he,Nat.mod_mod])
    have ht : (2*x-1)%p=0 := by simpa [Nat.ModEq] using Nat.ModEq.add_right_cancel' v hh
    exact Nat.not_prime_of_dvd_of_lt (Nat.dvd_iff_mod_eq_zero.mpr ht) hp.two_le (by omega) h₁

def rows (A : Finset ℕ) (d : ℕ) := A.filter fun x => x+d ∈ A

theorem line_count (A : Finset ℕ) (v : ℕ) (hp : p.Prime) (hl : 2 < p) :
    (support A p).card ≤ (A.image (line p v)).card := by
  apply card_le_card_of_injOn (line p v)
  · intro r hr
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hr
    refine mem_image.mpr ⟨x,hx,?_⟩
    rw [line,line,Nat.add_mod,Nat.add_mod (2*(x%p)),Nat.mul_mod_mod]
  · intro r hr s hs he
    have ht : 2*r+(v-1) ≡ 2*s+(v-1) [MOD p] := he
    have hc := hp.coprime_iff_not_dvd.mpr (show ¬p ∣ 2 by
      intro h;exact hl.not_ge (Nat.le_of_dvd (by decide) h))
    have hh := Nat.ModEq.cancel_left_of_coprime hc (Nat.ModEq.add_right_cancel' _ ht)
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hr
    obtain ⟨y,hy,rfl⟩ := mem_image.mp hs
    unfold Nat.ModEq at hh
    rwa [Nat.mod_mod,Nat.mod_mod] at hh

end A239428.Moment

namespace A239428.Moment
open Finset Filter OMA.S_oeis_a239428 A239428.Sift
open Triple (unitFactor base unit_pos base_pos base_log)
open Real (log)
open scoped Classical


variable {A : Finset ℕ} {N Y v p d K r : ℕ}

theorem slots (g : Gate A N Y v) (hp : p.Prime) (hl : 2 < p) (hu : p ≤ Y)
    (hv : v < p) (hd : v < d)
    (h₁ : ¬p ∣ 2*d) (h₂ : ¬p ∣ 2*d+v) (h₃ : ¬p ∣ 2*d-v) :
    (support (rows A d) p).card+4 ≤ p := by
  let z := Residues.back p 0 ((2*d)%p)
  let w := Residues.back p v ((2*d)%p)
  have hz : z < p := Nat.mod_lt _ hp.pos
  have hw : w < p := Nat.mod_lt _ hp.pos
  have he : (2*d+z)%p=0 := by
    rw [← Nat.mod_add_mod]
    exact Residues.back_add hp.pos (Nat.mod_lt _ hp.pos)
  have hf : (2*d+w)%p=v := by
    rw [← Nat.mod_add_mod]
    exact Residues.back_add hv (Nat.mod_lt _ hp.pos)
  have h₀ := g.hv
  have hza : z ≠ 0 := by
    intro h
    rw [h,add_zero] at he
    exact h₁ (Nat.dvd_iff_mod_eq_zero.mpr he)
  have hzb : z ≠ v := fun h => h₂ (Nat.dvd_iff_mod_eq_zero.mpr (by rwa [← h]))
  have hwa : w ≠ 0 := by
    intro h
    rw [h,add_zero] at hf
    have hh : 2*d-v+v ≡ 0+v [MOD p] := by
      rw [Nat.sub_add_cancel (by omega),zero_add]
      exact hf.trans (Nat.mod_eq_of_lt hv).symm
    apply h₃
    rw [Nat.dvd_iff_mod_eq_zero]
    simpa [Nat.ModEq] using Nat.ModEq.add_right_cancel' v hh
  have hwb : w ≠ v := by
    intro h
    rw [h] at hf
    have hh : 2*d+v ≡ 0+v [MOD p] := by
      rw [zero_add]
      exact hf.trans (Nat.mod_eq_of_lt hv).symm
    apply h₁
    rw [Nat.dvd_iff_mod_eq_zero]
    simpa [Nat.ModEq] using Nat.ModEq.add_right_cancel' v hh
  have hzw : z ≠ w := by intro h;rw [h,hf] at he;omega
  let B : Finset ℕ := {z,w,v,0}
  have hb : (B : Finset ℕ).card=4 := by
    simp [B,hza,hzb,hwa,hwb,hzw,h₀.ne']
  let F := (rows A d).image (line p v)
  have hdis : Disjoint F B := by
    apply disjoint_left.mpr
    intro y hy hy'
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hy
    obtain ⟨hx,hx'⟩ := mem_filter.mp hx
    have h := avoid g hp hl hu hx
    have h' := avoid g hp hl hu hx'
    have hs : line p v (x+d) = (2*d + line p v x)%p := by
      rw [line,line,Nat.add_mod_mod,show 2*(x+d)+(v-1)=2*d+(2*x+(v-1)) by ring]
    simp only [B,mem_insert,mem_singleton] at hy'
    rcases hy' with ha|ha|ha|ha
    · exact h'.1 (by rw [hs,ha,he])
    · exact h'.2 (by rw [hs,ha,hf])
    · exact h.2 ha
    · exact h.1 ha
  have sub : F ∪ B ⊆ range p := by
    intro t ht
    apply mem_range.mpr
    rcases mem_union.mp ht with hh|hh
    · obtain ⟨x,_,rfl⟩ := mem_image.mp hh
      exact Nat.mod_lt _ hp.pos
    simp only [B,mem_insert,mem_singleton] at hh
    omega
  have hcard := card_le_card sub
  rw [card_union_of_disjoint hdis,hb,card_range] at hcard
  exact (Nat.add_le_add_right (line_count _ _ hp hl) _).trans hcard

end A239428.Moment

namespace A239428.Moment
open Finset Filter OMA.S_oeis_a239428 A239428.Sift
open Triple (unitFactor base unit_pos base_pos base_log)
open Real (log)
open scoped Classical


variable {A : Finset ℕ} {N Y v p d K r : ℕ}

def excluded (K Y d v : ℕ) :=
  ((primes K Y) ∩ (2*d).primeFactors) ∪ ((primes K Y) ∩ (2*d+v).primeFactors) ∪
    ((primes K Y) ∩ (2*d-v).primeFactors)

def allowed (K Y d v : ℕ) := primes K Y \ excluded K Y d v

theorem rows_le (g : Gate A N Y v) (hk : 8 ≤ K) (hy : K ≤ Y) (hn : Y^160 ≤ N)
    (hv : v ≤ K) (hd : v < d) :
    ((rows A d).card:ℝ)*(base K*log Y*rest K Y (allowed K Y d v))^4 ≤ 12*N := by
  have ht : rows A d ⊆ range (3*N) := by
    intro x hx
    have := mem_Ioc.mp (mem_filter.mp (g.small (mem_filter.mp hx).1)).1
    exact mem_range.mpr (by omega)
  have hs : allowed K Y d v ⊆ primes K Y := sdiff_subset
  have h (p) (hp : p ∈ allowed K Y d v) : (support (rows A d) p).card+4 ≤ p := by
    obtain ⟨h₁,h₂⟩ := mem_sdiff.mp hp
    obtain ⟨hp',hl,hu⟩ := prime_info.mp h₁
    simp only [excluded,mem_union,mem_inter,h₁,true_and,Nat.mem_primeFactors,hp'] at h₂
    exact slots g hp' (by omega) hu (by omega) hd (by intro h; apply h₂; simp [h];omega) (by intro h; apply h₂; simp [h];omega)
      (by intro h; apply h₂; simp [h];omega)
  have hh := sieve hk hy hs (by omega : Y^160 ≤ 3*N) ht h
  push_cast at hh
  linarith

theorem penalty (hp : p.Prime) (hk : 24*r ≤ K) (hl : K < p) :
    1 ≤ unitFactor p ^ (12*r) * (1+(K:ℝ)/p) := by
  have h₀ := hp.pos
  have h₁ : (K:ℝ) ≤ p := by exact_mod_cast hl.le
  have h₂ : (24:ℝ)*r ≤ K := by exact_mod_cast hk
  have hp' : (1:ℝ) ≤ p := by exact_mod_cast hp.one_lt.le
  have hh : 1-(12:ℝ)*r/p ≤ unitFactor p ^ (12*r) := by
    have he := one_add_mul_le_pow
      (show (-2:ℝ) ≤ -(p:ℝ)⁻¹ by linarith [inv_le_one_of_one_le₀ hp']) (12*r)
    push_cast at he
    simpa [unitFactor,sub_eq_add_neg,div_eq_mul_inv] using he
  apply le_trans _ (mul_le_mul_of_nonneg_right hh (by positivity : 0 ≤ 1+(K:ℝ)/p))
  field_simp
  nlinarith [mul_le_mul_of_nonneg_left h₁ (Nat.cast_nonneg (α := ℝ) r),
    mul_le_mul_of_nonneg_right h₂ (Nat.cast_nonneg (α := ℝ) p)]

end A239428.Moment

namespace A239428.Moment
open Finset Filter OMA.S_oeis_a239428 A239428.Sift
open Triple (unitFactor base unit_pos base_pos base_log)
open Real (log)
open scoped Classical


variable {A : Finset ℕ} {N Y v p d K r : ℕ}

noncomputable def extra (K : ℕ) (B : Finset ℕ) :=
  ∏ p ∈ B, (1+(K:ℝ)/p)

theorem extra_nonneg (K : ℕ) (B : Finset ℕ) : 0 ≤ extra K B :=
  prod_nonneg fun _ _ => by positivity

theorem extra_union (K : ℕ) (B C : Finset ℕ) :
    extra K (B ∪ C) ≤ extra K B * extra K C := by
  have he : 1 ≤ extra K (B ∩ C) :=
    one_le_prod fun i _ => le_add_of_nonneg_right (by positivity)
  exact (le_mul_of_one_le_right (extra_nonneg K _) he).trans_eq prod_union_inter

theorem excluded_sub (K Y d v : ℕ) : excluded K Y d v ⊆ primes K Y := by
  intro p hp
  simp only [excluded,mem_union,mem_inter] at hp
  tauto

noncomputable def burden (K Y d v : ℕ) :=
  Collision.weight K Y (2*d) + Collision.weight K Y (2*d+v) + Collision.weight K Y (2*d-v)

theorem paid (hk : 24*r ≤ K) (Y d v : ℕ) :
    1 ≤ rest K Y (allowed K Y d v) ^ (4*r) * burden K Y d v := by
  let P := excluded K Y d v
  let B := burden K Y d v
  have hb : 0 < B := add_pos (add_pos (Collision.positive ..) (Collision.positive ..))
    (Collision.positive ..)
  have hm : extra K P ≤ B^3 := by
    have h₁ := (Collision.positive K Y (2*d)).le
    have h₂ := (Collision.positive K Y (2*d+v)).le
    have h₃ := (Collision.positive K Y (2*d-v)).le
    apply le_trans (extra_union K _ _)
    apply le_trans (mul_le_mul_of_nonneg_right (extra_union K _ _) (extra_nonneg K _))
    change Collision.weight K Y (2*d) * Collision.weight K Y (2*d+v) *
      Collision.weight K Y (2*d-v) ≤ _
    rw [pow_succ,sq]
    unfold B burden
    gcongr <;> linarith
  have hr : rest K Y (allowed K Y d v) = ∏ p ∈ P, unitFactor p := by
    rw [rest,allowed,Finset.sdiff_sdiff_eq_self (excluded_sub ..)]
  let t := rest K Y (allowed K Y d v)
  have ht : 1 ≤ t^(12*r)*extra K P := by
    unfold t
    rw [hr,extra,← prod_pow,← prod_mul_distrib]
    apply one_le_prod
    intro p hp
    have h := prime_info.mp (excluded_sub K Y d v hp)
    exact penalty h.1 hk h.2.1
  have hs : 0 < t := rest_pos ..
  have hu := ht.trans (mul_le_mul_of_nonneg_left hm (by positivity))
  rw [show 12*r=(4*r)*3 by ring,pow_mul,← mul_pow] at hu
  change 1 ≤ t^(4*r)*B
  exact le_of_pow_le_pow_left₀ (by decide : (3:ℕ) ≠ 0) (by positivity)
    (by rw [one_pow];exact hu)

end A239428.Moment

namespace A239428.Moment
open Finset Filter OMA.S_oeis_a239428 A239428.Sift
open Triple (unitFactor base unit_pos base_pos base_log)
open Real (log)
open scoped Classical


variable {A : Finset ℕ} {N Y v p d K r : ℕ}

theorem row_power (g : Gate A N Y v) (hk : 8 ≤ K) (hy : K ≤ Y) (hn : Y^160 ≤ N)
    (hv : v ≤ K) (hd : v < d) (hr : 24*r ≤ K) :
    (((rows A d).card:ℝ)*(base K*log Y)^4)^r ≤ (12*(N:ℝ))^r * burden K Y d v := by
  have h := rows_le g hk hy hn hv hd
  rw [mul_pow (_*_)] at h
  rw [← mul_assoc] at h
  have hb := paid hr Y d v
  have ht := rest_pos K Y (allowed K Y d v)
  have hu : 0 < burden K Y d v := add_pos (add_pos (Collision.positive ..) (Collision.positive ..))
    (Collision.positive ..)
  refine (le_mul_of_one_le_right (by positivity) hb).trans ?_
  rw [← mul_assoc,pow_mul,← mul_pow]
  exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) h r) hu.le

theorem weight_sum {I : Finset ℕ} {f : ℕ → ℕ} {X : ℕ}
    (hk : 1 ≤ K) (hy : K ≤ Y) (hi : Set.InjOn f ↑I)
    (hx : ∀ d ∈ I, 0 < f d ∧ f d ≤ X) :
    ∑ d ∈ I, Collision.weight K Y (f d) ≤ X*(3:ℝ) := by
  rw [← sum_image hi]
  have hs : I.image f ⊆ Icc 1 X := by
    intro z hz
    obtain ⟨d,hd,rfl⟩ := mem_image.mp hz
    exact mem_Icc.mpr (hx d hd)
  apply le_trans (sum_le_sum_of_subset_of_nonneg hs (fun _ _ _ => (Collision.positive ..).le))
  have he : Icc 1 X = (range X).image (·+1) := by
    ext d
    simp only [mem_image,mem_Icc,mem_range]
    constructor
    · intro h
      exact ⟨d-1,by omega,by omega⟩
    · rintro ⟨i,hi,rfl⟩
      omega
  rw [he,sum_image (by intro x _ y _ he;exact Nat.add_right_cancel he)]
  exact Collision.mean hk hy _

theorem burden_sum (N v : ℕ) (hk : 1 ≤ K) (hy : K ≤ Y) :
    ∑ d ∈ Ioc v (5*N), burden K Y d v ≤ 135*(N:ℝ) := by
  have ht {f : ℕ → ℕ} (hi : Set.InjOn f ↑(Ioc v (5*N)))
      (hx : ∀ d ∈ Ioc v (5*N), 0 < f d ∧ f d ≤ 15*N) :=
    weight_sum hk hy hi hx
  simp only [burden,sum_add_distrib]
  have h₁ := ht (f := fun d => 2*d) (by intro x _ y _ he;dsimp at he;omega)
    (by intro d hd;have := mem_Ioc.mp hd;omega)
  have h₂ := ht (f := fun d => 2*d+v) (by intro x _ y _ he;dsimp at he;omega)
    (by intro d hd;have := mem_Ioc.mp hd;omega)
  have h₃ := ht (f := fun d => 2*d-v) (by
    intro x hx y hy he
    have := mem_Ioc.mp hx
    have := mem_Ioc.mp hy
    dsimp at he
    omega) (by intro d hd;have := mem_Ioc.mp hd;omega)
  push_cast at h₁ h₂ h₃
  linarith only [h₁,h₂,h₃]

end A239428.Moment

namespace A239428.Moment
open Finset Filter OMA.S_oeis_a239428 A239428.Sift
open Triple (unitFactor base unit_pos base_pos base_log)
open Real (log)
open scoped Classical


variable {A : Finset ℕ} {N Y v p d K r : ℕ}

theorem small_rows (g : Gate A N Y v) (d K : ℕ) :
    ((rows A d).card:ℝ)*(base K*log Y)^4 ≤ (12*(N:ℝ))*log Y^4 := by
  have hu : base K ≤ 1 := by
    apply prod_le_one (fun _ h => (unit_pos (Nat.mem_primesLE.mp h).2).le)
    exact fun _ _ => sub_le_self _ (by positivity)
  have hh : (rows A d).card ≤ 12*N := by
    apply le_trans (card_le_card ((filter_subset ..).trans
      (g.small.trans (filter_subset ..))))
    rw [Nat.card_Ioc]
    omega
  have ht := base_pos K
  have hw := Real.log_natCast_nonneg Y
  exact mul_le_mul (by exact_mod_cast hh)
    (pow_le_pow_left₀ (by positivity) (mul_le_of_le_one_left hw hu) _) (by positivity) (by positivity)

theorem sum_rows (g : Gate A N Y v) (hk : 8 ≤ K) (hy : K ≤ Y) (hn : Y^160 ≤ N)
    (hv : v ≤ K) (hr : 24*r ≤ K) (hs : ((v:ℝ)+1)*(log Y)^(4*r) ≤ N) :
    (∑ d ∈ Icc 0 (5*N), (((rows A d).card:ℝ)*(base K*log Y)^4)^r) ≤
    136*N*(12*(N:ℝ))^r := by
  let f := fun d => (((rows A d).card:ℝ)*(base K*log Y)^4)^r
  have h₁ : ∑ d ∈ range (v+1), f d ≤ N*(12*(N:ℝ))^r := by
    calc
      _ ≤ ∑ _ ∈ range (v+1), ((12*(N:ℝ))*log Y^4)^r :=
        sum_le_sum fun d _ => pow_le_pow_left₀ (by positivity) (small_rows g d K) r
      _ = ((v:ℝ)+1)*log Y^(4*r)*(12*(N:ℝ))^r := by
        rw [sum_const,nsmul_eq_mul,card_range,Nat.cast_add_one,mul_pow (12*_),pow_mul]
        ring
      _ ≤ _ := mul_le_mul_of_nonneg_right hs (by positivity)
  have h₂ := sum_le_sum (s := Ioc v (5*N))
    (fun d hd => row_power g hk hy hn hv (mem_Ioc.mp hd).1 hr)
  rw [← mul_sum] at h₂
  have hu := h₂.trans (mul_le_mul_of_nonneg_left (burden_sum N v (by omega) hy) (by positivity))
  have he : Icc 0 (5*N) ⊆ range (v+1) ∪ Ioc v (5*N) := by
    intro x hx
    simp only [mem_union,mem_range,mem_Ioc,mem_Icc] at *
    omega
  have hd : Disjoint (range (v+1)) (Ioc v (5*N)) := by
    simp only [disjoint_left,mem_range,mem_Ioc]
    omega
  apply le_trans (sum_le_sum_of_subset_of_nonneg (f := f) he (by
    intro i _ _;unfold f;positivity))
  rw [sum_union hd]
  unfold f at *
  linarith only [h₁,hu]

theorem negligible (K r : ℕ) : ∀ᶠ Y : ℕ in atTop,
    ((K:ℝ)+1)*log Y^(4*r) ≤ ↑(Y^200:ℕ) := by
  filter_upwards [(Short.log_power (4*r)).eventually (gt_mem_nhds
    (by positivity : (0:ℝ)<1/(K+1:ℝ))),eventually_gt_atTop 0] with Y hh hy
  have he := (div_lt_div_iff₀ (by positivity : (0:ℝ)<Y)
    (by positivity : (0:ℝ)<K+1)).mp hh
  apply le_trans _ (Nat.cast_le.mpr (Nat.le_self_pow (by decide : 200 ≠ 0) Y))
  linarith

end A239428.Moment

namespace A239428.Spectrum
open Finset Filter Moment
open Triple (base base_pos)
open Real (log)
open scoped Classical ComplexConjugate
noncomputable section
variable {P : ℕ} [NeZero P] {A : Finset ℕ} {N Y K v r : ℕ}


def differences (A : Finset ℕ) (t : ZMod P) :=
  (A ×ˢ A).filter fun z => (z.1:ZMod P) - z.2 = t
def sums (A : Finset ℕ) (t : ZMod P) :=
  (A ×ˢ A).filter fun z => (z.1:ZMod P) + z.2 = t
def corr (A : Finset ℕ) (Y : ℕ) (t : ZMod P) : ℝ :=
  log Y^4/P*(differences A t).card
def counts (A : Finset ℕ) (Y : ℕ) (t : ZMod P) : ℝ :=
  log Y^4/P*(sums A t).card

theorem pairs_small (g : Gate A N Y v) {x : ℕ} (hx : x ∈ A) :
    N < x ∧ x ≤ 2*N := mem_Ioc.mp (mem_filter.mp (g.small hx)).1

theorem forward (g : Gate A N Y v) (hp : P=5*N) {t : ZMod P} (ht : t.val ≤ 2*N)
    {x y : ℕ} (h : (x,y) ∈ differences A t) : x=y+t.val ∧ y ∈ rows A t.val := by
  obtain ⟨h,he⟩ := mem_filter.mp h
  obtain ⟨hx,hy⟩ := mem_product.mp h
  have h₁ := pairs_small g hx
  have h₂ := pairs_small g hy
  have hh : (x:ZMod P)=↑(y+t.val) := by
    rw [Nat.cast_add,ZMod.natCast_zmod_val,add_comm]
    exact sub_eq_iff_eq_add.mp he
  have hw := congrArg ZMod.val hh
  rw [ZMod.val_natCast_of_lt (by omega),ZMod.val_natCast_of_lt (by omega)] at hw
  exact ⟨hw,mem_filter.mpr ⟨hy,by rwa [← hw]⟩⟩

theorem small_side (g : Gate A N Y v) (hp : P=5*N) {t : ZMod P} (ht : t.val ≤ 2*N) :
    (differences A t).card ≤ (rows A t.val).card := by
  apply card_le_card_of_injOn Prod.snd
  · rintro ⟨x,y⟩ h
    exact (forward g hp ht h).2
  · rintro ⟨x,y⟩ h ⟨x',y'⟩ h' he
    exact Prod.ext (by
      have := (forward g hp ht h).1
      have := (forward g hp ht h').1
      change y=y' at he
      change x=x'
      omega) he

end

end A239428.Spectrum

namespace A239428.Spectrum
open Finset Filter Moment
open Triple (base base_pos)
open Real (log)
open scoped Classical ComplexConjugate
noncomputable section
variable {P : ℕ} [NeZero P] {A : Finset ℕ} {N Y K v r : ℕ}


theorem orientation (g : Gate A N Y v) (hp : P=5*N) (t : ZMod P) :
    (differences A t).card ≤ (rows A t.val).card ∨
    (differences A t).card ≤ (rows A (-t).val).card := by
  by_cases ht : t.val ≤ 2*N
  · exact Or.inl (small_side g hp ht)
  right
  rcases (differences A t).eq_empty_or_nonempty with he|⟨⟨x,y⟩,hx⟩
  · simp [he]
  have hn : (-t).val ≤ 2*N := by
    obtain ⟨h,he⟩ := mem_filter.mp hx
    obtain ⟨hx,hy⟩ := mem_product.mp h
    change (x:ZMod P)-y=t at he
    have := pairs_small g hx
    have := pairs_small g hy
    rcases le_total y x with h'|h'
    · rw [← Nat.cast_sub h'] at he
      rw [← he,ZMod.val_natCast_of_lt (by omega)] at ht
      omega
    · rw [← he,neg_sub,← Nat.cast_sub h',ZMod.val_natCast_of_lt (by omega)]
      omega
  apply le_trans _ (small_side g hp hn)
  apply card_le_card_of_injOn Prod.swap
  · rintro ⟨x,y⟩ h
    obtain ⟨h,he⟩ := mem_filter.mp h
    obtain ⟨hx,hy⟩ := mem_product.mp h
    exact mem_filter.mpr ⟨mem_product.mpr ⟨hy,hx⟩,by rw [← he,neg_sub];rfl⟩
  · exact Prod.swap_injective.injOn

theorem transport (g : Gate A N Y v) (hp : P=5*N) (f : ℕ → ℝ)
    (hf : Monotone f) (h₀ : ∀ x, 0 ≤ f x) :
    (∑ t : ZMod P, f (differences A t).card) ≤ 2*∑ d ∈ Icc 0 (5*N), f (rows A d).card := by
  let F := fun t : ZMod P => f (rows A t.val).card
  have ht (t : ZMod P) (_ : t ∈ univ) : f (differences A t).card ≤ F t + F (-t) := by
    rcases orientation g hp t with h|h
    · exact (hf h).trans (le_add_of_nonneg_right (h₀ _))
    · exact (hf h).trans (le_add_of_nonneg_left (h₀ _))
  apply (sum_le_sum ht).trans
  have he : (∑ t, F (-t)) = ∑ t, F t := Equiv.sum_comp (Equiv.neg (ZMod P)) F
  rw [sum_add_distrib,he,← two_mul]
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  have hs : univ.image (ZMod.val : ZMod P → ℕ) ⊆ Icc 0 (5*N) := by
    intro x hx
    obtain ⟨t,_,rfl⟩ := mem_image.mp hx
    exact mem_Icc.mpr ⟨by omega,by have := t.val_lt;omega⟩
  refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg hs (fun _ _ _ => h₀ _))
  rw [sum_image (ZMod.val_injective P).injOn]

end

end A239428.Spectrum

namespace A239428.Spectrum
open Finset Filter Moment
open Triple (base base_pos)
open Real (log)
open scoped Classical ComplexConjugate
noncomputable section
variable {P : ℕ} [NeZero P] {A : Finset ℕ} {N Y K v r : ℕ}


def scale (K : ℕ) : ℝ := 12/(base K)^4

theorem scale_pos (K : ℕ) : 0 < scale K := by
  have := base_pos K
  unfold scale
  positivity

theorem moment (g : Gate A N Y v) (hp : P=5*N)
    (hk : 8 ≤ K) (hy : K ≤ Y) (hn : Y^160 ≤ N) (hv : v ≤ K)
    (hr : 24*r ≤ K) (hs : ((v:ℝ)+1)*(log Y)^(4*r) ≤ N) :
    (∑ t : ZMod P, corr A Y t ^ r) ≤ 60*P*scale K^r := by
  have hh := sum_rows g hk hy hn hv hr hs
  let f := fun x : ℕ => ((x:ℝ)*(base K*log Y)^4)^r
  have h : Monotone f := by
    intro a b hab
    unfold f
    gcongr
  have he := (transport g hp f h (fun x => by unfold f;positivity)).trans
    (mul_le_mul_of_nonneg_left hh (by norm_num))
  have hb := base_pos K
  have hP : (P:ℝ) = 5*N := by exact_mod_cast hp
  have hq : 0 < (P:ℝ) := by exact_mod_cast NeZero.pos P
  apply le_of_mul_le_mul_right _ (by positivity : 0 < ((P:ℝ)*base K^4)^r)
  rw [sum_mul, mul_assoc (60*_),← mul_pow]
  have hs' (t : ZMod P) :
      corr A Y t ^ r * ((P:ℝ)*base K^4)^r = f (differences A t).card := by
    rw [← mul_pow,corr]
    unfold f
    congr 1
    field_simp
  simp_rw [hs']
  apply he.trans
  rw [show scale K*(P*base K^4)=12*(P:ℝ) by unfold scale;field_simp]
  rw [← mul_assoc]
  exact mul_le_mul (by linarith only [hP,Nat.cast_nonneg (α := ℝ) N])
    (by gcongr;omega) (by positivity) (by positivity)

end

end A239428.Spectrum

namespace A239428.Spectrum
open Finset Filter Moment
open Triple (base base_pos)
open Real (log)
open scoped Classical ComplexConjugate
noncomputable section
variable {P : ℕ} [NeZero P] {A : Finset ℕ} {N Y K v r : ℕ}


open AddChar ZMod

def synth (w : ZMod P → ℂ) (t : ZMod P) : ℂ :=
  ∑ z, w z * stdAddChar (z*t)

theorem orth (a : ZMod P) :
    ∑ t : ZMod P, stdAddChar (a*t) = if a=0 then (P:ℂ) else 0 := by
  split_ifs with h
  · simp only [h,zero_mul,map_zero_eq_one,sum_const,card_univ,ZMod.card,nsmul_eq_mul,mul_one]
  · exact sum_eq_zero_of_ne_one (isPrimitive_stdAddChar P h)

theorem ortho (a b : ZMod P) :
    ∑ t : ZMod P, stdAddChar (a*t) * conj (stdAddChar (b*t)) =
      if a=b then (P:ℂ) else 0 := by
  simp only [← map_neg_eq_conj,← map_add_eq_mul,← neg_mul,← add_mul,← sub_eq_add_neg,
    orth,sub_eq_zero]

theorem energy {ι : Type*} [Fintype ι] (a : ι → ZMod P) (w : ι → ℂ) :
    ((∑ t : ZMod P, ‖∑ i, w i * stdAddChar (a i*t)‖^2 : ℝ):ℂ) =
      (P:ℂ) * ∑ i, ∑ j, if a j=a i then w j * conj (w i) else 0 := by
  simp only [Complex.ofReal_sum,Complex.sq_norm,← Complex.mul_conj,map_sum,map_mul,
    sum_mul,mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro i hi
  rw [sum_comm]
  apply sum_congr rfl
  intro j hj
  calc
    _ = w j * conj (w i) * ∑ t : ZMod P, stdAddChar (a j*t)*conj (stdAddChar (a i*t)) := by
      rw [mul_sum]
      apply sum_congr rfl
      intro t _
      ring
    _ = _ := by rw [ortho];split <;> ring

theorem parseval (w : ZMod P → ℂ) :
    ∑ t : ZMod P, ‖synth w t‖^2 = P * ∑ i, ‖w i‖^2 := by
  apply Complex.ofReal_injective
  unfold synth
  rw [energy (fun i => i) w]
  simp [Complex.mul_conj,Complex.sq_norm]

end

end A239428.Spectrum

namespace A239428.Spectrum
open Finset Filter Moment
open Triple (base base_pos)
open Real (log)
open scoped Classical ComplexConjugate
noncomputable section
variable {P : ℕ} [NeZero P] {A : Finset ℕ} {N Y K v r : ℕ}


open AddChar ZMod

def coeff (A : Finset ℕ) (Y : ℕ) (z : ZMod P) :=
  ((log Y:ℝ):ℂ)^2 / (P:ℂ) * ∑ x ∈ A, stdAddChar (z*(-(x:ZMod P)))

def power (A : Finset ℕ) (Y : ℕ) (z : ZMod P) : ℝ := ‖coeff A Y z‖^2

theorem expansion {ι : Type*} (I : Finset ι) (F : ι → ZMod P) (Y : ℕ) (t : ZMod P) :
    synth (fun z => (((log Y:ℝ):ℂ)^2/(P:ℂ))^2 *
      ∑ x ∈ I, stdAddChar (z*(-F x))) t =
      (((log Y^4/P*(I.filter fun x => F x=t).card : ℝ)):ℂ) := by
  unfold synth
  simp only [mul_assoc,sum_mul,← map_add_eq_mul,← mul_add]
  rw [← mul_sum,sum_comm]
  have h (x : ι) : ∑ z : ZMod P, stdAddChar (z*(-F x+t)) =
      if F x=t then (P:ℂ) else 0 := by
    simp_rw [mul_comm _ (-F x+t)]
    simp only [orth,neg_add_eq_zero]
  simp_rw [h]
  rw [← sum_filter,sum_const,nsmul_eq_mul]
  push_cast
  have hp : (P:ℂ) ≠ 0 := by exact_mod_cast NeZero.ne P
  field_simp

theorem sum_series (A : Finset ℕ) (Y : ℕ) (t : ZMod P) :
    synth (fun z => coeff A Y z ^ 2) t = (counts A Y t:ℂ) := by
  rw [counts,sums,← expansion]
  congr 1
  funext z
  rw [coeff,mul_pow,sq (∑ _ ∈ A,_)]
  simp only [sum_product,sum_mul,mul_sum,← map_add_eq_mul,← mul_add,neg_add]
  rw [sum_comm]

theorem corr_series (A : Finset ℕ) (Y : ℕ) (t : ZMod P) :
    synth (fun z => (power A Y z:ℂ)) t = (corr A Y t:ℂ) := by
  rw [corr,differences,← expansion]
  congr 1
  funext z
  rw [power,Complex.sq_norm,← Complex.mul_conj,coeff,map_mul,map_div₀,map_pow,
    Complex.conj_ofReal,map_natCast,map_sum,mul_mul_mul_comm,← sq]
  simp only [sum_product,sum_mul,mul_sum,← map_neg_eq_conj,← map_add_eq_mul,← mul_neg,
    ← mul_add,neg_neg,neg_sub]
  rw [sum_comm]
  simp_rw [sub_eq_neg_add]

end

end A239428.Spectrum

namespace A239428.Spectrum
open Finset Filter Moment
open Triple (base base_pos)
open Real (log)
open scoped Classical ComplexConjugate
noncomputable section
variable {P : ℕ} [NeZero P] {A : Finset ℕ} {N Y K v r : ℕ}


open AddChar ZMod

theorem char_prod {ι : Type*} (s : Finset ι) (f : ι → ZMod P) :
    stdAddChar (∑ i ∈ s, f i) = ∏ i ∈ s, stdAddChar (f i) := by
  induction s using Finset.induction_on with
  | empty => simp [map_zero_eq_one]
  | insert i s hi ih => rw [sum_insert hi,prod_insert hi,map_add_eq_mul,ih]

def multi (w : ZMod P → ℝ) (f : Fin r → ZMod P) := ∏ i, w (f i)
def freq (f : Fin r → ZMod P) := ∑ i, f i

theorem raised (w : ZMod P → ℝ) (r : ℕ) (t : ZMod P) :
    synth (fun z => (w z:ℂ)) t ^ r =
      ∑ f : Fin r → ZMod P, (multi w f:ℂ) * stdAddChar (freq f*t) := by
  rw [← Fin.prod_const]
  unfold synth
  rw [Fintype.prod_sum (κ := fun _ => ZMod P)
    (fun _ : Fin r => fun z => (w z:ℂ)*stdAddChar (z*t))]
  apply sum_congr rfl
  intro f _
  rw [prod_mul_distrib,multi,Complex.ofReal_prod,freq,sum_mul,char_prod]

def mass (w : ZMod P → ℝ) (f g : Fin r → ZMod P) :=
  if freq g=freq f then multi w g * multi w f else 0

theorem moment_identity (w : ZMod P → ℝ) (r : ℕ) :
    ∑ t : ZMod P, ‖synth (fun z => (w z:ℂ)) t‖^(2*r) =
      P * ∑ f : Fin r → ZMod P, ∑ g : Fin r → ZMod P, mass w f g := by
  have he := energy (freq (r := r)) (fun f : Fin r → ZMod P => (multi w f:ℂ))
  apply Complex.ofReal_injective
  simp_rw [mul_comm 2 r,pow_mul,← norm_pow _ r,raised]
  rw [he]
  simp [mass,apply_ite Complex.ofReal]

end

end A239428.Spectrum

namespace A239428.Spectrum
open Finset Filter Moment
open Triple (base base_pos)
open Real (log)
open scoped Classical ComplexConjugate
noncomputable section
variable {P : ℕ} [NeZero P] {A : Finset ℕ} {N Y K v r : ℕ}


def fresh (u : ZMod P → ℝ) (f : Fin r → ZMod P) :=
  if Function.Injective f then multi u f else 0

theorem extend_sum (u : ZMod P → ℝ) (r : ℕ) :
    (∑ f : Fin (r+1) → ZMod P, fresh u f) =
    ∑ f : Fin r → ZMod P, fresh u f * ∑ z ∈ univ \ univ.image f, u z := by
  let e := Fin.consEquiv (fun _ : Fin (r+1) => ZMod P)
  rw [← e.sum_comp (fresh u),Fintype.sum_prod_type,sum_comm]
  apply sum_congr rfl
  intro f _
  rw [show (univ \ univ.image f) = univ.filter (fun z => z ∉ Set.range f) by
    ext z; simp [Set.mem_range],sum_filter,mul_sum]
  apply sum_congr rfl
  intro z _
  change fresh u (Fin.cons z f) = _
  by_cases hf : Function.Injective f <;> by_cases hz : z ∈ Set.range f <;>
    simp [fresh,Fin.cons_injective_iff,hf,hz,multi,Fin.prod_univ_succ,mul_comm]

theorem distinct_mass {u : ZMod P → ℝ} (hu : ∀ z, 0 ≤ u z)
    {ε : ℝ} (he : 0 < ε) (hw : 2*ε ≤ ∑ z, u z)
    (hs : ∀ z, (r:ℝ)*u z ≤ ε) : ε^r ≤ ∑ f : Fin r → ZMod P, fresh u f := by
  induction r with
  | zero =>
    have h (f : Fin 0 → ZMod P) : fresh u f = 1 := by
      simp [fresh,multi,Function.Injective]
    simp [h]
  | succ r ih =>
    have hl (z) : (r:ℝ)*u z ≤ ε := by
      have := hs z
      rw [Nat.cast_add_one] at this
      linarith [hu z]
    rw [extend_sum,pow_succ]
    apply (mul_le_mul_of_nonneg_right (ih hl) he.le).trans
    rw [sum_mul]
    apply sum_le_sum
    intro f _
    have hf : 0 ≤ fresh u f := by
      rw [fresh,multi]
      split
      · exact prod_nonneg fun _ _ => hu _
      · exact le_rfl
    apply mul_le_mul_of_nonneg_left _ hf
    have ht : ∑ z ∈ univ.image f, u z ≤ ε := by
      have hh := sum_le_sum (s := univ.image f) fun z _ => hs z
      rw [← mul_sum,sum_const,nsmul_eq_mul] at hh
      have hc : (univ.image f).card ≤ r+1 :=
        card_image_le.trans (by simp)
      apply le_of_mul_le_mul_left _ (show (0:ℝ) < ↑(r+1:ℕ) by positivity)
      exact hh.trans (mul_le_mul_of_nonneg_right (by exact_mod_cast hc) he.le)
    rw [sum_sdiff_eq_sub (subset_univ _)]
    linarith

end

end A239428.Spectrum

namespace A239428.Spectrum
open Finset Filter Moment
open Triple (base base_pos)
open Real (log)
open scoped Classical ComplexConjugate
noncomputable section
variable {P : ℕ} [NeZero P] {A : Finset ℕ} {N Y K v r : ℕ}


omit [NeZero P] in
theorem permuted (w : ZMod P → ℝ) (f : Fin r → ZMod P) (σ : Equiv.Perm (Fin r)) :
    mass w f (f ∘ σ) = (multi w f)^2 := by
  have he : freq (f ∘ σ) = freq f := Equiv.sum_comp σ f
  have hh : multi w (f ∘ σ) = multi w f := Equiv.prod_comp σ (fun i => w (f i))
  rw [mass,if_pos he,hh,sq]

theorem orbit {u w : ZMod P → ℝ} (hw : ∀ z, 0 ≤ w z) (hu : ∀ z, 0 ≤ u z)
    (hle : ∀ z, u z ≤ w z ^ 2) (f : Fin r → ZMod P) :
    (r.factorial:ℝ)*fresh u f ≤ ∑ g, mass w f g := by
  have hn (g : Fin r → ZMod P) : 0 ≤ mass w f g := by
    have hm (j : Fin r → ZMod P) : 0 ≤ multi w j := prod_nonneg fun _ _ => hw _
    rw [mass]
    split
    · exact mul_nonneg (hm _) (hm _)
    · exact le_rfl
  rw [fresh]
  split
  · rename_i hf
    let G := fun σ : Equiv.Perm (Fin r) => f ∘ σ
    have hg : Function.Injective G := by
      intro σ τ he
      apply Equiv.ext
      intro i
      exact hf (congrFun he i)
    apply le_trans _ (sum_le_sum_of_subset_of_nonneg (subset_univ (univ.image G))
      (fun i _ _ => hn i))
    rw [sum_image hg.injOn]
    have ht : multi u f ≤ multi w f ^ 2 := by
      rw [multi,multi,← prod_pow]
      exact prod_le_prod (fun _ _ => hu _) fun _ _ => hle _
    simp only [G,permuted,sum_const,nsmul_eq_mul,card_univ,Fintype.card_perm,Fintype.card_fin]
    exact mul_le_mul_of_nonneg_left ht (by positivity)
  · rw [mul_zero]
    exact sum_nonneg fun g _ => hn g

theorem lower_moment {w u : ZMod P → ℝ} (hw : ∀ z, 0 ≤ w z)
    (hu : ∀ z, 0 ≤ u z) (hle : ∀ z, u z ≤ w z ^ 2)
    {ε : ℝ} (he : 0 < ε) (hm : 2*ε ≤ ∑ z, u z)
    (hs : ∀ z, (r:ℝ)*u z ≤ ε) :
    (P:ℝ)*(r.factorial*ε^r) ≤
      ∑ t : ZMod P, ‖synth (fun z => (w z:ℂ)) t‖^(2*r) := by
  rw [moment_identity]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  refine (mul_le_mul_of_nonneg_left (distinct_mass hu he hm hs) (by positivity :
    (0:ℝ) ≤ r.factorial)).trans ?_
  rw [mul_sum]
  apply sum_le_sum
  exact fun f _ => orbit hw hu hle f

end

end A239428.Spectrum

namespace A239428.Spectrum
open Finset Filter Moment
open Triple (base base_pos)
open Real (log)
open scoped Classical ComplexConjugate
noncomputable section
variable {P : ℕ} [NeZero P] {A : Finset ℕ} {N Y K v r : ℕ}


def constant : ℝ := 60*(12*(44/base 8)^4)^4

theorem constant_pos : 0 < constant := by
  have := base_pos 8
  unfold constant
  positivity

theorem scale_cap (hk : 8 ≤ K) (hl : 1 ≤ log K) :
    60*(scale K)^4 ≤ constant*(log K)^16 := by
  have h₁ := base_pos K
  have h₂ := base_pos 8
  have h₃ : 0 < log K := by linarith
  have hb : 1/base K ≤ 44/base 8*log K := by
    rw [div_mul_eq_mul_div,div_le_div_iff₀ h₁ h₂]
    linarith only [Triple.base_lower hk,mul_le_mul_of_nonneg_right hl h₁.le]
  calc
    _ = 60*(12*(1/base K)^4)^4 := by rw [div_pow,one_pow];unfold scale;ring
    _ ≤ 60*(12*(44/base 8*log K)^4)^4 := by gcongr
    _ = _ := by unfold constant;ring

theorem large_index {ε : ℝ} (he : 0 < ε) (H : ℕ) :
    ∃ d : ℕ, H+1 ≤ d ∧ 60*(scale (96*d))^4 < d*ε^2 := by
  have hc := constant_pos
  have ht := (Short.log_power 16).eventually (gt_mem_nhds
    (by positivity : (0:ℝ) < ε^2/(96*constant)))
  have hl := (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually
    (eventually_ge_atTop (1:ℝ))
  obtain ⟨D,hD⟩ := eventually_atTop.mp (ht.and hl)
  let d := D+H+1
  have hd : H+1 ≤ d := by unfold d;omega
  obtain ⟨h₁,h₂⟩ := hD (96*d) (by unfold d;omega)
  refine ⟨d,hd,lt_of_le_of_lt (scale_cap (by omega) h₂) ?_⟩
  have h₃ : 0 < d := by omega
  have h := (div_lt_div_iff₀ (by positivity : (0:ℝ) < ↑(96*d:ℕ))
    (by positivity : (0:ℝ) < 96*constant)).mp h₁
  rw [Nat.cast_mul,Nat.cast_ofNat] at h ⊢
  linarith only [h]

theorem beats_factorial {ε : ℝ} (he : 0 < ε) (H : ℕ) :
    ∃ s K : ℕ, 0 < s ∧ H+8 ≤ K ∧ 24*(2*s) ≤ K ∧
      60*(scale K)^(2*s) < s.factorial*ε^s := by
  obtain ⟨d,hd,h⟩ := large_index he H
  have ht : d^d ≤ (2*d).factorial :=
    calc
      d^d ≤ (d+1)^d := Nat.pow_le_pow_left (by omega) _
      _ ≤ d.factorial * (d+1)^d := Nat.le_mul_of_pos_left _ (Nat.factorial_pos d)
      _ ≤ _ := by rw [two_mul];exact Nat.factorial_mul_pow_le_factorial
  refine ⟨2*d,96*d,by omega,by omega,by omega,?_⟩
  have hs := scale_pos (96*d)
  calc
    _ ≤ (60*scale (96*d)^4)^d := by
      rw [mul_pow,← pow_mul,show 2*(2*d)=4*d by omega]
      exact mul_le_mul_of_nonneg_right (le_self_pow₀ (by norm_num) (by omega)) (by positivity)
    _ < ((d:ℝ)*ε^2)^d := by gcongr;omega
    _ ≤ _ := by
      rw [mul_pow,← pow_mul]
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast ht) (by positivity)

end

end A239428.Spectrum

namespace A239428.Spectrum
open Finset Filter Moment
open Triple (base base_pos)
open Real (log)
open scoped Classical ComplexConjugate
noncomputable section
variable {P : ℕ} [NeZero P] {A : Finset ℕ} {N Y K v r : ℕ}


def budget (H : ℕ) := 60*(scale (H+48))^2

theorem budget_pos (H : ℕ) : 0 < budget H := by
  have := scale_pos (H+48)
  unfold budget
  positivity

theorem power_nonneg (A : Finset ℕ) (Y : ℕ) (z : ZMod P) : 0 ≤ power A Y z := sq_nonneg _

theorem corr_norm (A : Finset ℕ) (Y : ℕ) (t : ZMod P) :
    ‖synth (fun z => (power A Y z:ℂ)) t‖ = corr A Y t := by
  rw [corr_series,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg]
  unfold corr
  positivity

theorem norm_sum (A : Finset ℕ) (Y : ℕ) (t : ZMod P) :
    ‖synth (fun z => coeff A Y z ^ 2) t‖ = counts A Y t := by
  rw [sum_series,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg]
  unfold counts
  positivity

theorem power_mass {H : ℕ} (g : Gate A N Y v) (hp : P=5*N) (hv : v ≤ H)
    (hy : H+48 ≤ Y) (hn : Y^160 ≤ N) (hs : ((H:ℝ)+1)*log Y^(4*2) ≤ N) :
    ∑ z : ZMod P, power A Y z ^ 2 ≤ budget H := by
  have h := moment (P := P) (K := H+48) (r := 2) g hp (by omega) hy hn (by omega)
    (by omega) ((mul_le_mul_of_nonneg_right
      (show (v:ℝ)+1 ≤ H+1 by exact_mod_cast Nat.succ_le_succ hv) (by positivity)).trans hs)
  have he := parseval (fun z : ZMod P => (power A Y z:ℂ))
  simp only [corr_norm,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (power_nonneg ..)] at he
  apply le_of_mul_le_mul_left _ (show (0:ℝ) < P by exact_mod_cast NeZero.pos P)
  rw [← he,budget]
  linarith only [h]

theorem counts_sq (A : Finset ℕ) (Y : ℕ) :
    ∑ t : ZMod P, counts A Y t ^ 2 = P*∑ z : ZMod P, power A Y z^2 := by
  have he := parseval (fun z : ZMod P => coeff A Y z ^ 2)
  simp only [norm_sum A Y,norm_pow] at he
  exact he

theorem small_mass {s : ℕ} {ε : ℝ} (he : 0 < ε)
    (hg : 60*scale K^(2*s) < s.factorial*ε^s)
    (g : Gate A N Y v) (hp : P=5*N)
    (hk : 8 ≤ K) (hy : K ≤ Y) (hn : Y^160 ≤ N) (hv : v ≤ K)
    (hr : 24*(2*s) ≤ K) (hs : ((v:ℝ)+1)*(log Y)^(4*(2*s)) ≤ N) :
    ∑ z ∈ (univ : Finset (ZMod P)).filter (fun z => (s:ℝ)*power A Y z^2 ≤ ε),
      power A Y z ^ 2 < 2*ε := by
  let u := fun z : ZMod P => if (s:ℝ)*power A Y z^2 ≤ ε then power A Y z^2 else 0
  by_contra! h
  rw [sum_filter] at h
  have hu (z) : 0 ≤ u z := by unfold u;split <;> positivity
  have hl (z) : u z ≤ power A Y z^2 := by unfold u; split <;> first | exact le_rfl | positivity
  have ht (z) : (s:ℝ)*u z ≤ ε := by unfold u;split <;> simp_all only [mul_zero,he.le]
  have hh := lower_moment (power_nonneg A Y) hu hl he h ht
  simp_rw [corr_norm] at hh
  have hv' := hh.trans (moment g hp hk hy hn hv hr hs)
  have hP : (0:ℝ)<P := by exact_mod_cast NeZero.pos P
  linarith only [hv',mul_lt_mul_of_pos_left hg hP]

end

end A239428.Spectrum

namespace A239428.Spectrum
open Finset Filter Moment
open Triple (base base_pos)
open Real (log)
open scoped Classical ComplexConjugate
noncomputable section
variable {P : ℕ} [NeZero P] {A : Finset ℕ} {N Y K v r : ℕ}


open AddChar ZMod

def heavy (A : Finset ℕ) (Y s : ℕ) (ε : ℝ) (P : ℕ) [NeZero P] :=
  (univ : Finset (ZMod P)).filter fun z => ε < (s:ℝ)*power A Y z^2

theorem heavy_size {H s : ℕ} {ε : ℝ} (he : 0 < ε)
    (hb : ∑ z : ZMod P, power A Y z^2 ≤ budget H) :
    ((heavy A Y s ε P).card:ℝ) ≤ s*budget H/ε := by
  rw [le_div_iff₀ he]
  have h := sum_le_sum (s := heavy A Y s ε P) fun _ hz => (mem_filter.mp hz).2.le
  rw [sum_const,nsmul_eq_mul,← mul_sum] at h
  exact h.trans (mul_le_mul_of_nonneg_left
    ((sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun _ _ _ => by positivity)).trans hb)
    (by positivity))

def err (A : Finset ℕ) (Y : ℕ) (u : ZMod P) :=
  ∑ t : ZMod P, (counts A Y (t+u) - counts A Y t)^2

theorem difference_energy (A : Finset ℕ) (Y : ℕ) (u : ZMod P) :
    err A Y u = P * ∑ z : ZMod P, power A Y z^2 * ‖stdAddChar (z*u)-1‖^2 := by
  let f := fun z => coeff A Y z ^ 2 * (stdAddChar (z*u)-1)
  have h (t : ZMod P) : synth f t =
      (↑(counts A Y (t+u)-counts A Y t) : ℂ) := by
    rw [Complex.ofReal_sub,← sum_series,← sum_series,synth,synth,synth,← sum_sub_distrib]
    apply sum_congr rfl
    intro z _
    unfold f
    rw [mul_add z,map_add_eq_mul]
    ring
  have ht := parseval f
  simp only [h,Complex.norm_real,Real.norm_eq_abs,sq_abs] at ht
  rw [err,ht]
  simp only [f,power,norm_mul,norm_pow,mul_pow]

theorem phase_bound (z u : ZMod P) : ‖stdAddChar (z*u)-1‖ ≤ 2 :=
  (norm_sub_le _ _).trans (by rw [AddChar.norm_apply,norm_one];norm_num)

theorem repeated (z u : ZMod P) (j : ℕ) :
    ‖stdAddChar (z*((j:ZMod P)*u))-1‖ ≤ j*‖stdAddChar (z*u)-1‖ := by
  induction j with
  | zero => simp [map_zero_eq_one]
  | succ j ih =>
    let x := stdAddChar (z*((j:ZMod P)*u))
    let y := stdAddChar (z*u)
    rw [Nat.cast_add_one,Nat.cast_add_one,add_mul,one_mul,mul_add z,map_add_eq_mul]
    change ‖x*y-1‖ ≤ ((j:ℝ)+1)*‖y-1‖
    rw [show x*y-1=x*(y-1)+(x-1) by ring]
    apply (norm_add_le ..).trans
    rw [norm_mul,show ‖x‖ = 1 from norm_apply ..,one_mul]
    change ‖x-1‖ ≤ (j:ℝ)*‖y-1‖ at ih
    linarith

end

end A239428.Spectrum

namespace A239428.Spectrum
open Finset Filter Moment
open Triple (base base_pos)
open Real (log)
open scoped Classical ComplexConjugate
noncomputable section
variable {P : ℕ} [NeZero P] {A : Finset ℕ} {N Y K v r : ℕ}


open AddChar ZMod

theorem phase_difference (z x y : ZMod P) :
    ‖stdAddChar (z*(y-x))-1‖ = dist (stdAddChar (z*y)) (stdAddChar (z*x)) := by
  rw [dist_eq_norm]
  calc
    _ = ‖(stdAddChar (z*(y-x))-1)*stdAddChar (z*x)‖ := by
      rw [norm_mul,AddChar.norm_apply,mul_one]
    _ = _ := by rw [sub_mul,one_mul,← map_add_eq_mul,← mul_add,sub_add_cancel]

theorem period_bound {D s H : ℕ} {ρ ε : ℝ}
    (hb : ∑ z : ZMod P, power A Y z^2 ≤ budget H)
    (hs : ∑ z ∈ (univ : Finset (ZMod P)).filter (fun z => (s:ℝ)*power A Y z^2 ≤ ε),
      power A Y z ^ 2 < 2*ε)
    {x y : ZMod P}
    (hxy : ∀ z ∈ heavy A Y s ε P, dist (stdAddChar (z*y)) (stdAddChar (z*x)) ≤ ρ)
    {j : ℕ} (hj : j ≤ D) :
    err A Y ((j:ZMod P)*(y-x)) ≤ P*(budget H * ((D:ℝ)*ρ)^2 + 8*ε) := by
  rw [difference_energy]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  let small := fun z : ZMod P => if (s:ℝ)*power A Y z^2 ≤ ε then power A Y z^2 else 0
  apply le_trans (b := ∑ z : ZMod P, (power A Y z^2*((D:ℝ)*ρ)^2 + small z*4))
  · apply sum_le_sum
    intro z _
    unfold small
    split
    · apply le_add_of_nonneg_of_le (by positivity)
      have h := phase_bound z ((j:ZMod P)*(y-x))
      have ha := pow_le_pow_left₀ (norm_nonneg _) h 2
      norm_num at ha
      exact mul_le_mul_of_nonneg_left ha (by positivity)
    · rename_i ht
      rw [zero_mul,add_zero]
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      apply pow_le_pow_left₀ (norm_nonneg _) _ 2
      apply (repeated z (y-x) j).trans
      rw [phase_difference]
      exact mul_le_mul (by exact_mod_cast hj)
        (hxy z (mem_filter.mpr ⟨mem_univ _,lt_of_not_ge ht⟩)) dist_nonneg (by positivity)
  · rw [sum_add_distrib,← sum_mul,← sum_mul]
    apply add_le_add (mul_le_mul_of_nonneg_right hb (by positivity))
    rw [sum_filter] at hs
    change (∑ z : ZMod P, small z) < 2*ε at hs
    linarith

end

end A239428.Spectrum

namespace A239428.Spectrum
open Finset Filter Moment
open Triple (base base_pos)
open Real (log)
open scoped Classical ComplexConjugate
noncomputable section
variable {P : ℕ} [NeZero P] {A : Finset ℕ} {N Y K v r : ℕ}


open Metric ZMod

theorem phase_coloring {ρ : ℝ} (hr : 0 < ρ) (R : ℕ) :
    ∃ J : ℕ, ∀ (P : ℕ) [NeZero P] (T : Finset (ZMod P)), T.card ≤ R →
      ∃ f : ℕ → Fin J, ∀ x y : ℕ, f x = f y →
        ∀ z ∈ T, dist (stdAddChar (z*(y:ZMod P))) (stdAddChar (z*(x:ZMod P))) ≤ ρ := by
  obtain ⟨S,_,hs,h⟩ := (isCompact_closedBall (0:ℂ) 1).finite_cover_balls (half_pos hr)
  let U := hs.toFinset
  have hx (w : {z:ℂ // ‖z‖ = 1}) : ∃ i : U, dist w.val i.val < ρ/2 := by
    obtain ⟨z,hz⟩ := Set.mem_iUnion.mp (h (show w.val ∈ closedBall (0:ℂ) 1 by
      simp [mem_closedBall,w.property]))
    obtain ⟨hz,hd⟩ := Set.mem_iUnion.mp hz
    exact ⟨⟨z,hs.mem_toFinset.mpr hz⟩,mem_ball.mp hd⟩
  choose c hc using hx
  refine ⟨(U.card+1)^R,?_⟩
  intro P _ T hT
  let code := fun (x:ℕ) (z:T) => c ⟨stdAddChar (z.val*(x:ZMod P)),AddChar.norm_apply ..⟩
  have hn : Fintype.card (↥T → ↥U) ≤ (U.card+1)^R := by
    rw [Fintype.card_fun,Fintype.card_coe,Fintype.card_coe]
    exact (Nat.pow_le_pow_left (Nat.le_succ _) _).trans (Nat.pow_le_pow_right (by omega) hT)
  let e := (Fintype.equivFin (↥T → ↥U)).toEmbedding.trans (Fin.castLEEmb hn)
  refine ⟨fun x => e (code x),?_⟩
  intro x y hxy z hz
  have he := congrFun (e.injective hxy) (⟨z,hz⟩ : T)
  have hd (a : ℕ) : dist (stdAddChar (z*(a:ZMod P))) (code a ⟨z,hz⟩).val < ρ/2 :=
    hc ⟨_,AddChar.norm_apply ..⟩
  apply (dist_triangle_right _ _ (code x ⟨z,hz⟩).val).trans
  have hy := hd y
  rw [← he] at hy
  linarith [hd x]

end

end A239428.Spectrum

namespace A239428.Spectrum
open Finset Filter Moment
open Triple (base base_pos)
open Real (log)
open scoped Classical ComplexConjugate
noncomputable section
variable {P : ℕ} [NeZero P] {A : Finset ℕ} {N Y K v r : ℕ}


theorem tolerance {γ : ℝ} (hg : 0 < γ) (D H : ℕ) :
    ∃ ρ ε : ℝ, 0 < ρ ∧ 0 < ε ∧ budget H * ((D:ℝ)*ρ)^2 + 8*ε ≤ γ := by
  have h : Tendsto (fun x : ℝ => budget H * ((D:ℝ)*x)^2 + 8*x) (nhdsWithin 0 (Set.Ioi 0))
      (nhds 0) := by
    have hc : Continuous (fun x : ℝ => budget H * ((D:ℝ)*x)^2 + 8*x) := by fun_prop
    simpa using (hc.continuousWithinAt (x:=0) (s:=Set.Ioi 0)).tendsto
  obtain ⟨x,hx,h'⟩ := ((eventually_mem_set.mpr self_mem_nhdsWithin).and (h.eventually (gt_mem_nhds hg))).exists
  exact ⟨x,x,hx,hx,h'.le⟩

def Calm (A : Finset ℕ) (Y P D : ℕ) [NeZero P] (γ : ℝ) (x y : ℕ) :=
  ∀ j : ℕ, j ≤ D → err A Y ((j:ZMod P)*((y:ZMod P)-(x:ZMod P))) ≤ P*γ

theorem coloring {γ : ℝ} (hg : 0 < γ) (D H : ℕ) :
    ∃ J : ℕ, ∀ᶠ Y : ℕ in atTop,
    ∀ (P : ℕ) [NeZero P], P = 5*Y^200 →
    ∀ (A : Finset ℕ) (v : ℕ), Gate A (Y^200) Y v → v ≤ H →
      ∃ f : ℕ → Fin J, ∀ x y, f x = f y → Calm A Y P D γ x y := by
  obtain ⟨ρ,ε,hr,he,hm⟩ := tolerance hg D H
  obtain ⟨s,K,_,hk,hk',hfac⟩ := beats_factorial he H
  obtain ⟨J,hJ⟩ := phase_coloring hr ⌈s*budget H/ε⌉₊
  refine ⟨J,?_⟩
  filter_upwards [eventually_ge_atTop K,eventually_ge_atTop (H+48),
    negligible H 2,negligible H (2*s)] with Y hy hy' h2 hs
  intro P _ hp A v g hv
  have hn : Y^160 ≤ Y^200 := Nat.pow_le_pow_right (by omega) (by decide)
  have hb := power_mass g hp hv hy' hn h2
  have ht := small_mass he hfac g hp (by omega) hy hn (by omega) hk'
    ((mul_le_mul_of_nonneg_right
      (show (v:ℝ)+1 ≤ H+1 by exact_mod_cast Nat.succ_le_succ hv) (by positivity)).trans hs)
  obtain ⟨f,hf⟩ := hJ P (heavy A Y s ε P)
    (Nat.cast_le.mp ((heavy_size he hb).trans (Nat.le_ceil _)))
  refine ⟨f,?_⟩
  intro x y hxy j hj
  exact (period_bound hb ht (hf x y hxy) hj).trans (mul_le_mul_of_nonneg_left hm (by positivity))

end

end A239428.Spectrum

namespace A239428.Spectrum
open Finset Filter Moment
open Triple (base base_pos)
open Real (log)
open scoped Classical ComplexConjugate
noncomputable section
variable {P : ℕ} [NeZero P] {A : Finset ℕ} {N Y K v r : ℕ}


open Sift OMA.S_oeis_a239428

theorem large_gate {H Y N : ℕ} (hh : ∀ x : ℕ, ∃ i ≤ H, ¬(intervalCount (x+i)).Prime)
    (hH : 0 < H) (hy : 2*H+8 ≤ Y) (hn : N = Y^200)
    (hm : (N:ℝ)/2 ≤ (enters N).card * log N ^ 2) :
    ∃ A : Finset ℕ, ∃ v ≤ 2*H+1, Gate A N Y v ∧
      (1/(160000*(H:ℝ)))*N ≤ A.card * log Y ^ 2 := by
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
  have hj' := mem_Icc.mp (mem_product.mp hz).1
  refine ⟨C z,offset z.1 z.2,by unfold offset;split <;> omega,
    ⟨(filter_subset ..).trans (filter_subset ..),hY,by unfold offset;split <;> omega,?_⟩,?_⟩
  · intro x hx
    obtain ⟨hx,hg⟩ := mem_filter.mp hx
    have he := enter_info (by omega) hx
    exact ⟨he.2.2.2,affine (by omega) hg⟩
  · have he : ((enters N).card:ℝ) ≤ (H:ℝ)*2*(C z).card := by exact_mod_cast ht
    have hl : log N = 200*log Y := by rw [hn,Nat.cast_pow,Real.log_pow]; norm_num
    rw [hl] at hm
    rw [div_mul_eq_mul_div,div_le_iff₀ (by positivity)]
    linarith only [hm,mul_le_mul_of_nonneg_right he (sq_nonneg (log Y))]

theorem eventual_gate (hh : ¬Sift.Runs) :
    ∃ (H : ℕ) (c : ℝ), 0 < c ∧ ∀ᶠ Y : ℕ in atTop,
      ∃ A : Finset ℕ, ∃ v ≤ H, Gate A (Y^200) Y v ∧ c*↑(Y^200:ℕ) ≤ A.card * log Y ^ 2 := by
  unfold Sift.Runs at hh
  push Not at hh
  obtain ⟨H,hH⟩ := hh
  have hp : 0 < H := by
    obtain ⟨i,hi,hn⟩ := hH 4
    by_contra! h
    rw [show i=0 by omega] at hn
    exact hn (by decide)
  refine ⟨2*H+1,1/(160000*(H:ℝ)),by positivity,?_⟩
  filter_upwards [eventually_ge_atTop (2*H+8),
    (tendsto_pow_atTop (by decide : 200 ≠ 0)).eventually enter_many] with Y hy he
  exact large_gate hH hp hy rfl he

end

end A239428.Spectrum

namespace A239428.Spectrum
open Finset Filter Moment
open Triple (base base_pos)
open Real (log)
open scoped Classical ComplexConjugate
noncomputable section
variable {P : ℕ} [NeZero P] {A : Finset ℕ} {N Y K v r : ℕ}


theorem total_counts (A : Finset ℕ) (Y : ℕ) :
    (∑ t : ZMod P, counts A Y t)*P = ((A.card:ℝ)*log Y^2)^2 := by
  have hp : (0:ℝ) < P := by exact_mod_cast NeZero.pos P
  have hh : (A ×ˢ A).card = ∑ t : ZMod P, (sums A t).card :=
    card_eq_sum_card_fiberwise (f := fun z : ℕ × ℕ => (z.1:ZMod P)+z.2)
      (fun _ _ => mem_univ _)
  simp only [counts,← mul_sum,← Nat.cast_sum,← hh,card_product,Nat.cast_mul]
  field_simp

theorem first_moment {c : ℝ} (hc : 0 < c) (hp : P = 5*N)
    (ha : c*N ≤ A.card*log Y^2) :
    4*(c^2/100)*P ≤ ∑ t : ZMod P, counts A Y t := by
  apply le_of_mul_le_mul_right _ (show (0:ℝ) < P by exact_mod_cast NeZero.pos P)
  rw [total_counts,hp,Nat.cast_mul,Nat.cast_ofNat]
  apply le_trans _ (pow_le_pow_left₀ (by positivity) ha 2)
  exact le_of_eq (by ring)

variable {ι : Type} {I : Finset ι} {τ : ℝ} {u : ι → ZMod P}

def origins (A : Finset ℕ) (Y : ℕ) (τ : ℝ) (I : Finset ι) (u : ι → ZMod P) :=
  (univ : Finset (ZMod P)).filter fun t => ∀ i ∈ I, τ < counts A Y (t+u i)

theorem local_cost (ht : 0 < τ) (t : ZMod P) :
    τ*counts A Y t ≤ 2*τ^2 + τ*(if t ∈ origins A Y τ I u then counts A Y t else 0) +
        ∑ i ∈ I, (counts A Y (t+u i) - counts A Y t)^2 := by
  have h0 : 0 ≤ ∑ i ∈ I, (counts A Y (t+u i) - counts A Y t)^2 :=
    sum_nonneg fun _ _ => sq_nonneg _
  split
  · linarith [sq_nonneg τ]
  · rename_i h
    simp only [origins,mem_filter,mem_univ,true_and] at h
    push Not at h
    obtain ⟨i,hi,hh⟩ := h
    have hl := single_le_sum (f := fun i => (counts A Y (t+u i) - counts A Y t)^2)
      (fun _ _ => sq_nonneg _) hi
    have he : 0 ≤ (counts A Y (t+u i) - counts A Y t + τ/2)^2 := sq_nonneg _
    nlinarith [mul_le_mul_of_nonneg_left hh ht.le]

end

end A239428.Spectrum

namespace A239428.Spectrum
open Finset Filter Moment
open Triple (base base_pos)
open Real (log)
open scoped Classical ComplexConjugate
noncomputable section
variable {P : ℕ} [NeZero P] {A : Finset ℕ} {N Y K v r : ℕ}


variable {ι : Type} {I : Finset ι} {τ : ℝ} {u : ι → ZMod P}

theorem origin_mass (ht : 0 < τ) (hm : 4*τ*P ≤ ∑ t : ZMod P, counts A Y t)
    (he : ∑ i ∈ I, err A Y (u i) ≤ P*τ^2) :
    τ*P ≤ ∑ t ∈ origins A Y τ I u, counts A Y t := by
  have hh := sum_le_sum (s := univ) (fun t _ => local_cost (A:=A) (Y:=Y) (I:=I) (u:=u) ht t)
  rw [← mul_sum,sum_add_distrib,sum_add_distrib,sum_const,nsmul_eq_mul,
    card_univ,ZMod.card,← mul_sum,← sum_filter,filter_mem_eq_inter,univ_inter,sum_comm
    (s:=univ) (t:=I)] at hh
  unfold err at he
  apply le_of_mul_le_mul_left _ ht
  linarith only [hh,he,mul_le_mul_of_nonneg_left hm ht.le]

theorem many_origins {H : ℕ} (ht : 0 < τ) (hm : 4*τ*P ≤ ∑ t : ZMod P, counts A Y t)
    (hb : ∑ z : ZMod P, power A Y z^2 ≤ budget H)
    (he : ∑ i ∈ I, err A Y (u i) ≤ P*τ^2) :
    τ^2/budget H*P ≤ ((origins A Y τ I u).card:ℝ) := by
  have hp : (0:ℝ) < P := by exact_mod_cast NeZero.pos P
  have hh := pow_le_pow_left₀ (by positivity) (origin_mass ht hm he) 2
  have he' := hh.trans (sq_sum_le_card_mul_sum_sq.trans
    (mul_le_mul_of_nonneg_left (sum_le_sum_of_subset_of_nonneg
      (subset_univ _) (fun _ _ _ => sq_nonneg _)) (by positivity)))
  rw [counts_sq] at he'
  have h := he'.trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hb hp.le)
    (by positivity))
  rw [div_mul_eq_mul_div,div_le_iff₀ (budget_pos H)]
  apply le_of_mul_le_mul_right _ hp
  linarith only [h]

end

end A239428.Spectrum

namespace A239428.Spectrum
open Finset Filter Moment
open Triple (base base_pos)
open Real (log)
open scoped Classical ComplexConjugate
noncomputable section
variable {P : ℕ} [NeZero P] {A : Finset ℕ} {N Y K v r : ℕ}


open OMA.S_oeis_a239428

omit [NeZero P] in
theorem sum_val (g : Gate A N Y v) (hp : P = 5*N) {t : ZMod P} {z : ℕ × ℕ}
    (hz : z ∈ sums A t) : z.1+z.2 = t.val := by
  obtain ⟨hz,he⟩ := mem_filter.mp hz
  obtain ⟨hx,hy⟩ := mem_product.mp hz
  have h₁ := pairs_small g hx
  have h₂ := pairs_small g hy
  rw [← Nat.cast_add] at he
  exact (ZMod.val_natCast_of_lt (n:=P) (a:=z.1+z.2) (by omega)).symm.trans (congrArg ZMod.val he)

omit [NeZero P] in
theorem location (g : Gate A N Y v) (hp : P = 5*N) {t : ZMod P}
    (ht : 0 < counts A Y t) : 2*N < t.val ∧ t.val ≤ 4*N := by
  have he : 0 < (sums A t).card := by
    by_contra! h
    simp [counts,show (sums A t).card=0 by omega] at ht
  obtain ⟨z,hz⟩ := card_pos.mp he
  have hv := sum_val g hp hz
  have h := mem_product.mp (mem_filter.mp hz).1
  have h₁ := pairs_small g h.1
  have h₂ := pairs_small g h.2
  omega

theorem lower_a (g : Gate A N Y v) (hp : P = 5*N) {t : ZMod P} {τ : ℝ}
    (ht : τ < counts A Y t) : τ*P < (2:ℝ)*a t.val*log Y^4 := by
  have h : (sums A t).card ≤ 2*a t.val := by
    apply le_trans _ (fiber_le N (2*N) t.val)
    apply card_le_card
    intro z hz
    have hc := mem_product.mp (mem_filter.mp hz).1
    exact mem_filter.mpr ⟨mem_product.mpr ⟨g.small hc.1,g.small hc.2⟩,sum_val g hp hz⟩
  have hh : ((sums A t).card:ℝ) ≤ 2*a t.val := by exact_mod_cast h
  rw [counts,div_mul_eq_mul_div] at ht
  apply ((lt_div_iff₀ (by exact_mod_cast NeZero.pos P : (0:ℝ)<P)).mp ht).trans_le
  rw [mul_comm]
  exact mul_le_mul_of_nonneg_right hh (by positivity)

end

end A239428.Spectrum

namespace A239428.Spectrum
open Finset Filter Moment
open Triple (base base_pos)
open Real (log)
open scoped Classical ComplexConjugate
noncomputable section
variable {P : ℕ} [NeZero P] {A : Finset ℕ} {N Y K v r : ℕ}


open OMA.S_oeis_a239428
variable {ι : Type} {I : Finset ι} {τ : ℝ} {w : ι → ℕ} {s M : ℕ}

def active (b L M : ℕ) (I : Finset ι) (w : ι → ℕ) : Finset ℕ :=
  (Ioc b (b+L)).filter fun n => ∀ i ∈ I, M < a (n+w i)

def shifts (P : ℕ) (w : ι → ℕ) (s : ℕ) (i : ι) : ZMod P := (w i:ZMod P)-s

theorem transfer (g : Gate A N Y v) (hp : P = 5*N) (ht : 0 < τ)
    (hm : 2*(M:ℝ)*log Y^4 ≤ τ*P)
    (hw : ∀ i ∈ I, w i < N) (hs : ∃ i ∈ I, w i = s) :
    (origins A Y τ I (shifts P w s)).card ≤ (active N (3*N) M I w).card := by
  obtain ⟨i,hi,rfl⟩ := hs
  have h₀ (t) (hh : t ∈ origins A Y τ I (shifts P w (w i))) :
      2*N < t.val ∧ t.val ≤ 4*N := by
    apply location g hp
    simpa only [shifts,sub_self,add_zero] using ht.trans ((mem_filter.mp hh).2 i hi)
  have hh := hw i hi
  apply card_le_card_of_injOn (fun t => t.val-w i)
  · intro t h
    have h' := h₀ t h
    change t.val-w i ∈ active N (3*N) M I w
    refine mem_filter.mpr ⟨mem_Ioc.mpr ⟨by omega,by omega⟩,?_⟩
    intro j hj
    have h₁ := hw j hj
    have he : (t + shifts P w (w i) j).val = t.val-w i+w j := by
      have : t + shifts P w (w i) j = ↑(t.val-w i+w j) := by
        rw [Nat.cast_add,Nat.cast_sub (by omega),ZMod.natCast_zmod_val,shifts]
        ring
      rw [this,ZMod.val_natCast_of_lt (by omega)]
    have hc := hm.trans_lt (lower_a g hp ((mem_filter.mp h).2 j hj))
    rw [he] at hc
    by_contra! hle
    exact hc.not_ge (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
      (Nat.cast_le.mpr hle) (by norm_num)) (by positivity))
  · intro t h t' h' he
    have ha := h₀ t h
    have hb := h₀ t' h'
    apply ZMod.val_injective P
    change t.val-w i = t'.val-w i at he
    omega

end

end A239428.Spectrum

namespace A239428.Spectrum
open Finset Filter Moment
open Triple (base base_pos)
open Real (log)
open scoped Classical ComplexConjugate
noncomputable section
variable {P : ℕ} [NeZero P] {A : Finset ℕ} {N Y K v r : ℕ}


open Classes

def width (Y : ℕ) := max 1 (5*Y^200)

instance width_ne (Y : ℕ) : NeZero (width Y) :=
  ⟨by unfold width;omega⟩

theorem width_eq : ∀ᶠ Y : ℕ in scales, width Y = 5*Y^200 := by
  apply Eventually.filter_mono scales_le
  filter_upwards [eventually_gt_atTop 0] with Y hy
  exact max_eq_right (show 0 < 5*Y^200 by positivity)

theorem select {α : Type} {Q : ℕ → α → Prop}
    (h : ∀ᶠ Y : ℕ in scales, ∃ x, Q Y x) :
    ∃ f : ℕ → α, ∀ᶠ Y in scales, Q Y (f Y) := by
  obtain ⟨Y,x,_⟩ := h.exists
  let f := fun y => if he : ∃ x, Q y x then he.choose else x
  refine ⟨f,?_⟩
  filter_upwards [h] with y hy
  simpa [f,hy] using hy.choose_spec

theorem freeze {J : ℕ} (f : ℕ → ℕ → Fin J) :
    ∃ c : ℕ → Fin J, ∀ x, ∀ᶠ Y in scales, f Y x = c x := by
  have h (x : ℕ) : ∃ i : Fin J, ∀ᶠ Y in scales, f Y x = i := by
    by_contra h
    have he : ∀ᶠ Y in scales, ∀ i, ¬f Y x = i :=
      eventually_all.mpr fun i => scales_neg (fun hi => h ⟨i,hi⟩)
    obtain ⟨Y,hY⟩ := he.exists
    exact hY _ rfl
  exact Classical.axiomOfChoice h

def Supply (A : ℕ → Finset ℕ) (H : ℕ) (c : ℝ) :=
  ∀ᶠ Y in scales, ∃ v ≤ H, Gate (A Y) (Y^200) Y v ∧ c*↑(Y^200:ℕ) ≤ (A Y).card*log Y^2

theorem fixed_colors {A : ℕ → Finset ℕ} {H : ℕ} {c γ : ℝ}
    (h : Supply A H c) (hg : 0 < γ) (D : ℕ) :
    ∃ (J : ℕ) (f : ℕ → Fin J), ∀ x y, f x = f y →
      ∀ᶠ Y in scales, Calm (A Y) Y (width Y) D γ x y := by
  obtain ⟨J,hJ⟩ := coloring hg D H
  have hf : ∀ᶠ Y in scales, ∃ f : ℕ → Fin J, ∀ x y, f x = f y →
      Calm (A Y) Y (width Y) D γ x y := by
    filter_upwards [h,hJ.filter_mono scales_le,width_eq] with Y hh hc hp
    obtain ⟨v,hv,g,_⟩ := hh
    exact hc _ hp _ v g hv
  obtain ⟨f,hf⟩ := select hf
  obtain ⟨u,hu⟩ := freeze f
  refine ⟨J,u,?_⟩
  intro x y he
  filter_upwards [hf,hu x,hu y] with Y hc hx hy
  exact hc _ _ (hx.trans (he.trans hy.symm))

end

end A239428.Spectrum

namespace A239428.Spectrum
open Finset Filter Moment
open Triple (base base_pos)
open Real (log)
open scoped Classical ComplexConjugate
noncomputable section
variable {P : ℕ} [NeZero P] {A : Finset ℕ} {N Y K v r : ℕ}


open Classes
variable {ι : Type} {I : Finset ι} {τ : ℝ} {w k : ι → ℕ} {s : ℕ}
  {J : ℕ → ℕ} {f : ∀ k, ℕ → Fin (J k)}

def rate (k : ℕ) : ℝ := (1/2:ℝ)^k

theorem rate_pos (k : ℕ) : 0 < rate k := by unfold rate; positivity

structure Pattern {J : ℕ → ℕ} (f : ∀ k, ℕ → Fin (J k))
    (I : Finset ι) (w k : ι → ℕ) (s : ℕ) : Prop where
  anchor : ∃ i ∈ I, w i = s
  cost : ∑ i ∈ I, rate (k i) ≤ 1
  periods : ∀ i ∈ I, ∃ x y j : ℕ, j ≤ k i+1 ∧ f (k i) x = f (k i) y ∧ s+j*y = w i+j*x

def Stable {J : ℕ → ℕ} (f : ∀ k, ℕ → Fin (J k)) (A : ℕ → Finset ℕ) (τ : ℝ) :=
  ∀ k x y, f k x = f k y →
    ∀ᶠ Y in scales, Calm (A Y) Y (width Y) (k+1) (τ^2*rate k) x y

theorem stable_supply {A : ℕ → Finset ℕ} {H : ℕ} {c : ℝ} (h : Supply A H c)
    (ht : 0 < τ) : ∃ J : ℕ → ℕ, ∃ f : ∀ k, ℕ → Fin (J k), Stable f A τ := by
  have hh (k : ℕ) := fixed_colors h (mul_pos (pow_pos ht 2) (rate_pos k)) (k+1)
  choose J f hf using hh
  exact ⟨J,f,hf⟩

theorem pattern_error {A : ℕ → Finset ℕ} (hf : Stable f A τ)
    (h : Pattern f I w k s) :
    ∀ᶠ Y in scales, ∑ i ∈ I, err (A Y) Y (shifts (width Y) w s i) ≤ width Y*τ^2 := by
  have he : ∀ᶠ Y in scales, ∀ i ∈ I,
      err (A Y) Y (shifts (width Y) w s i) ≤ (width Y:ℝ)*(τ^2*rate (k i)) := by
    apply (eventually_all_finset I).mpr
    intro i hi
    obtain ⟨x,y,j,hj,heq,ha⟩ := h.periods i hi
    filter_upwards [hf _ _ _ heq] with Y hy
    have hw : shifts (width Y) w s i =
        (j:ZMod (width Y))*((y:ZMod (width Y))-(x:ZMod (width Y))) := by
      have h' := congrArg (Nat.cast : ℕ → ZMod (width Y)) ha
      simp only [Nat.cast_add,Nat.cast_mul] at h'
      unfold shifts
      linear_combination -h'
    rw [hw]
    exact hy j hj
  filter_upwards [he] with Y hy
  apply (sum_le_sum hy).trans
  rw [← mul_sum,← mul_sum,← mul_assoc]
  exact mul_le_of_le_one_right (by positivity) h.cost

end

end A239428.Spectrum

namespace A239428.Spectrum
open Finset Filter Moment
open Triple (base base_pos)
open Real (log)
open scoped Classical ComplexConjugate
noncomputable section
variable {P : ℕ} [NeZero P] {A : Finset ℕ} {N Y K v r : ℕ}


open Classes
variable {ι : Type} {I : Finset ι} {τ : ℝ} {w k : ι → ℕ} {s : ℕ}
  {J : ℕ → ℕ} {f : ∀ k, ℕ → Fin (J k)}

theorem scale_level (ht : 0 < τ) (M : ℕ) :
    ∀ᶠ Y : ℕ in scales, 2*(M:ℝ)*log Y^4 ≤ τ*width Y := by
  filter_upwards [fixed_level ht (2*M),width_eq,
    (eventually_gt_atTop 0).filter_mono scales_le] with Y h hp hy
  rw [Nat.cast_mul,Nat.cast_ofNat] at h
  refine h.trans (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr ?_) ht.le)
  rw [hp]
  exact (Nat.pow_le_pow_right hy (by decide : 100 ≤ 200)).trans (Nat.le_mul_of_pos_left _ (by decide))

theorem pattern_mass {A : ℕ → Finset ℕ} {H : ℕ} {c : ℝ} (ha : Supply A H c)
    (hc : 0 < c) (hf : Stable f A (c^2/100))
    (h : Pattern f I w k s) (M : ℕ) :
    ∀ᶠ Y in scales, (c^2/100)^2/budget H * ↑(3*Y^200:ℕ) ≤
      ((active (Y^200) (3*Y^200) M I w).card:ℝ) := by
  have ht : 0 < c^2/100 := by positivity
  have hw : ∀ᶠ Y in scales, ∀ i ∈ I, w i < Y^200 :=
    (eventually_all_finset I).mpr fun i _ =>
      ((tendsto_pow_atTop (by decide : 200 ≠ 0)).eventually
        (eventually_gt_atTop (w i))).filter_mono scales_le
  filter_upwards [ha,hw,pattern_error hf h,width_eq,scale_level ht M,
    (eventually_ge_atTop (H+48)).filter_mono scales_le,
    (negligible H 2).filter_mono scales_le] with Y hy hh he hp hm hk h2
  obtain ⟨v,hv,g,hs⟩ := hy
  have hb := power_mass g hp hv hk (Nat.pow_le_pow_right (by omega) (by decide)) h2
  have hl := many_origins ht (first_moment hc hp hs) hb he
  refine le_trans ?_ (hl.trans (Nat.cast_le.mpr (transfer g hp ht hm hh h.anchor)))
  have := budget_pos H
  exact mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (by omega)) (by positivity)

structure Law {J : ℕ → ℕ} (f : ∀ k, ℕ → Fin (J k)) (δ : ℝ)
    (b L : ℕ → ℕ) : Prop where
  pos : 0 < δ
  start : Tendsto b scales atTop
  length : Tendsto L scales atTop
  high : ∀ (I : Finset ℕ) (w k : ℕ → ℕ) (s : ℕ), Pattern f I w k s → ∀ M : ℕ,
    ∀ᶠ Y in scales, δ * L Y ≤ ((active (b Y) (L Y) M I w).card:ℝ)

end

end A239428.Spectrum

namespace A239428.Spectrum
open Finset Filter Moment
open Triple (base base_pos)
open Real (log)
open scoped Classical ComplexConjugate
noncomputable section
variable {P : ℕ} [NeZero P] {A : Finset ℕ} {N Y K v r : ℕ}


open Classes Sift

theorem law :
    ∃ (δ : ℝ) (J : ℕ → ℕ) (f : ∀ k, ℕ → Fin (J k)) (b L : ℕ → ℕ), Law f δ b L := by
  by_cases h : Sift.Runs
  · choose b hb hh using fun Y : ℕ => many_adjacent h Y (Y+Y) Y
    have ht : Tendsto id scales atTop := scales_le
    refine ⟨1,fun _ => 1,fun _ _ => 0,b,id,one_pos,
      tendsto_atTop_mono (fun Y => (hb Y).le) ht,ht,?_⟩
    intro I w k s _ M
    filter_upwards [(eventually_ge_atTop M).filter_mono scales_le,
      (eventually_ge_atTop (I.sup w)).filter_mono scales_le] with Y hy hw
    rw [one_mul]
    apply Nat.cast_le.mpr
    have he : (Ioc (b Y) (b Y+Y)).card = Y := by simp
    apply le_trans he.ge
    apply card_le_card
    intro n hn
    refine mem_filter.mpr ⟨hn,?_⟩
    intro i hi
    have hl := mem_Ioc.mp hn
    have hu := (le_sup hi (f:=w)).trans hw
    exact hy.trans_lt (hh Y _ (mem_Ioc.mpr ⟨by omega,by omega⟩))
  obtain ⟨H,c,hc,he⟩ := eventual_gate h
  obtain ⟨A,hA⟩ := select (he.filter_mono scales_le)
  have ha : Supply A H c := hA
  obtain ⟨J,f,hf⟩ := stable_supply ha (show 0 < c^2/100 by positivity)
  have ht : Tendsto (fun Y : ℕ => Y^200) scales atTop :=
    (tendsto_pow_atTop (by decide)).mono_left scales_le
  have := budget_pos H
  exact ⟨(c^2/100)^2/budget H,J,f,fun Y => Y^200,fun Y => 3*Y^200,by positivity,ht,
    tendsto_atTop_mono (fun Y => Nat.le_mul_of_pos_left _ (by decide : 0 < 3)) ht,
    fun _ _ _ _ hp M => pattern_mass ha hc hf hp M⟩

end

end A239428.Spectrum

namespace A239428.Spectrum
open Finset Filter Moment
open Triple (base base_pos)
open Real (log)
open scoped Classical ComplexConjugate
noncomputable section
variable {P : ℕ} [NeZero P] {A : Finset ℕ} {N Y K v r : ℕ}


open Classes
variable {δ : ℝ} {b L J : ℕ → ℕ} {f : ∀ k, ℕ → Fin (J k)}

theorem finite_window (h : Law f δ b L) {I : Finset ℕ} {w k : ℕ → ℕ} {s : ℕ}
    (hp : Pattern f I w k s) (M B : ℕ) :
    ∃ a > B, ∃ l > B, δ*l ≤ ((active a l M I w).card:ℝ) := by
  obtain ⟨Y,hy,hu,hv⟩ := ((h.start.eventually (eventually_gt_atTop B)).and
    ((h.length.eventually (eventually_gt_atTop B)).and (h.high I w k s hp M))).exists
  exact ⟨b Y,hy,L Y,hu,hv⟩

theorem progression {D x y : ℕ} (hxy : x < y) (he : f D x = f D y) :
    Pattern f (range (D+1)) (fun j => j*(y-x)) (fun _ => D) 0 := by
  refine ⟨⟨0,mem_range.mpr (by omega),zero_mul _⟩,?_,?_⟩
  · rw [sum_const,card_range,nsmul_eq_mul,rate,one_div,inv_pow,← div_eq_mul_inv,
      div_le_iff₀ (by positivity),one_mul]
    exact_mod_cast Nat.lt_two_pow_self (n:=D)
  · intro i hi
    have := mem_range.mp hi
    exact ⟨x,y,i,by omega,he,by rw [zero_add,← mul_add,Nat.sub_add_cancel hxy.le]⟩

theorem collision {J : ℕ} (f : ℕ → Fin J) {X : Finset ℕ} (h : J < X.card) :
    ∃ x ∈ X, ∃ y ∈ X, x < y ∧ f x = f y := by
  obtain ⟨x,y,hne,he⟩ := Fintype.exists_ne_map_eq_of_card_lt (fun x : X => f x.val)
    (by rw [Fintype.card_fin,Fintype.card_coe];exact h)
  rcases lt_or_gt_of_ne (show x.val ≠ y.val from fun h => hne (Subtype.ext h)) with h|h
  · exact ⟨x,x.property,y,y.property,h,he⟩
  · exact ⟨y,y.property,x,x.property,h,he.symm⟩

theorem common_progressions :
    ∃ δ : ℝ, 0 < δ ∧ ∀ D : ℕ, ∃ J : ℕ, ∀ X : Finset ℕ, J < X.card →
    ∃ x ∈ X, ∃ y ∈ X, x < y ∧ ∀ M B : ℕ, ∃ a > B, ∃ l > B,
      δ*l ≤ ((active a l M (range (D+1)) (fun j => j*(y-x))).card:ℝ) := by
  obtain ⟨δ,J,f,b,L,h⟩ := law
  refine ⟨δ,h.pos,fun D => ⟨J D,?_⟩⟩
  intro X hX
  obtain ⟨x,hx,y,hy,hxy,he⟩ := collision (f D) hX
  exact ⟨x,hx,y,hy,hxy,finite_window h (progression hxy he)⟩

end

end A239428.Spectrum

namespace A239428.Spectrum
open Finset Filter Moment
open Triple (base base_pos)
open Real (log)
open scoped Classical ComplexConjugate
noncomputable section
variable {P : ℕ} [NeZero P] {A : Finset ℕ} {N Y K v r : ℕ}


open Classes
variable {δ : ℝ} {b L J : ℕ → ℕ} {f : ∀ k, ℕ → Fin (J k)}

theorem thinning (f : ∀ k, ℕ → Fin (J k)) {X : Set ℕ} (hx : X.Infinite) :
    ∃ u : ℕ → ℕ, StrictMono u ∧ (∀ n, u n ∈ X) ∧
      ∀ i j, i ≤ j → f (i+1) (u i) = f (i+1) (u j) := by
  let a := Nat.nth (fun n => n ∈ X)
  have hX : (Set.ofPred (fun n => n ∈ X)).Infinite := hx
  have ha : StrictMono a := Nat.nth_strictMono hX
  have hb (i : ℕ) : ∃ t, ∀ᶠ Y in scales, f (i+1) (a Y) = t := by
    obtain ⟨c,hc⟩ := freeze (fun Y _ => f (i+1) (a Y))
    exact ⟨c 0,hc 0⟩
  choose t ht using hb
  have hh (n : ℕ) : ∃ᶠ Y : ℕ in atTop, ∀ i ∈ range (n+1), f (i+1) (a Y) = t i := by
    have he : ∀ᶠ Y in scales, ∀ i ∈ range (n+1), f (i+1) (a Y) = t i :=
      (eventually_all_finset _).mpr fun i _ => ht i
    exact he.frequently.filter_mono scales_le
  obtain ⟨g,hg,hc⟩ := extraction_forall_of_frequently hh
  refine ⟨a ∘ g,ha.comp hg,fun n => Nat.nth_mem_of_infinite hX _,?_⟩
  intro i j hij
  exact (hc i i (mem_range.mpr (by omega))).trans (hc j i (mem_range.mpr (by omega))).symm

theorem cost_bound (n : ℕ) : ∑ i ∈ range n, rate (i+1) ≤ 1 := by
  suffices (∑ i ∈ range n, rate (i+1)) + rate n = 1 by linarith [rate_pos n]
  induction n with
  | zero => simp [rate]
  | succ n ih =>
    rw [sum_range_succ]
    have he : rate (n+1) = rate n/2 := by unfold rate;rw [pow_succ];ring
    linarith

theorem chain {u : ℕ → ℕ} (hu : ∀ i j, i ≤ j → f (i+1) (u i) = f (i+1) (u j))
    (r : ℕ) : Pattern f (range (r+1)) u (fun i => i+1) (u r) := by
  refine ⟨⟨r,mem_range.mpr (by omega),rfl⟩,cost_bound _,?_⟩
  intro i hi
  have := mem_range.mp hi
  exact ⟨u r,u i,1,by omega,(hu i r (by omega)).symm,by ring⟩

theorem infinite_patterns :
    ∃ δ : ℝ, 0 < δ ∧ ∀ X : Set ℕ, X.Infinite →
    ∃ u : ℕ → ℕ, StrictMono u ∧ (∀ n, u n ∈ X) ∧
    ∀ r M B : ℕ, ∃ a > B, ∃ l > B, δ*l ≤ ((active a l M (range (r+1)) u).card:ℝ) := by
  obtain ⟨δ,J,f,b,L,h⟩ := law
  refine ⟨δ,h.pos,?_⟩
  intro X hx
  obtain ⟨u,hu,hh,he⟩ := thinning f hx
  exact ⟨u,hu,hh,fun r => finite_window h (chain he r)⟩

end

end A239428.Spectrum

namespace A239428.Explicit
open OMA.S_oeis_a239428 Sharp Chebyshev Finset
open Real (log)
open scoped Classical
noncomputable section
variable {n m t : ℕ}


theorem log_increment {x : ℝ} (hx : 0 < x) :
    x * (log (x+1) - log x) ≤ 1 ∧ 1 ≤ (x+1) * (log (x+1)-log x) := by
  have h := Real.log_le_sub_one_of_pos (show 0 < (x+1)/x by positivity)
  have h' := Real.log_le_sub_one_of_pos (show 0 < x/(x+1) by positivity)
  rw [Real.log_div (by positivity) hx.ne'] at h
  rw [Real.log_div hx.ne' (by positivity)] at h'
  have ha := mul_le_mul_of_nonneg_right h hx.le
  have hb := mul_le_mul_of_nonneg_right h' (by positivity : 0 ≤ x+1)
  rw [sub_mul,sub_mul,div_mul_cancel₀ _ hx.ne'] at ha
  rw [sub_mul,sub_mul,div_mul_cancel₀ _ (by positivity)] at hb
  constructor <;> linarith

theorem factorial_bounds (hn : 0 < n) :
    n*log n-n+1 ≤ L n ∧ L n ≤ n*log n-n+1+log n := by
  induction n, hn using Nat.le_induction with
  | base => simp [L]
  | succ n hn ih =>
    have he : L (n+1) = L n + log ↑(n+1:ℕ) := sum_range_succ _ _
    rw [he,Nat.cast_add_one]
    obtain ⟨hl,hu⟩ := log_increment (Nat.cast_pos (α:=ℝ) |>.mpr hn)
    constructor <;> linarith

theorem fixed_constant :
    39*log 2 ≤ 30*log 30 - 15*log 15 - 10*log 10 - 6*log 6 ∧
    30*log 30 - 15*log 15 - 10*log 10 - 6*log 6 ≤ 40*log 2 := by
  have h₁ := Real.log_le_log (by positivity) (show
    (2:ℝ)^39*(15^15*10^10*6^6) ≤ 30^30 by norm_num)
  have h₂ := Real.log_le_log (by positivity) (show
    (30:ℝ)^30 ≤ 2^40*(15^15*10^10*6^6) by norm_num)
  rw [Real.log_mul (by positivity) (by positivity),Real.log_mul (by positivity) (by positivity),
    Real.log_mul (by positivity) (by positivity)] at h₁ h₂
  simp only [Real.log_pow] at h₁ h₂
  norm_num at h₁ h₂
  constructor <;> linarith

end

end A239428.Explicit

namespace A239428.Explicit
open OMA.S_oeis_a239428 Sharp Chebyshev Finset
open Real (log)
open scoped Classical
noncomputable section
variable {n m t : ℕ}


theorem scaled_bounds (hn : 0 < n) {k : ℕ} (hk : 0 < k) (hk' : k ≤ 30) :
    let F := (k:ℝ)*n*(log k+log n)-k*n+1
    F ≤ L (k*n) ∧ L (k*n) ≤ F + log ↑(30*n:ℕ) := by
  have h := factorial_bounds (Nat.mul_pos hk hn)
  rw [Nat.cast_mul,Real.log_mul (by positivity) (by positivity)] at h
  refine ⟨h.1,h.2.trans (add_le_add_right ?_ _)⟩
  rw [← Real.log_mul (by positivity) (by positivity)]
  exact Real.log_le_log (by positivity) (by exact_mod_cast Nat.mul_le_mul_right n hk')

theorem A_bounds (ht : 0 < t) (hd : 30 ∣ t) :
    13/10*(t:ℝ)*log 2 - 1 - 3*log t ≤ A t ∧
    A t ≤ 4/3*(t:ℝ)*log 2 + 2*log t := by
  obtain ⟨n,rfl⟩ := hd
  have hn : 0 < n := by omega
  have h₁ := scaled_bounds hn (by decide : 0 < 30) le_rfl
  have h₂ := scaled_bounds hn (by decide : 0 < 15) (by decide)
  have h₃ := scaled_bounds hn (by decide : 0 < 10) (by decide)
  have h₄ := scaled_bounds hn (by decide : 0 < 6) (by decide)
  have h₅ := scaled_bounds hn (by decide : 0 < 1) (by decide)
  have h₆ := mul_le_mul_of_nonneg_left fixed_constant.1 (Nat.cast_nonneg (α:=ℝ) n)
  have h₇ := mul_le_mul_of_nonneg_left fixed_constant.2 (Nat.cast_nonneg (α:=ℝ) n)
  rw [A,show 30*n/2=15*n by omega,show 30*n/3=10*n by omega,show 30*n/5=6*n by omega,
    show 30*n/30=n by omega]
  norm_num at h₁ h₂ h₃ h₄ h₅ ⊢
  constructor <;> linarith

theorem psi_short (n : ℕ) : psi n ≤ A n + psi (↑(n/6) : ℝ) := by
  rw [A_expand,psi_expand n 6 (by decide),psi,Nat.floor_natCast,← sum_add_distrib]
  apply sum_le_sum
  intro d hd
  have ht := Nat.div_pos (mem_Ioc.mp hd).2 (mem_Ioc.mp hd).1
  rw [← add_mul]
  apply le_mul_of_one_le_left ArithmeticFunction.vonMangoldt_nonneg
  split
  · rcases w_cases (n/d) with h|h <;> linarith
  · rename_i h
    have hh := weight_lower ht
    rw [if_neg h,if_neg (by omega : ¬7 ≤ n/d),if_neg (by omega : ¬10 ≤ n/d)] at hh
    linarith

end

end A239428.Explicit

namespace A239428.Explicit
open OMA.S_oeis_a239428 Sharp Chebyshev Finset
open Real (log)
open scoped Classical
noncomputable section
variable {n m t : ℕ}


theorem psi_stage (ht : 0 < t) {d : ℕ} (hd : 0 < d) (h : d*30 ∣ t) :
    psi (↑(t/d):ℝ) ≤ 4/3*((t:ℝ)/d)*log 2 + 2*log t + psi (↑(t/(d*6)):ℝ) := by
  have hv := Nat.div_pos (Nat.le_of_dvd ht (dvd_of_mul_right_dvd h)) hd
  have ha := (A_bounds hv (Nat.dvd_div_of_mul_dvd h)).2
  have hh := Real.log_le_log (Nat.cast_pos (α:=ℝ) |>.mpr hv)
    (Nat.cast_le.mpr (Nat.div_le_self t d))
  have he := psi_short (t/d)
  rw [Nat.div_div_eq_div_mul] at he
  have ht' : (↑(t/d):ℝ) = (t:ℝ)/d := Nat.cast_div_charZero (dvd_of_mul_right_dvd h)
  rw [← ht']
  linarith

theorem psi_four (ht : 0 < t) (hd : 6480 ∣ t) :
    psi t ≤ 161/100 * (t:ℝ) * log 2 + 8*log t := by
  have hu := psi_stage ht (by decide : 0 < 1) (dvd_trans (by decide) hd)
  have hv := psi_stage ht (by decide : 0 < 6) (dvd_trans (by decide) hd)
  have hw := psi_stage ht (by decide : 0 < 36) (dvd_trans (by decide) hd)
  have hx := psi_stage ht (by decide : 0 < 216) (dvd_trans (by decide) hd)
  have hy := psi_le_const_mul_self (x:=↑(t/1296:ℕ)) (by positivity)
  rw [show (4:ℝ)=2^2 by norm_num,Real.log_pow,Nat.cast_div_charZero
    (dvd_trans (by decide : 1296 ∣ 6480) hd)] at hy
  norm_num at hu hv hw hx hy
  rw [Nat.cast_div_charZero (dvd_trans (by decide : 1296 ∣ 6480) hd)] at hx
  norm_num at hx
  linarith only [hu,hv,hw,hx,hy,mul_lt_mul_of_pos_right Real.log_two_gt_d9
    (Nat.cast_pos (α:=ℝ) |>.mpr ht)]

theorem theta_gap (ht : 0 < t) :
    theta (↑(2*t:ℕ):ℝ) - theta t ≤ (intervalCount t:ℝ)*log ↑(2*t:ℕ) := by
  have hh : t.primesLE ⊆ (2*t).primesLE := Nat.primesLE_mono (by omega)
  rw [theta_eq_sum_primesLE_log,theta_eq_sum_primesLE_log,← sum_sdiff_eq_sub hh]
  have hc : ((2*t).primesLE \ t.primesLE).card = intervalCount t := by
    rw [card_sdiff_of_subset hh,Nat.primesLE_card_eq_primeCounting,
      Nat.primesLE_card_eq_primeCounting,intervalCount]
  rw [← hc,← nsmul_eq_mul,← sum_const]
  apply sum_le_sum
  intro p hp
  have h := Nat.mem_primesLE.mp (mem_sdiff.mp hp).1
  exact Real.log_le_log (Nat.cast_pos.mpr h.2.pos) (Nat.cast_le.mpr h.1)

end

end A239428.Explicit

namespace A239428.Explicit
open OMA.S_oeis_a239428 Sharp Chebyshev Finset
open Real (log)
open scoped Classical
noncomputable section
variable {n m t : ℕ}


theorem log_limit (ht : 0 < t) (hu : t ≤ 2^m) :
    log t ≤ m*log 2 := by
  rw [← Real.log_pow]
  exact Real.log_le_log (by positivity) (by exact_mod_cast hu)

theorem level_gap (ht : 0 < t) (hd : 6480 ∣ t) (hu : 2*t ≤ 2^m)
    {r : ℕ} (hr : 2*t ≤ r^2) :
    99*t ≤ 100*(m*intervalCount t + 2 + 11*m + 2*r*m) := by
  have h₀ : (1:ℝ) ≤ ↑(2*t:ℕ) := by exact_mod_cast (show 1 ≤ 2*t by omega)
  have hh : Real.sqrt ↑(2*t:ℕ) ≤ (r:ℝ) := by
    exact Real.sqrt_le_iff.mpr ⟨by positivity,by exact_mod_cast hr⟩
  have hlog := log_limit (by omega : 0 < 2*t) hu
  have hl := log_limit ht (show t ≤ 2^m by omega)
  have hac := dvd_trans (by decide : 30 ∣ 6480) hd
  have ha := (A_bounds (by omega : 0 < 2*t) (dvd_mul_of_dvd_right hac 2)).1.trans
    (psi_sandwich _).1
  rw [Nat.cast_mul,Nat.cast_ofNat] at ha
  have he := psi_sub_theta_le h₀
  have hsum := mul_le_mul hh hlog (Real.log_nonneg h₀) (by positivity)
  have hv := mul_le_mul_of_nonneg_left hlog (Nat.cast_nonneg (α:=ℝ) (intervalCount t))
  have hp := theta_gap ht
  have hb := psi_four ht hd
  have hw := theta_le_psi t
  norm_num at he hsum hp hv hlog
  have hi : (99:ℝ)*t ≤ 100*((m:ℝ)*intervalCount t + 2 + 11*m + 2*r*m) := by
    apply le_of_mul_le_mul_right _ (by positivity : 0 < log 2)
    linarith only [hl,ha,he,hsum,hv,hp,hb,hw,hlog,Real.log_two_gt_d9]
  exact_mod_cast hi

theorem many_levels (hd : 30 ∣ t) (hu : t ≤ 2^m) :
    13*t ≤ 10*(m*Nat.primeCounting t + 2 + 3*m) := by
  rcases Nat.eq_zero_or_pos t with h|h
  · simp [h]
  have ha := ((A_bounds h hd).1.trans (psi_sandwich _).1).trans
    (psi_le_primeCounting_mul_log t)
  have hl := log_limit h hu
  have hv := mul_le_mul_of_nonneg_left hl (Nat.cast_nonneg (α:=ℝ) (Nat.primeCounting t))
  have hi : (13:ℝ)*t ≤ 10*((m:ℝ)*Nat.primeCounting t + 2 + 3*m) := by
    apply le_of_mul_le_mul_right _ (by positivity : 0 < log 2)
    linarith only [ha,hl,hv,Real.log_two_gt_d9]
  exact_mod_cast hi

end

end A239428.Explicit

namespace A239428.Explicit
open OMA.S_oeis_a239428 Sharp Chebyshev Finset
open Real (log)
open scoped Classical
noncomputable section
variable {n m t : ℕ}


def endpoint (x : ℕ) := 6480*(x/6480)
def reach (m x : ℕ) :=
  (99*endpoint x - 100*(2 + 11*(m+1) + 2*2^(m/2+1)*(m+1))) / (100*(m+1))
def cutoff (m x : ℕ) := 30*(min (reach m x) (2^(m-4))/30)
def mass (m x : ℕ) :=
  596000 + (13*cutoff m x - 10*(2+3*(m-4))) / (10*(m-4))

theorem endpoint_le (x : ℕ) : endpoint x ≤ x := Nat.mul_div_le _ _

theorem endpoint_ge {x : ℕ} (hx : 2^24 ≤ x) : 8385361 ≤ endpoint x := by
  unfold endpoint
  omega

theorem reach_le {x : ℕ} (hx : 2^24 ≤ x) (hu : x ≤ 2^m) :
    reach m x ≤ intervalCount (endpoint x) := by
  have hh := endpoint_ge hx
  have hl := endpoint_le x
  have ht : 2*endpoint x ≤ 2^(m+1) := by rw [pow_succ];omega
  have hr : 2*endpoint x ≤ (2^(m/2+1))^2 := by
    rw [← pow_mul]
    exact ht.trans (Nat.pow_le_pow_right (by decide) (by omega))
  have h := level_gap (by omega : 0 < endpoint x) (dvd_mul_right ..) ht hr
  unfold reach
  apply Nat.div_le_of_le_mul
  rw [Nat.mul_assoc 100]
  omega

theorem mass_le {x : ℕ} (hx : 2^24 ≤ x) (hu : x ≤ 2^m) :
    mass m x ≤ 596000 + Nat.primeCounting (intervalCount (endpoint x)) := by
  have ht : cutoff m x ≤ min (reach m x) (2^(m-4)) := Nat.mul_div_le _ _
  have hh := many_levels (t:=cutoff m x) (dvd_mul_right ..) (ht.trans (min_le_right ..))
  have he := (ht.trans (min_le_left ..)).trans (reach_le hx hu)
  unfold mass
  apply Nat.add_le_add_left
  apply le_trans _ (Nat.monotone_primeCounting he)
  apply Nat.div_le_of_le_mul
  rw [Nat.mul_assoc]
  omega

end

end A239428.Explicit

namespace A239428.Explicit
open OMA.S_oeis_a239428 Sharp Chebyshev Finset
open Real (log)
open scoped Classical
noncomputable section
variable {n m t : ℕ}


def area (r : ℕ → ℕ) : ℕ → ℕ
  | 0 => 0
  | k+1 => area r k + (r (k+1)-r k)*r (8-(k+1))

def Region (b k : ℕ) (r : ℕ → ℕ) :=
  ∃ H ⊆ good 0 (k*b), H.card = r k ∧
    ∃ D : Finset (ℕ × ℕ), area r k ≤ D.card ∧
      ∀ z ∈ D, z.1 ∈ H ∧ (intervalCount z.2).Prime ∧ z.1+z.2 ≤ 8*b

theorem rectangles {r : ℕ → ℕ} {b k : ℕ} (hz : r 0 = 0)
    (hs : ∀ j < 7, r j ≤ r (j+1))
    (hr : ∀ j ≤ 7, r j ≤ (good 0 (j*b)).card) (hk : k ≤ 7) : Region b k r := by
  induction k with
  | zero => exact ⟨∅,empty_subset _,hz.symm,∅,le_rfl,by simp⟩
  | succ k ih =>
    obtain ⟨H,hH,hc,D,hl,hd⟩ := ih (by omega)
    have he : H ⊆ good 0 ((k+1)*b) :=
      hH.trans (filter_subset_filter _ (Ioc_subset_Ioc_right (Nat.mul_le_mul_right b (by omega))))
    have hh : r (k+1)-r k ≤ (good 0 ((k+1)*b) \ H).card := by
      rw [card_sdiff_of_subset he,hc]
      exact Nat.sub_le_sub_right (hr _ hk) _
    obtain ⟨T,hT,ht⟩ := exists_subset_card_eq hh
    have hu : Disjoint H T := by
      rw [disjoint_left]
      exact fun _ hx hy => (mem_sdiff.mp (hT hy)).2 hx
    let Y := good 0 ((8-(k+1))*b)
    have hv : Disjoint D (T ×ˢ Y) := by
      rw [disjoint_left]
      exact fun z hx hy => disjoint_left.mp hu (hd z hx).1 (mem_product.mp hy).1
    refine ⟨H ∪ T,union_subset he (hT.trans sdiff_subset),?_,D ∪ T ×ˢ Y,?_,?_⟩
    · rw [card_union_of_disjoint hu,hc,ht]
      have := hs k (by omega)
      omega
    · rw [card_union_of_disjoint hv,card_product,ht,area]
      exact Nat.add_le_add hl (Nat.mul_le_mul_left _ (hr _ (by omega)))
    · intro z hz
      rcases mem_union.mp hz with hz | hz
      · exact ⟨mem_union_left _ (hd z hz).1,(hd z hz).2⟩
      obtain ⟨hx,hy⟩ := mem_product.mp hz
      have h₁ := (mem_Ioc.mp (mem_filter.mp (mem_sdiff.mp (hT hx)).1).1).2
      have h₂ := (mem_Ioc.mp (mem_filter.mp hy).1).2
      refine ⟨mem_union_right _ hx,(mem_filter.mp hy).2,(Nat.add_le_add h₁ h₂).trans ?_⟩
      rw [← add_mul,Nat.add_sub_of_le (by omega : k+1 ≤ 8)]

end

end A239428.Explicit

namespace A239428.Explicit
open OMA.S_oeis_a239428 Sharp Chebyshev Finset
open Real (log)
open scoped Classical
noncomputable section
variable {n m t : ℕ}


open Scale

theorem region_bound {b k j : ℕ} {r : ℕ → ℕ} (h : Region b k r)
    (hb : 8*b ≤ n) (hn : n < 2^j) : area r k ≤ F n j := by
  obtain ⟨H,hH,_,D,hl,hd⟩ := h
  have hu : Set.MapsTo (fun z : ℕ × ℕ => z.1+z.2) ↑D ↑(Icc (n+1-2^j) n) :=
    fun z hz => mem_Icc.mpr ⟨by omega, (hd z hz).2.2.trans hb⟩
  apply hl.trans
  rw [F,card_eq_sum_card_fiberwise hu]
  apply sum_le_sum
  intro t _
  apply card_le_card_of_injOn Prod.fst
  · intro z hz
    obtain ⟨hz,he⟩ := mem_filter.mp hz
    obtain ⟨hx,hy,_⟩ := hd z hz
    have ht : t-z.1=z.2 := by change z.1+z.2=t at he;omega
    exact mem_ordered.mpr ⟨(mem_filter.mp (hH hx)).2,ht.symm ▸ hy⟩
  · rintro ⟨x,y⟩ h₁ ⟨z,w⟩ h₂ he
    have ha : x+y=t := (mem_filter.mp h₁).2
    have hb : z+w=t := (mem_filter.mp h₂).2
    change x=z at he
    exact Prod.ext he (show y=w by omega)

def table (m j : ℕ) := if j = 0 then 0 else mass m (j*2^(m-3))

set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
theorem check_table : ∀ i : Fin 25,
    let m := i.val+27
    (∀ j : Fin 7, table m j.val ≤ table m (j.val+1)) ∧
    9*5^(m-1) < area (table m) 7*2^(m-1) := by
  decide +kernel

end

end A239428.Explicit
