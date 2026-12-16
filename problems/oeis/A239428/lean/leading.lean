import OMAStatements.S_oeis_a239428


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

