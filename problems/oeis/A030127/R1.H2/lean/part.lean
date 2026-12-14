import Mathlib

open Finset
namespace OddSomos

private def bitSign (n : ℕ) : ZMod 3 :=
  if h : n = 0 then 0 else
  if n % 2 = 0 then bitSign (n / 2) else 1 - bitSign (n / 2)
termination_by n

private lemma bit_zero : bitSign 0 = 0 := by rw [bitSign]; simp

private lemma bit_even (n : ℕ) : bitSign (2*n) = bitSign n := by
  by_cases h : n = 0
  · simp [h]
  rw [bitSign]
  simp [h]

private lemma bit_odd (n : ℕ) : bitSign (2*n+1) = 1 - bitSign n := by
  rw [bitSign]
  rw [dif_neg (by omega), if_neg (by omega), show (2*n+1)/2 = n by omega]

private lemma bit_cases (n : ℕ) : bitSign n = 0 ∨ bitSign n = 1 := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases hn : n = 0
    · simp [hn, bit_zero]
    rw [bitSign, dif_neg hn]
    rcases ih (n/2) (by omega) with e | e <;> rw [e] <;> split <;> simp

private def wt (n : ℕ) := bitSign n - bitSign (n-1)

private lemma wt_pairs (i : ℕ) (hi : 1 ≤ i) :
    wt (2*i) + wt (2*i-1) = wt i ∧
    wt (2*i+1) + wt (2*i) = -wt i := by
  unfold wt
  rw [bit_even, bit_odd, show 2*i+1-1 = 2*i by omega, bit_even,
    show 2*i-1-1 = 2*(i-1) by omega, bit_even, show 2*i-1 = 2*(i-1)+1 by omega, bit_odd]
  constructor <;> ring

private lemma wt_sum (n : ℕ) : ∑ i ∈ Icc 1 n, wt i = bitSign n := by
  induction n with
  | zero => simp [bit_zero]
  | succ n ih =>
    rw [sum_Icc_succ_top (by omega), ih]
    simp [wt]

private lemma wt_dual (X : ℕ → ZMod 3) (m : ℕ) :
    ∑ i ∈ Icc 1 (2*m+1), wt i * (X i + X (i+1)) =
      X 1 + ∑ i ∈ Icc 1 m, wt i * (X (2*i) - X (2*i+1)) +
      wt (2*m+1) * X (2*m+2) := by
  induction m with
  | zero =>
    have w : wt 1 = 1 := by
      have h := bit_odd 0
      simp [bit_zero] at h
      simp [wt, h, bit_zero]
    simp [w]
  | succ m ih =>
    rw [show 2*(m+1)+1 = 2*m+1+1+1 by omega, sum_Icc_succ_top (by omega),
      sum_Icc_succ_top (by omega), ih, sum_Icc_succ_top (by omega : 1 ≤ m+1)]
    obtain ⟨a,b⟩ := wt_pairs (m+1) (by omega)
    rw [show 2*(m+1)-1 = 2*m+1 by omega] at a
    rw [show 2*(m+1) = 2*m+2 by omega] at a b ⊢
    linear_combination X (2*m+2) * a + X (2*m+3) * b

private lemma recover (h : ℕ) (X : ℕ → ZMod 3)
    (hz : ∀ i, h < i → X i = 0)
    (hr : ∀ i, 1 ≤ i → i ≤ h → X i + X (i+1) = -1 + X (2*i) - X (2*i+1)) :
    X 1 = -bitSign h := by
  have e := wt_dual X h
  rw [hz (2*h+2) (by omega), mul_zero, add_zero] at e
  have cut : ∑ i ∈ Icc 1 h, wt i * (X i + X (i+1)) =
      ∑ i ∈ Icc 1 (2*h+1), wt i * (X i + X (i+1)) := by
    apply sum_subset
    · intro i hi
      simp only [mem_Icc] at hi ⊢
      omega
    intro i hi hn
    simp only [mem_Icc] at hi hn
    rw [hz i (by omega), hz (i+1) (by omega), add_zero, mul_zero]
  have sub : ∑ i ∈ Icc 1 h, wt i * (X i + X (i+1)) =
      ∑ i ∈ Icc 1 h, (wt i * (X (2*i) - X (2*i+1)) - wt i) := by
    apply sum_congr rfl
    intro i hi
    obtain ⟨lo,up⟩ := mem_Icc.mp hi
    rw [hr i lo up]
    ring
  rw [sum_sub_distrib, wt_sum, cut, e] at sub
  linear_combination sub

private lemma slide {R : Type*} [CommRing R] (h : ℕ) (hh : 1 ≤ h) (f g : ℕ → R) :
    (∑ i ∈ Icc 1 h, f i) - (∑ i ∈ Icc 1 h, g i) =
    (∑ i ∈ Icc 1 h, (f i - g (i-1))) + g 0 - g h := by
  induction h, hh using Nat.le_induction with
  | base => simp
  | succ h hh ih =>
    simp only [sum_Icc_succ_top (by omega : 1 ≤ h+1), Nat.add_sub_cancel]
    linear_combination ih

private def Row {R : Type*} [CommRing R] (n : ℕ) (a : ℕ → R) (k i : ℕ) :=
  a (n+k-i) * a (k+i)

private lemma early {R : Type*} [CommRing R] {n h : ℕ} (hn : n = 2*h+1) (hh : 4 ≤ h)
    (a : ℕ → R) (init : ∀ i < n, a i = 1)
    (rec : ∀ k < n, a (n+k) = ∑ i ∈ Icc 1 h, Row n a k i) (k : ℕ) (hk : k ≤ h) :
    a (n+k) = 1 + ((h : R)-1)*2^k := by
  have row (j : ℕ) (hj : j ≤ h) : a (n+j) = ∑ i ∈ Icc 1 h, a (n+j-i) := by
    rw [rec j (by omega)]
    apply sum_congr rfl
    intro i hi
    obtain ⟨_,u⟩ := mem_Icc.mp hi
    unfold Row
    rw [init (j+i) (by omega), mul_one]
  induction k with
  | zero =>
    rw [row _ hk]
    have e : ∑ i ∈ Icc 1 h, a (n+0-i) = ∑ _i ∈ Icc 1 h, (1 : R) := by
      apply sum_congr rfl
      intro i hi
      obtain ⟨l,_⟩ := mem_Icc.mp hi
      exact init _ (by omega)
    rw [e]
    simp [Nat.card_Icc]
  | succ k ih =>
    have e := slide h (by omega) (fun i => a (n+k.succ-i)) (fun i => a (n+k-i))
    have z : ∑ i ∈ Icc 1 h, (a (n+k.succ-i) - a (n+k-(i-1))) = 0 := by
      apply sum_eq_zero
      intro i hi
      obtain ⟨l,_⟩ := mem_Icc.mp hi
      rw [show n+k.succ-i = n+k-(i-1) by omega, sub_self]
    rw [← row _ hk, ← row _ (by omega : k ≤ h), z, Nat.sub_zero,
        init (n+k-h) (by omega), ih (by omega)] at e
    rw [pow_succ]
    linear_combination e

private structure Data (h n : ℕ) where
  hn : n = 2*h+1
  hh : 4 ≤ h
  hm : h%3 = 2
  a : ℕ → ZMod 3
  init : ∀ i < n, a i = 1
  rule : ∀ k < n, a (n+k) = ∑ i ∈ Icc 1 h, Row n a k i

namespace Data
variable {h n : ℕ} (d : Data h n)

private def x (j : ℕ) := d.a (2*n-j)
private def row (j i : ℕ) := d.x (j+i) * d.a (n-j+i)

private lemma row_sum (j : ℕ) (hj : 1 ≤ j) (jl : j ≤ h+1) :
    d.x j = ∑ i ∈ Icc 1 h, d.row j i := by
  have e := d.hn
  have u := d.hh
  unfold x
  rw [show 2*n-j = n+(n-j) by omega, d.rule _ (by omega)]
  apply sum_congr rfl
  intro i hi
  unfold Row row x
  rw [show n+(n-j)-i = 2*n-(j+i) by omega]

private lemma small (k : ℕ) (hk : k ≤ h) :
    d.a (n+k) = 1 + (-1)^k := by
  have m : (h : ZMod 3) = 2 := by rw [← ZMod.natCast_mod, d.hm]; norm_num
  rw [early d.hn d.hh d.a d.init d.rule k hk, m, show (2 : ZMod 3)-1 = 1 by decide,
    one_mul, show (2 : ZMod 3) = -1 by decide]

private lemma small_pair (k : ℕ) (hk : k+1 ≤ h) :
    d.a (n+k) + d.a (n+(k+1)) = 2 ∧ d.a (n+k) * d.a (n+(k+1)) = 0 := by
  rw [d.small k (by omega), d.small _ hk, pow_succ]
  have e : ((-1 : ZMod 3)^k)^2 = 1 := by rw [← pow_mul, mul_comm, pow_mul]; simp
  constructor
  · ring
  · linear_combination -e

private lemma row_diff (j i : ℕ) (hj : j ≤ h) (hi : i ∈ Icc 1 h) :
    d.row j i - d.row (j+1) (i-1) =
      (if i = j then d.x (2*j) else 0) - (if i = j+1 then d.x (2*j+1) else 0) := by
  have hn := d.hn
  have hh := d.hh
  obtain ⟨lo,up⟩ := mem_Icc.mp hi
  unfold row
  rw [show j+1+(i-1) = j+i by omega]
  by_cases e : i = j
  · subst i
    rw [if_pos rfl, if_neg (by omega), show n-j+j = n+0 by omega,
      d.small _ (by omega), d.init _ (by omega), show j+j = 2*j by omega]
    ring
  rw [if_neg e]
  by_cases u : i = j+1
  · subst i
    rw [if_pos rfl, show n-j+(j+1) = n+1 by omega, d.small _ (by omega),
      d.init _ (by omega), show j+(j+1) = 2*j+1 by omega]
    ring
  rw [if_neg u]
  by_cases v : i < j
  · rw [d.init (n-j+i) (by omega), d.init (n-(j+1)+(i-1)) (by omega), sub_self, sub_self]
  rw [show n-j+i = n+((i-j-2)+2) by omega, show n-(j+1)+(i-1) = n+(i-j-2) by omega,
    d.small _ (by omega), d.small _ (by omega), pow_add]
  ring

private lemma end_row (j : ℕ) (hj : j ≤ h) :
    d.row (j+1) h = if j = h then d.x (2*j+1) else 0 := by
  have hn := d.hn
  have hh := d.hh
  by_cases u : j = h
  · subst j
    unfold row
    rw [if_pos rfl, d.init _ (by omega), mul_one, show h+1+h = 2*h+1 by omega]
  unfold row x
  rw [if_neg u, show 2*n-(j+1+h) = n+(h-j) by omega,
    show n-(j+1)+h = n+(h-j-1) by omega]
  have t := (d.small_pair (h-j-1) (by omega)).2
  rw [show h-j-1+1 = h-j by omega, mul_comm] at t
  exact t

private lemma transition (j : ℕ) (hj : j ≤ h) :
    (∑ i ∈ Icc 1 h, d.row j i) + d.x (j+1) =
      (if 1 ≤ j then d.x (2*j) else 0) - d.x (2*j+1) := by
  have hn := d.hn
  have hh := d.hh
  have zero : d.row (j+1) 0 = d.x (j+1) := by
    unfold row
    rw [d.init _ (by omega), mul_one, Nat.add_zero]
  have e := slide h (by omega) (d.row j) (d.row (j+1))
  rw [← d.row_sum (j+1) (by omega) (by omega), zero, d.end_row j hj,
    sum_congr rfl (fun i hi => d.row_diff j i hj hi), sum_sub_distrib, sum_ite_eq', sum_ite_eq'] at e
  simp only [mem_Icc, hj, and_true, (by omega : 1 ≤ j+1), true_and] at e
  by_cases eq : j = h
  · rw [if_pos eq, if_neg (by omega : ¬ j+1 ≤ h)] at e
    grind
  rw [if_neg eq, if_pos (by omega : j+1 ≤ h)] at e
  grind

private lemma doubled (j : ℕ) (hj : 1 ≤ j) (ju : j ≤ h) :
    d.x j + d.x (j+1) = d.x (2*j) - d.x (2*j+1) := by
  rw [d.row_sum j hj (by omega), d.transition j ju, if_pos hj]

private lemma first_row : (∑ i ∈ Icc 1 h, d.row 0 i) = d.x 1 := by
  have e := d.transition 0 (by omega)
  simp at e
  grind

private lemma x_high (j : ℕ) (hj : h < j) (ju : j ≤ 2*h+1) :
    d.x j = 1 - (-1)^j := by
  have hn := d.hn
  unfold x
  rw [show 2*n-j = n+(n-j) by omega, d.small _ (by omega)]
  have p : (-1 : ZMod 3)^(n-j) * (-1)^j = -1 := by
    rw [← pow_add, show n-j+j = n by omega, hn, pow_succ, pow_mul]
    simp
  have q : ((-1 : ZMod 3)^j)^2 = 1 := by rw [← pow_mul, mul_comm, pow_mul]; simp
  linear_combination (-1 : ZMod 3)^j * p - (-1 : ZMod 3)^(n-j) * q

private lemma nonzero : d.x 1 ≠ 0 := by
  have hh := d.hh
  let X (j : ℕ) := if j ≤ h then d.x j - 1 + (-1)^j else 0
  have spec (j : ℕ) (hj : j ≤ 2*h+1) : X j = d.x j - 1 + (-1)^j := by
    unfold X
    split
    · rfl
    rw [d.x_high j (by omega) hj]
    ring
  have e : X 1 = -bitSign h := by
    apply recover h X
    · intro i hi
      exact if_neg (by omega)
    intro i hi hu
    rw [spec i (by omega), spec (i+1) (by omega), spec (2*i) (by omega),
      spec (2*i+1) (by omega), pow_succ, pow_succ, pow_mul]
    have t := d.doubled i hi hu
    simp only [neg_sq, one_pow] 
    grind
  rw [spec 1 (by omega), pow_one] at e
  rcases bit_cases h with u|u <;> rw [u] at e <;> grind

private lemma boundary :
    d.x (h-1) * d.a (n+(h+1)) =
      d.row 0 (h-1) + d.row 0 h := by
  have hn := d.hn
  have hh := d.hh
  have e := d.doubled h (by omega) le_rfl
  have f := d.doubled (h-1) (by omega) (by omega)
  rw [show h-1+1 = h by omega] at f
  simp only [row, Nat.zero_add, Nat.sub_zero]
  unfold x at e f ⊢
  rw [show 2*n-(h+1) = n+h by omega, show 2*n-2*h = n+1 by omega,
    show 2*n-(2*h+1) = n+0 by omega, d.small 1 (by omega), d.small 0 (by omega)] at e
  rw [show 2*n-2*(h-1) = n+3 by omega, show 2*n-(2*(h-1)+1) = n+2 by omega,
    d.small 3 (by omega), d.small 2 (by omega)] at f
  have p := d.small_pair (h-1) (by omega)
  rw [show h-1+1 = h by omega] at p
  rw [show n+(h+1) = 2*n-h by omega]
  grind

private lemma shift_sum {R : Type*} [AddCommMonoid R] (m : ℕ) (f : ℕ → R) :
    (∑ i ∈ Icc 2 (m+1), f i) = ∑ i ∈ Icc 1 m, f (i+1) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [sum_Icc_succ_top (by omega), ih, sum_Icc_succ_top (by omega : 1 ≤ m+1)]

private lemma tail_eq :
    (∑ i ∈ Icc 2 h, d.a (2*n+1-i) * d.a (n+1+i)) = ∑ i ∈ Icc 1 h, d.row 0 i := by
  have hh := d.hh
  have s := shift_sum (h-1) (fun i => d.a (2*n+1-i) * d.a (n+1+i))
  have t := sum_Icc_succ_top (by omega : 1 ≤ h-1+1) (d.row 0)
  rw [show h-1+1 = h by omega] at s t
  rw [s,t]
  have split (f : ℕ → ZMod 3) : (∑ i ∈ Icc 1 (h-1), f i) =
      ∑ i ∈ Icc 1 (h-2), f i + f (h-1) := by
    simpa only [show h-2+1 = h-1 by omega] using sum_Icc_succ_top (by omega : 1 ≤ h-2+1) f
  rw [split, split (d.row 0), add_assoc _ (d.row 0 (h-1))]
  congr 1
  · apply sum_congr rfl
    intro i hi
    obtain ⟨_,u⟩ := mem_Icc.mp hi
    simp only [row, x, Nat.zero_add, Nat.sub_zero, Nat.add_sub_add_right]
    rw [show n+1+(i+1) = n+(i+2) by omega, d.small _ (by omega), d.small i (by omega), pow_add]
    ring
  · rw [show 2*n+1-(h-1+1) = 2*n-(h-1) by omega,
        show n+1+(h-1+1) = n+(h+1) by omega]
    exact d.boundary

end Data

theorem mod_three (half : ℕ) (hh : 4 ≤ half) (hm : half % 3 = 2) :
  let order := 2 * half + 1
  ∀ block : ℕ → ℤ, (∀ i < order, block i = 1) →
    (∀ i, order ≤ i → i < 2 * order → block i =
      ∑ j ∈ Icc 1 half, block (i-j) * block (i-order+j)) →
    let first := ∑ j ∈ Icc 1 half, block (2*order-j) * block (order+j)
    let tail := ∑ j ∈ Icc 2 half, block (2*order+1-j) * block (order+1+j)
    ¬ (2*(half : ℤ)-1) ∣ tail-2*first := by
  intro n b init rule F T hdiv
  let a := fun i => (b i : ZMod 3)
  have ai : ∀ i < n, a i = 1 := by
    intro i hi
    simp [a, init i hi]
  have ar : ∀ k < n, a (n+k) = ∑ i ∈ Icc 1 half, Row n a k i := by
    intro k hk
    unfold Row a
    rw [rule (n+k) (by omega) (by omega), Nat.add_sub_cancel_left]
    push_cast
    rfl
  let d : Data half n := ⟨rfl,hh,hm,a,ai,ar⟩
  have fv : (F : ZMod 3) = d.x 1 := by
    rw [← d.first_row]
    simp only [F, Int.cast_sum, Int.cast_mul, Data.row, Data.x, Nat.zero_add, Nat.sub_zero]
    rfl
  have tv : (T : ZMod 3) = d.x 1 := by
    rw [← d.first_row, ← d.tail_eq]
    simp only [T, Int.cast_sum, Int.cast_mul]
    rfl
  have he : ((T - 2*F : ℤ) : ZMod 3) = 0 := by
    apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr
    refine dvd_trans ?_ hdiv
    norm_num
    omega
  push_cast at he
  rw [fv,tv] at he
  apply d.nonzero
  linear_combination -he

end OddSomos
#print axioms OddSomos.mod_three
