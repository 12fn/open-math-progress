import Mathlib

open Finset
namespace OddSomos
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

section Triangular

variable {R : Type*} [CommRing R]

private def A (d : R) (j k : ℕ) : R := 1 + if 2*j ≤ k then d*2^(k-2*j) else 0

private def C (n : ℕ) (a : ℕ → R) (d : R) (j : ℕ) :=
  a (2*n-j) - 1 - d*2^(n-j)

private lemma powSum (l u : ℕ) (hl : l ≤ u) :
    (∑ i ∈ Ico l u, (2:R)^i) = 2^u - 2^l := by
  rw [sum_Ico_eq_sub _ hl]
  have g (k : ℕ) : ∑ i ∈ range k, (2:R)^i = 2^k - 1 := by
    simpa only [show (2:R)-1 = 1 by ring, mul_one] using geom_sum_mul (2:R) k
  rw [g,g]
  ring

private lemma linSum (h n j : ℕ) (hn : n = 2*h+1) (hj : j ≤ h) :
    ∑ i ∈ Icc 1 h, ((2:R)^(n-j-i) + if j ≤ i then 2^(i-j) else 0) =
      2^(n-j) - 1 - if j=0 then 1 else 0 := by
  have l : (∑ i ∈ Icc 1 h, (2:R)^(n-j-i)) = ∑ k ∈ Ico (h+1-j) (n-j), (2:R)^k := by
    apply sum_bij' (fun i _ => n-j-i) (fun k _ => n-j-k) <;>
      intro i hi <;> simp only [mem_Icc,mem_Ico] at hi ⊢ <;> first | rfl | omega
  have r : (∑ i ∈ Icc 1 h, if j ≤ i then (2:R)^(i-j) else 0) =
      ∑ k ∈ Ico (1-j) (h+1-j), (2:R)^k := by
    rw [← sum_filter]
    apply sum_bij' (fun i _ => i-j) (fun k _ => k+j) <;>
      intro i hi <;> simp only [mem_filter,mem_Icc,mem_Ico] at hi ⊢ <;> first | rfl | omega
  rw [sum_add_distrib, l, r, powSum _ _ (by omega), powSum _ _ (by omega)]
  split
  · subst j
    simp
    ring
  rw [show 1-j = 0 by omega, pow_zero]
  ring

private lemma quadSum (h j : ℕ) (hj : j ≤ h) (v : R) :
    ∑ i ∈ Icc 1 h, (if j ≤ i then v else 0) =
      ((h:R)+1-j-(if j=0 then 1 else 0))*v := by
  have f : (Icc 1 h).filter (fun i => j ≤ i) = Icc (max 1 j) h := by
    ext
    simp
    omega
  rw [← sum_filter, f, sum_const, Nat.card_Icc, nsmul_eq_mul, Nat.cast_sub (by omega),
    Nat.cast_add, Nat.cast_one]
  split
  · subst j
    simp
  rw [max_eq_right (by omega : 1 ≤ j)]
  ring

private structure System (h n : ℕ) (a : ℕ → R) : Prop where
  hn : n = 2*h+1
  hh : 4 ≤ h
  init : ∀ i < n, a i = 1
  rule : ∀ k < n, a (n+k) = ∑ i ∈ Icc 1 h, Row n a k i

variable {h n : ℕ} {a : ℕ → R}

private def L (h n : ℕ) (a : ℕ → R) (j : ℕ) :=
  ∑ i ∈ Icc 1 h, a (2*n-(j+i)) * a (n-j+i)

private lemma System.factor (s : System h n a) (j i : ℕ) (hj : j ≤ h) (hi : i ≤ h) :
    a (n-j+i) = A ((h:R)-1) j (j+i) := by
  have hn := s.hn
  unfold A
  split
  · rw [show n-j+i = n+(j+i-2*j) by omega, early s.hn s.hh a s.init s.rule _ (by omega)]
  rw [s.init _ (by omega), add_zero]

private lemma expand (d c : R) (h n j i : ℕ) (hn : n = 2*h+1) (hj : j ≤ h) (hi : i ≤ h) :
    (1 + d*2^(n-(j+i)) + c) * A d j (j+i) =
    1 + d*(2^(n-j-i) + if j ≤ i then 2^(i-j) else 0) +
    (if j ≤ i then d^2*2^(n-2*j) else 0) + A d j (j+i) * c := by
  unfold A
  rw [show n-(j+i) = n-j-i by omega]
  by_cases v : j ≤ i
  · rw [if_pos v, if_pos v, if_pos (by omega : 2*j ≤ j+i), show j+i-2*j = i-j by omega,
      show n-2*j = (n-j-i)+(i-j) by omega, pow_add]
    ring
  rw [if_neg v, if_neg v, if_neg (by omega : ¬2*j ≤ j+i)]
  ring

private lemma System.zero_above (s : System h n a) (k : ℕ) (hk : h < k) (kn : k ≤ n) :
    C n a ((h:R)-1) k = 0 := by
  have hn := s.hn
  unfold C
  rw [show 2*n-k = n+(n-k) by omega, early hn s.hh a s.init s.rule _ (by omega)]
  ring

private lemma translate (v : ℕ → R) (h j : ℕ) (z : ∀ k, h < k → k ≤ h+j → v k = 0) :
    (∑ i ∈ Icc 1 h, v (j+i)) = ∑ k ∈ Icc 1 h, if j < k then v k else 0 := by
  calc
    _ = ∑ k ∈ Icc (j+1) (h+j), v k := by
      apply sum_bij' (fun i _ => j+i) (fun k _ => k-j) <;>
        intro i hi <;> simp only [mem_Icc] at hi ⊢ <;> first | rfl | omega
    _ = _ := by
      rw [← sum_filter]
      symm
      apply sum_subset
      · intro i hi
        simp only [mem_filter, mem_Icc] at hi ⊢
        omega
      intro k hk hv
      simp only [mem_filter, mem_Icc] at hk hv
      exact z k (by omega) (by omega)

private def B (d : R) (j k : ℕ) := if j < k then A d j k else 0
private def U (h n : ℕ) (d : R) (k : ℕ) := ((h:R)+1-k)*(d^2 * 2^(n-2*k))

private lemma System.linear (s : System h n a) (j : ℕ) (hj : j ≤ h) :
    let d := (h:R)-1
    L h n a j = h + d*(2^(n-j)-1-(if j=0 then 1 else 0)) +
      ((h:R)+1-j-(if j=0 then 1 else 0))*(d^2*2^(n-2*j)) +
      ∑ k ∈ Icc 1 h, B d j k * C n a d k := by
  intro d
  let v (k : ℕ) := A d j k * C n a d k
  have v0 (k : ℕ) (hk : h < k) (ku : k ≤ h+j) : v k = 0 := by
    have hn := s.hn
    unfold v d
    rw [s.zero_above k hk (by omega), mul_zero]
  have row (i : ℕ) (hi : i ∈ Icc 1 h) :
      a (2*n-(j+i)) * a (n-j+i) =
      1 + d*(2^(n-j-i) + if j ≤ i then 2^(i-j) else 0) +
      (if j ≤ i then d^2*2^(n-2*j) else 0) + v (j+i) := by
    obtain ⟨_,hi⟩ := mem_Icc.mp hi
    rw [s.factor j i hj hi]
    calc
      _ = (1 + d*2^(n-(j+i)) + C n a d (j+i)) * A d j (j+i) := by
        unfold C d
        ring
      _ = _ := expand _ _ _ _ _ _ s.hn hj hi
  unfold L
  rw [sum_congr rfl row, sum_add_distrib, sum_add_distrib, sum_add_distrib, ← mul_sum,
    linSum h n j s.hn hj, quadSum h j hj, translate v h j v0]
  simp only [sum_const, Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul, mul_one,
    B, ite_mul, zero_mul, v]

private lemma System.eqn (s : System h n a) (j : ℕ) (hj : j ∈ Icc 1 h) :
    let d := (h:R)-1
    C n a d j = U h n d j + ∑ k ∈ Icc 1 h, B d j k * C n a d k := by
  intro d
  have hn := s.hn
  obtain ⟨lo,hi⟩ := mem_Icc.mp hj
  have t : a (2*n-j) = L h n a j := by
    rw [show 2*n-j = n+(n-j) by omega, s.rule _ (by omega)]
    unfold L
    apply sum_congr rfl
    intro i _
    unfold Row
    rw [show n+(n-j)-i = 2*n-(j+i) by omega]
  unfold C U d
  rw [t, s.linear j hi, if_neg (by omega : j ≠ 0)]
  unfold C
  ring

private def W (d : R) (k : ℕ) : R :=
  if k = 0 then 1 else
  ∑ j ∈ range k, if _hj : j < k then W d j * A d j k else 0
termination_by k

private lemma W_zero (d : R) : W d 0 = 1 := by rw [W]; simp

private lemma W_eq (d : R) (k : ℕ) (hk : 0 < k) :
    W d k = ∑ j ∈ range k, W d j * A d j k := by
  rw [W, if_neg (by omega : k ≠ 0)]
  apply sum_congr rfl
  intro j hj
  rw [dif_pos (mem_range.mp hj)]

private lemma W_cut (d : R) (k h : ℕ) (hk : k ∈ Icc 1 h) :
    W d k = A d 0 k + ∑ j ∈ Icc 1 h, W d j * B d j k := by
  obtain ⟨hl,hu⟩ := mem_Icc.mp hk
  have t : range k = insert 0 ((Icc 1 h).filter (fun j => j < k)) := by
    ext i
    simp only [mem_range, mem_insert,mem_filter,mem_Icc]
    omega
  rw [W_eq d k hl,t,sum_insert (by simp),W_zero,one_mul,sum_filter]
  simp only [B,mul_ite,mul_zero]

private lemma resolve (h : ℕ) (d : R) (c u g w : ℕ → R)
    (hc : ∀ j ∈ Icc 1 h, c j = u j + ∑ k ∈ Icc 1 h, B d j k * c k)
    (hw : ∀ k ∈ Icc 1 h, w k = g k + ∑ j ∈ Icc 1 h, w j * B d j k) :
    ∑ k ∈ Icc 1 h, g k * c k = ∑ k ∈ Icc 1 h, w k * u k := by
  have t : ∑ j ∈ Icc 1 h, w j * c j =
      (∑ j ∈ Icc 1 h, w j * u j) +
      ∑ j ∈ Icc 1 h, ∑ k ∈ Icc 1 h, w j * B d j k * c k := by
    rw [← sum_add_distrib]
    apply sum_congr rfl
    intro j hj
    rw [hc j hj, mul_add, mul_sum]
    simp only [mul_assoc]
  rw [sum_comm (f := fun j k => w j * B d j k * c k)] at t
  have e : (∑ k ∈ Icc 1 h, w k * c k) =
      (∑ k ∈ Icc 1 h, g k * c k) +
      ∑ k ∈ Icc 1 h, ∑ j ∈ Icc 1 h, w j * B d j k * c k := by
    rw [← sum_add_distrib]
    apply sum_congr rfl
    intro k hk
    rw [hw k hk, add_mul, sum_mul]
  exact add_right_cancel (e.symm.trans t)

private lemma System.first (s : System h n a) :
    let d := (h:R)-1
    L h n a 0 = h + d*(2^n-2) + h*(d^2*2^n) + ∑ k ∈ Icc 1 h, W d k * U h n d k := by
  intro d
  have e := resolve h d (C n a d) (U h n d) (A d 0) (W d)
    (fun j hj => s.eqn j hj) (fun k hk => W_cut d k h hk)
  rw [← e, s.linear 0 (by omega)]
  have t : ∑ k ∈ Icc 1 h, B d 0 k * C n a d k = ∑ k ∈ Icc 1 h, A d 0 k * C n a d k := by
    apply sum_congr rfl
    intro k hk
    rw [B, if_pos (show 0 < k from (mem_Icc.mp hk).1)]
  unfold d at *
  rw [t]
  simp only [Nat.sub_zero, Nat.cast_zero, if_true,mul_zero]
  ring

private lemma A_step (d : R) (j k : ℕ) :
    A d j (k+1) - 2*A d j k = -1 + if 2*j = k+1 then d else 0 := by
  unfold A
  by_cases e : 2*j ≤ k
  · rw [if_pos e, if_pos (by omega : 2*j ≤ k+1), if_neg (by omega : 2*j ≠ k+1),
      show k+1-2*j = k-2*j+1 by omega, pow_succ]
    ring
  by_cases u : 2*j = k+1
  · rw [if_neg e, if_pos (by omega : 2*j ≤ k+1), if_pos u, show k+1-2*j = 0 by omega, pow_zero]
    ring
  rw [if_neg e, if_neg (by omega : ¬ 2*j ≤ k+1), if_neg u]
  ring

private def impulse (d : R) (k : ℕ) := if k%2 = 0 then d * W d (k/2) else 0

private lemma W_step (d : R) (k : ℕ) (hk : 2 ≤ k) :
    W d (k+1) - 2*W d k = W d k - ∑ j ∈ range k, W d j + impulse d (k+1) := by
  have t : ∑ j ∈ range k, (W d j * A d j (k+1) - 2*(W d j * A d j k)) =
      ∑ j ∈ range k, (-W d j + (if 2*j = k+1 then d*W d j else 0)) := by
    apply sum_congr rfl
    intro i _
    have e := A_step d i k
    by_cases u : 2*i = k+1
    · rw [if_pos u] at e ⊢
      linear_combination W d i * e
    rw [if_neg u] at e ⊢
    linear_combination W d i * e
  have u : (∑ j ∈ range k, if 2*j = k+1 then d * W d j else 0) = impulse d (k+1) := by
    unfold impulse
    split
    · rw [sum_eq_single_of_mem ((k+1)/2) (mem_range.mpr (by omega)), if_pos (by omega)]
      intro i _ hi
      exact if_neg (by omega)
    apply sum_eq_zero
    intro i _
    exact if_neg (by omega)
  have edge : A d k (k+1) = 1 := by rw [A, if_neg (by omega), add_zero]
  rw [sum_sub_distrib, ← mul_sum, ← W_eq d k (by omega), sum_add_distrib, sum_neg_distrib, u] at t
  rw [W_eq d (k+1) (by omega), sum_range_succ, edge]
  linear_combination t

private lemma W_recur (d : R) (k : ℕ) (hk : 2 ≤ k) :
    W d (k+2) - 4*W d (k+1) + 4*W d k = impulse d (k+2) - impulse d (k+1) := by
  have t := W_step d (k+1) (by omega)
  rw [sum_range_succ] at t
  linear_combination t - W_step d k hk

end Triangular

private lemma cast_system {h n : ℕ} (hn : n = 2*h+1) (hh : 4 ≤ h)
    (b : ℕ → ℤ) (hi : ∀ i < n, b i = 1)
    (hr : ∀ i, n ≤ i → i < 2*n → b i =
      ∑ j ∈ Icc 1 h, b (i-j) * b (i-n+j)) (m : ℕ) :
    System h n (fun i => (b i : ZMod m)) := by
  refine ⟨hn,hh,?_,?_⟩
  · intro i hu
    simp [hi i hu]
  intro k hk
  rw [hr (n+k) (by omega) (by omega), Nat.add_sub_cancel_left]
  unfold Row
  push_cast
  rfl

private lemma first_mod {h n m : ℕ} {a : ℕ → ZMod m} (s : System h n a) (hm : m ∣ h) :
    L h n a 0 = 2 - 2^n + ∑ k ∈ Icc 1 h,
      W (-1 : ZMod m) k * ((1-k : ZMod m)*2^(n-2*k)) := by
  have z := (ZMod.natCast_eq_zero_iff h m).mpr hm
  rw [s.first]
  simp only [U, z, zero_sub, zero_add, neg_sq, one_pow, one_mul, zero_mul, add_zero, neg_one_mul,
    neg_sub]

private lemma tiny_mod {h n m : ℕ} {a : ℕ → ZMod m} (s : System h n a)
    (hm : m ∣ h) (hm' : m ∣ 16) :
    L h n a 0 = 2 + 2*W (-1 : ZMod m) h := by
  have hn := s.hn
  have hh := s.hh
  have p : (2:ZMod m)^4 = 0 := by
    exact_mod_cast (ZMod.natCast_eq_zero_iff 16 m).mpr hm'
  have van (i : ℕ) (hi : 4 ≤ i) : (2:ZMod m)^i = 0 := by
    rw [show i = 4+(i-4) by omega, pow_add, p, zero_mul]
  rw [first_mod s hm, van n (by omega), sub_zero, sum_eq_single_of_mem h (mem_Icc.mpr ⟨by omega, le_rfl⟩)]
  · rw [(ZMod.natCast_eq_zero_iff h m).mpr hm, sub_zero, one_mul, show n-2*h = 1 by omega,
      pow_one, mul_comm (W _ h)]
  intro k hk hk'
  obtain ⟨lo,hi⟩ := mem_Icc.mp hk
  by_cases t : k+1 = h
  · have z : (k : ZMod m)+1 = 0 := by
      have e := (ZMod.natCast_eq_zero_iff h m).mpr hm
      rw [← t, Nat.cast_add, Nat.cast_one] at e
      exact e
    rw [show n-2*k = 3 by omega, show (1:ZMod m)-k = 2 by linear_combination -z,
      ← pow_succ', p, mul_zero]
  rw [van _ (by omega), mul_zero,mul_zero]

private lemma W_initial {R : Type*} [CommRing R] :
    W (-1:R) 1 = -1 ∧ W (-1:R) 2 = -3 ∧ W (-1:R) 3 = -9 := by
  have a : W (-1:R) 1 = -1 := by
    rw [W_eq _ _ (by decide)]
    norm_num [W_zero,A]
  have b : W (-1:R) 2 = -3 := by
    rw [W_eq _ _ (by decide), sum_range_succ]
    norm_num [W_zero,A,a]
  refine ⟨a,b,?_⟩
  rw [W_eq _ _ (by decide), sum_range_succ,sum_range_succ]
  norm_num [W_zero,A,a,b]

private def digit (k : ℕ) : ℤ :=
  if k < 4 then (if k = 2 then -3 else -1)
  else if k%2 = 0 then -digit (k/2) else digit (k/2)
termination_by k

private lemma W_digit {m : ℕ} (hm : m ∣ 16) (k : ℕ) (hk : 1 ≤ k) :
    2*W (-1:ZMod m) k = 2*(digit k : ZMod m) ∧ 8*W (-1:ZMod m) k = 8 := by
  have z : (16:ZMod m) = 0 := by exact_mod_cast (ZMod.natCast_eq_zero_iff 16 m).mpr hm
  induction k using Nat.strong_induction_on with
  | h k ih =>
    by_cases small : k < 4
    · obtain ⟨a,b,c⟩ := W_initial (R := ZMod m)
      interval_cases k <;> rw [digit] <;> norm_num [a,b,c] <;> grind
    have p := W_recur (-1:ZMod m) (k-2) (by omega)
    rw [show k-2+2 = k by omega, show k-2+1 = k-1 by omega] at p
    have q := (ih (k-1) (by omega) (by omega)).2
    have r := (ih (k-2) (by omega) (by omega)).2
    obtain ⟨u,v⟩ := ih (k/2) (by omega) (by omega)
    unfold impulse at p
    rw [digit, if_neg small]
    by_cases he : k%2 = 0
    · rw [if_pos he, if_neg (by omega : ¬ (k-1)%2 = 0)] at p
      rw [if_pos he, Int.cast_neg]
      constructor
      · linear_combination 2*p + q - r - u
      · linear_combination 8*p + 4*q - 4*r - v - z
    rw [if_neg he, if_pos (by omega : (k-1)%2 = 0), show (k-1)/2 = k/2 by omega] at p
    rw [if_neg he]
    constructor
    · linear_combination 2*p + q - r + u
    · linear_combination 8*p + 4*q - 4*r + v

theorem binary_obstruction {h n : ℕ} (hn : n = 2*h+1) (hh : 4 ≤ h)
    (b : ℕ → ℤ) (hi : ∀ i < n, b i = 1)
    (hr : ∀ i, n ≤ i → i < 2*n → b i =
      ∑ j ∈ Icc 1 h, b (i-j) * b (i-n+j))
    (hf : (h:ℤ) ∣ ∑ j ∈ Icc 1 h, b (2*n-j) * b (n+j))
    (m : ℕ) (hm : m ∣ h) (hm' : m ∣ 16) : (m:ℤ) ∣ 2+2*digit h := by
  apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ m).mp
  push_cast
  rw [← (W_digit hm' h (by omega)).1, ← tiny_mod (cast_system hn hh b hi hr m) hm hm']
  have t := (ZMod.intCast_zmod_eq_zero_iff_dvd _ m).mpr
    (dvd_trans (show (m:ℤ) ∣ (h:ℤ) by exact_mod_cast hm) hf)
  push_cast at t
  simpa only [L,Nat.zero_add,Nat.sub_zero] using t

private lemma leading (r k : ℕ) (hl : 2*2^r ≤ k) (hu : k < 3*2^r) :
    digit k = 3 ∨ digit k = -3 := by
  induction r generalizing k with
  | zero =>
    rw [pow_zero] at hl hu
    have t : k = 2 := by omega
    rw [t, digit]
    norm_num
  | succ r ih =>
    rw [pow_succ] at hl hu
    have p : 0 < 2^r := by positivity
    have t := ih (k/2) (by omega) (by omega)
    rw [digit, if_neg (by omega : ¬ k < 4)]
    split <;> omega

theorem leading_ten {h n : ℕ} (hn : n = 2*h+1) (hh : 4 ≤ h)
    (b : ℕ → ℤ) (hi : ∀ i < n, b i = 1)
    (hr : ∀ i, n ≤ i → i < 2*n → b i =
      ∑ j ∈ Icc 1 h, b (i-j) * b (i-n+j))
    (hm : 16 ∣ h) (r : ℕ) (hl : 2*2^r ≤ h) (hu : h < 3*2^r) :
    ¬ (h:ℤ) ∣ ∑ j ∈ Icc 1 h, b (2*n-j) * b (n+j) := by
  intro hf
  have t := binary_obstruction hn hh b hi hr hf 16 hm dvd_rfl
  norm_num at t
  rcases leading r h hl hu with e|e <;> omega

private lemma shift_sum {R : Type*} [AddCommMonoid R] (m : ℕ) (f : ℕ → R) :
    (∑ i ∈ Icc 2 (m+1), f i) = ∑ i ∈ Icc 1 m, f (i+1) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [sum_Icc_succ_top (by omega), ih, sum_Icc_succ_top (by omega : 1 ≤ m+1)]

section Second
variable {R : Type*} [CommRing R] {h n : ℕ} {a : ℕ → R}

private def T (h n : ℕ) (a : ℕ → R) :=
  ∑ i ∈ Icc 2 h, a (2*n+1-i) * a (n+1+i)

private lemma System.last (s : System h n a) :
    let d := (h:R)-1
    a (2*n-h) = 1+d*2^(h+1)+2*d^2 ∧
    a (2*n-(h-1)) = 1+d*2^(h+2)+18*d^2 := by
  intro d
  have hh := s.hh
  have hn := s.hn
  have u : C n a d h = 2*d^2 := by
    rw [s.eqn h (mem_Icc.mpr ⟨by omega,le_rfl⟩),sum_eq_zero]
    · unfold U d
      rw [show n-2*h = 1 by omega]
      ring
    intro k hk
    rw [B, if_neg (not_lt.mpr (mem_Icc.mp hk).2), zero_mul]
  have v : C n a d (h-1) = 18*d^2 := by
    unfold d at u
    rw [s.eqn (h-1) (mem_Icc.mpr ⟨by omega,by omega⟩),
      sum_eq_single_of_mem h (mem_Icc.mpr ⟨by omega,le_rfl⟩)]
    · rw [B, if_pos (by omega : h-1 < h), A, if_neg (by omega : ¬ 2*(h-1) ≤ h), u]
      unfold U d
      rw [show n-2*(h-1) = 3 by omega, Nat.cast_sub (by omega),Nat.cast_one]
      ring
    intro k hk he
    have := (mem_Icc.mp hk).2
    rw [B, if_neg (by omega : ¬ h-1 < k), zero_mul]
  unfold C at u v
  rw [show n-h = h+1 by omega] at u
  rw [show n-(h-1) = h+2 by omega] at v
  constructor
  · linear_combination u
  · linear_combination v

private lemma System.tail_sum (s : System h n a) :
    let d := (h:R)-1
    T h n a = 4*L h n a 0 - 3*(∑ i ∈ Icc 1 h, a (2*n-i)) -
      a (2*n-h)*(1+4*d*2^h) + 2*d^2*a (2*n-(h-1)) := by
  intro d
  have hh := s.hh
  have hn := s.hn
  have first (k : ℕ) (hk : k ≤ h) : a (n+k) = 1 + d*2^k :=
    early s.hn s.hh _ s.init s.rule k hk
  have last := s.last.1
  have sh := shift_sum (h-1) (fun i => a (2*n+1-i) * a (n+1+i))
  rw [show h-1+1 = h by omega] at sh
  let f (i : ℕ) := 4*(a (2*n-i)*a (n+i))-3*a (2*n-i)
  have t : T h n a = (∑ i ∈ Icc 1 (h-1), f i) + 2*d^2*a (2*n-(h-1)) := by
    rw [T, sh, ← sub_eq_iff_eq_add', ← sum_sub_distrib]
    rw [sum_eq_single_of_mem (h-1) (mem_Icc.mpr ⟨by omega,le_rfl⟩)]
    · unfold f
      rw [show 2*n+1-(h-1+1) = 2*n-(h-1) by omega,
        show n+1+(h-1+1) = 2*n-h by omega, last, first (h-1) (by omega),
        show h+1 = h-1+2 by omega, pow_add]
      unfold d
      ring
    intro i hi ne
    obtain ⟨_,up⟩ := mem_Icc.mp hi
    unfold f
    rw [show 2*n+1-(i+1) = 2*n-i by omega, show n+1+(i+1) = n+(i+2) by omega,
      first i (by omega), first (i+2) (by omega),pow_add]
    ring
  have cut := sum_Icc_succ_top (by omega : 1 ≤ h-1+1) f
  rw [show h-1+1 = h by omega] at cut
  have e : 4*L h n a 0 - 3*(∑ i ∈ Icc 1 h, a (2*n-i)) = ∑ i ∈ Icc 1 h, f i := by
    simp only [L, Nat.zero_add, Nat.sub_zero, mul_sum, ← sum_sub_distrib,f]
  rw [t,e,cut]
  have q : f h = a (2*n-h)*(1+4*d*2^h) := by
    unfold f
    rw [first h le_rfl]
    ring
  rw [q]
  ring

private lemma System.total (s : System h n a) :
    ∑ i ∈ Icc 1 h, a (2*n-i) =
      h + ((h:R)-1)*(2^n-2^(h+1)) + ∑ i ∈ Icc 1 h, C n a ((h:R)-1) i := by
  have hn := s.hn
  have l : (∑ i ∈ Icc 1 h, (2:R)^(n-i)) = ∑ k ∈ Ico (h+1) n, (2:R)^k := by
    apply sum_bij' (fun i _ => n-i) (fun k _ => n-k) <;>
      intro i hi <;> simp only [mem_Icc,mem_Ico] at hi ⊢ <;> first | rfl | omega
  unfold C
  rw [sum_sub_distrib, sum_sub_distrib, ← mul_sum, l, powSum _ _ (by omega)]
  simp only [sum_const, Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul, mul_one]
  ring

private lemma base_calc (y e : R) (hy : 2*y = 1) :
    let d := y-1
    4*(2*(y + d*(2*e^2-2)+y*(d^2*(2*e^2))) -
      3*(y+d*(2*e^2-e*2)) -
      (1+d*(e*2)+2*d^2)*(1+4*d*e) + 2*d^2*(1+d*(e*2^2)+18*d^2)) =
      11-2*e^2 := by
  dsimp
  grind

private def V (d : R) (k : ℕ) : R :=
  -1 - 2^k + ∑ j ∈ Icc 1 (k-1), if _hj : j < k then V d j * A d j k else 0
termination_by k

private lemma V_cut (d : R) (k h : ℕ) (hk : k ∈ Icc 1 h) :
    V d k = -1 - 2^k + ∑ j ∈ Icc 1 h, V d j * B d j k := by
  obtain ⟨hl,hu⟩ := mem_Icc.mp hk
  have t : Icc 1 (k-1) = (Icc 1 h).filter (fun j => j < k) := by
    ext i
    simp only [mem_filter,mem_Icc]
    omega
  rw [V,t,sum_filter]
  congr 1
  apply sum_congr rfl
  intro j _
  by_cases hj : j < k <;> simp [B,hj]

private lemma System.second (s : System h n a) (hm : 2*(h:R) = 1) :
    let d := (h:R)-1
    4*(T h n a - 2*L h n a 0) =
      11-2^n + ∑ k ∈ Icc 1 h, V d k * (((h:R)+1-k)*2^(n-2*k)) := by
  intro d
  have hn := s.hn
  have f : L h n a 0 = h + d*(2^n-2) + h*(d^2*2^n) +
      ∑ k ∈ Icc 1 h, B d 0 k * C n a d k := by
    rw [s.linear 0 (by omega)]
    simp only [Nat.sub_zero, Nat.cast_zero, if_true,mul_zero]
    unfold d
    ring
  have eval := resolve h d (C n a d) (U h n d) (fun k => -1-2^k) (V d)
    (fun j hj => s.eqn j hj) (fun k hk => V_cut d k h hk)
  have comb :
      2*(∑ k ∈ Icc 1 h, B d 0 k * C n a d k) - 3*(∑ k ∈ Icc 1 h, C n a d k) =
      ∑ k ∈ Icc 1 h, V d k * U h n d k := by
    rw [← eval,mul_sum,mul_sum,← sum_sub_distrib]
    apply sum_congr rfl
    intro k hk
    rw [B,if_pos (show 0 < k from (mem_Icc.mp hk).1),A,if_pos (by omega : 2*0 ≤ k),
      show k-2*0 = k by omega]
    have hd : 2*d = -1 := by unfold d; linear_combination hm
    linear_combination 2^k * C n a d k * hd
  have four : 4*(∑ k ∈ Icc 1 h, V d k * U h n d k) =
      ∑ k ∈ Icc 1 h, V d k * (((h:R)+1-k)*2^(n-2*k)) := by
    rw [mul_sum]
    apply sum_congr rfl
    intro k _
    have hd : 2*d = -1 := by unfold d; linear_combination hm
    unfold U
    linear_combination V d k * ((h:R)+1-k) * 2^(n-2*k) * (2*d-1) * hd
  have base := base_calc (h:R) (2^h) hm
  have pw : (2:R)^n = 2*(2^h)^2 := by
    rw [hn,pow_succ, mul_comm 2 h,pow_mul,mul_comm]
  rw [s.tail_sum,f,s.total,s.last.1,s.last.2,← four,← comb]
  rw [pw, pow_succ (2:R) h, pow_add (2:R) h 2]
  unfold d
  linear_combination base

end Second
section Fast
variable {R : Type*} [CommRing R]

private lemma V_eq (d : R) (k : ℕ) (hk : 1 ≤ k) :
    V d k = -1-2^k + ∑ j ∈ Icc 1 (k-1), V d j * A d j k := by
  rw [V]
  congr 1
  apply sum_congr rfl
  intro j hj
  obtain ⟨_,u⟩ := mem_Icc.mp hj
  rw [dif_pos (by omega)]

private def VI (d : R) (k : ℕ) := if k%2 = 0 then d * V d (k/2) else 0

private lemma V_step (d : R) (k : ℕ) (hk : 2 ≤ k) :
    V d (k+1) - 2*V d k = 1 + V d k - ∑ j ∈ Icc 1 (k-1), V d j + VI d (k+1) := by
  have t : ∑ j ∈ Icc 1 (k-1), (V d j * A d j (k+1) - 2*(V d j * A d j k)) =
      ∑ j ∈ Icc 1 (k-1), (-V d j + (if 2*j = k+1 then d*V d j else 0)) := by
    apply sum_congr rfl
    intro i _
    have e := A_step d i k
    by_cases u : 2*i = k+1
    · rw [if_pos u] at e ⊢
      linear_combination V d i * e
    rw [if_neg u] at e ⊢
    linear_combination V d i * e
  have u : (∑ j ∈ Icc 1 (k-1), if 2*j = k+1 then d * V d j else 0) = VI d (k+1) := by
    unfold VI
    split
    · rw [sum_eq_single_of_mem ((k+1)/2) (mem_Icc.mpr ⟨by omega,by omega⟩), if_pos (by omega)]
      intro i _ hi
      exact if_neg (by omega)
    apply sum_eq_zero
    intro i _
    exact if_neg (by omega)
  have edge : A d k (k+1) = 1 := by rw [A, if_neg (by omega), add_zero]
  rw [sum_sub_distrib, ← mul_sum, sum_add_distrib, sum_neg_distrib, u] at t
  have cut := sum_Icc_succ_top (by omega : 1 ≤ k-1+1) (fun i => V d i * A d i (k+1))
  rw [show k-1+1 = k by omega,edge] at cut
  rw [V_eq d (k+1) (by omega),Nat.add_sub_cancel,cut,pow_succ (2:R) k]
  linear_combination t - 2*V_eq d k (by omega)

private lemma V_recur (d : R) (k : ℕ) (hk : 2 ≤ k) :
    V d (k+2) - 4*V d (k+1) + 4*V d k = VI d (k+2) - VI d (k+1) := by
  have t := V_step d (k+1) (by omega)
  have cut := sum_Icc_succ_top (by omega : 1 ≤ k-1+1) (V d)
  rw [show k-1+1 = k by omega] at cut
  rw [Nat.add_sub_cancel,cut] at t
  linear_combination t - V_step d k hk

private lemma V_initial (d : R) (hd : 2*d = -1) :
    V d 1 = -3 ∧ 2*V d 2 = -13 ∧ 2*V d 3 = -31 := by
  have a : V d 1 = -3 := by
    rw [V_eq _ _ (by decide)]
    norm_num
  have b : 2*V d 2 = -13 := by
    rw [V_eq _ _ (by decide)]
    norm_num [a,A]
    linear_combination -3*hd
  refine ⟨a,b,?_⟩
  rw [V_eq _ _ (by decide)]
  rw [show 3-1 = 1+1 by omega, sum_Icc_succ_top (by decide)]
  norm_num [a,A]
  linear_combination b - 6*hd

def P (k : ℕ) : ℤ :=
  if k < 4 then (if k = 1 then -1 else if k = 2 then -3 else -9)
  else 4*P (k-1) - 4*P (k-2) + if k%2=0 then -P (k/2) else P (k/2)
termination_by k

def Q (k : ℕ) : ℤ :=
  if k < 4 then (if k = 1 then -6 else if k = 2 then -26 else -124)
  else 8*Q (k-1) - 16*Q (k-2) +
    2^(k-1-k/2) * (if k%2=0 then -Q (k/2) else Q (k/2))
termination_by k

def testA : ℕ → ℤ
  | 0 => 0
  | i+1 => 4 * testA i - 6 + 2*(1-((i+1:ℕ):ℤ))*P (i+1)

def testD : ℕ → ℤ
  | 0 => 9
  | i+1 => 8 * testD i - 33*2^(i+1) + (3-2*((i+1:ℕ):ℤ))*Q (i+1)

private lemma W_cast (k : ℕ) (hk : 1 ≤ k) : (P k : R) = W (-1:R) k := by
  induction k using Nat.strong_induction_on with
  | h k ih =>
    by_cases small : k < 4
    · obtain ⟨a,b,c⟩ := W_initial (R := R)
      interval_cases k <;> rw [P] <;> norm_num [a,b,c]
    have e := W_recur (-1:R) (k-2) (by omega)
    rw [show k-2+2 = k by omega, show k-2+1 = k-1 by omega] at e
    unfold impulse at e
    rw [P,if_neg small]
    by_cases ev : k%2=0
    · rw [if_pos ev,if_neg (by omega : ¬(k-1)%2=0)] at e
      rw [if_pos ev]
      push_cast
      rw [ih (k-1) (by omega) (by omega), ih (k-2) (by omega) (by omega),
        ih (k/2) (by omega) (by omega)]
      linear_combination -e
    rw [if_neg ev,if_pos (by omega : (k-1)%2=0),show (k-1)/2 = k/2 by omega] at e
    rw [if_neg ev]
    push_cast
    rw [ih (k-1) (by omega) (by omega), ih (k-2) (by omega) (by omega),
      ih (k/2) (by omega) (by omega)]
    linear_combination -e

private lemma V_cast (d : R) (hd : 2*d = -1) (k : ℕ) (hk : 1 ≤ k) :
    (Q k : R) = 2^k * V d k := by
  induction k using Nat.strong_induction_on with
  | h k ih =>
    by_cases small : k < 4
    · obtain ⟨a,b,c⟩ := V_initial d hd
      interval_cases k <;> rw [Q] <;> norm_num [a]
      · linear_combination -2*b
      · linear_combination -4*c
    have e := V_recur d (k-2) (by omega)
    rw [show k-2+2 = k by omega, show k-2+1 = k-1 by omega] at e
    unfold VI at e
    rw [Q,if_neg small]
    have t : (2:R)^k = 2^(k-2)*2^2 := by rw [← pow_add, show k-2+2 = k by omega]
    have u : (2:R)^(k-1) = 2^(k-2)*2 := by rw [← pow_succ, show k-2+1 = k-1 by omega]
    have r : (2:R)^(k-1-k/2) * 2^(k/2) = 2^(k-1) := by
      rw [← pow_add,show k-1-k/2+k/2 = k-1 by omega]
    by_cases ev : k%2=0
    · rw [if_pos ev,if_neg (by omega : ¬(k-1)%2=0)] at e
      rw [if_pos ev]
      push_cast
      rw [ih (k-1) (by omega) (by omega), ih (k-2) (by omega) (by omega),
        ih (k/2) (by omega) (by omega),mul_neg,← mul_assoc _ _ (V d (k/2)),r,t,u]
      linear_combination -(2^(k-2)*2^2)*e - (2^(k-2)*2*V d (k/2))*hd
    rw [if_neg ev,if_pos (by omega : (k-1)%2=0),show (k-1)/2 = k/2 by omega] at e
    rw [if_neg ev]
    push_cast
    rw [ih (k-1) (by omega) (by omega), ih (k-2) (by omega) (by omega),
      ih (k/2) (by omega) (by omega),← mul_assoc _ _ (V d (k/2)),r,t,u]
    linear_combination -(2^(k-2)*2^2)*e + (2^(k-2)*2*V d (k/2))*hd


private def accum (f : ℕ → R) (h : ℕ) :=
  ∑ k ∈ Icc 1 h, f k * 2^(2*h+1-2*k)

private lemma acc_succ (f : ℕ → R) (h : ℕ) :
    accum f (h+1) = 4*accum f h + f (h+1)*2 := by
  unfold accum
  rw [sum_Icc_succ_top (by omega),show 2*(h+1)+1-2*(h+1) = 1 by omega,pow_one,mul_sum]
  congr 1
  apply sum_congr rfl
  intro k hk
  obtain ⟨_,up⟩ := mem_Icc.mp hk
  rw [show 2*(h+1)+1-2*k = (2*h+1-2*k)+2 by omega,pow_add]
  ring

private lemma A_eval (h : ℕ) : (testA h : R) =
    2-2^(2*h+1) + accum (fun k => W (-1:R) k * (1-k)) h := by
  induction h with
  | zero => simp [testA,accum]
  | succ h ih =>
    rw [testA,acc_succ,show 2*(h+1)+1 = 2*h+1+2 by omega, pow_add]
    push_cast
    rw [ih,W_cast (h+1) (by omega)]
    ring

private lemma D_eval (y : R) (hy : 2*y=1) (h : ℕ) : (testD h : R) =
    2^h*(11-2^(2*h+1) + accum (fun k => V (y-1) k * (y+1-k)) h) := by
  induction h with
  | zero => norm_num [testD,accum]
  | succ h ih =>
    have hd : 2*(y-1) = -1 := by linear_combination hy
    rw [testD,acc_succ,show 2*(h+1)+1 = 2*h+1+2 by omega, pow_add]
    push_cast
    rw [ih,V_cast (y-1) hd (h+1) (by omega),pow_succ (2:R) h]
    linear_combination -(2^h * 2 * V (y-1) (h+1))*hy

end Fast

private lemma exact_first {h n : ℕ} {a : ℕ → ZMod h} (s : System h n a) :
    (testA h : ZMod h) = L h n a 0 := by
  rw [A_eval, first_mod s dvd_rfl,← s.hn]
  simp only [accum,← s.hn,mul_assoc]

private lemma exact_second {h n m : ℕ} {a : ℕ → ZMod m} (s : System h n a)
    (hm : 2*(h:ZMod m) = 1) :
    (testD h : ZMod m) = 2^h*(4*(T h n a-2*L h n a 0)) := by
  rw [D_eval _ hm,s.second hm]
  simp only [accum,← s.hn,mul_assoc]

theorem tests {h n : ℕ} (hn : n = 2*h+1) (hh : 4 ≤ h)
    (b : ℕ → ℤ) (hi : ∀ i < n, b i = 1)
    (hr : ∀ i, n ≤ i → i < 2*n → b i =
      ∑ j ∈ Icc 1 h, b (i-j) * b (i-n+j)) :
    let F := ∑ j ∈ Icc 1 h, b (2*n-j) * b (n+j)
    let G := ∑ j ∈ Icc 2 h, b (2*n+1-j) * b (n+1+j)
    ((h:ℤ) ∣ F ∧ (2*(h:ℤ)-1) ∣ G-2*F) ↔
      ((h:ℤ) ∣ testA h ∧ (2*(h:ℤ)-1) ∣ testD h) := by
  intro F G
  let m := 2*h-1
  have cm : (m:ℤ) = 2*(h:ℤ)-1 := by unfold m; omega
  have hm : 2*(h:ZMod m) = 1 := by
    have z := (ZMod.natCast_eq_zero_iff m m).mpr dvd_rfl
    have t : ((m+1:ℕ):ZMod m) = ((2*h:ℕ):ZMod m) := by
      rw [show m+1=2*h by unfold m; omega]
    push_cast at t
    rw [z,zero_add] at t
    exact t.symm
  have e : (testA h : ZMod h) = (F : ZMod h) := by
    rw [exact_first (cast_system hn hh b hi hr h)]
    simp only [L,Nat.zero_add,Nat.sub_zero,F,Int.cast_sum,Int.cast_mul]
  have f : (testD h : ZMod m) = 2^h * (4*(((G-2*F:ℤ):ZMod m))) := by
    rw [exact_second (cast_system hn hh b hi hr m) hm]
    simp only [L,T,Nat.zero_add,Nat.sub_zero,F,G,Int.cast_sum,Int.cast_mul,Int.cast_sub,
      Int.cast_ofNat]
  have nz (v : ZMod m) : 2^h*(4*v)=0 ↔ v=0 := by
    constructor
    · intro u
      have mul : (h:ZMod m)^h * 2^h = 1 := by rw [← mul_pow,mul_comm,hm,one_pow]
      have l := congrArg (fun x : ZMod m => (h:ZMod m)^h*x) u
      rw [← mul_assoc,mul,mul_zero,one_mul] at l
      have p : (h:ZMod m)^2 * 4 = 1 := by
        linear_combination (2*(h:ZMod m)+1)*hm
      linear_combination (h:ZMod m)^2*l - v*p
    · intro u
      rw [u,mul_zero,mul_zero]
  rw [← cm, ← ZMod.intCast_zmod_eq_zero_iff_dvd F h,
    ← ZMod.intCast_zmod_eq_zero_iff_dvd (testA h) h, ← ZMod.intCast_zmod_eq_zero_iff_dvd _ m,
    ← ZMod.intCast_zmod_eq_zero_iff_dvd _ m, e,f,nz]


def cached (f : (ℕ → ℤ) → ℕ → ℤ) : ℕ → ℕ → ℤ
  | 0 => fun _ => 0
  | k+1 => fun i => if i = k+1 then f (cached f k) (k+1) else cached f k i

def nextP (v : ℕ → ℤ) (k : ℕ) : ℤ :=
  if k < 4 then (if k = 1 then -1 else if k = 2 then -3 else -9)
  else 4*v (k-1) - 4*v (k-2) + if k%2=0 then -v (k/2) else v (k/2)

def nextQ (v : ℕ → ℤ) (k : ℕ) : ℤ :=
  if k < 4 then (if k = 1 then -6 else if k = 2 then -26 else -124)
  else 8*v (k-1) - 16*v (k-2) +
    2^(k-1-k/2) * (if k%2=0 then -v (k/2) else v (k/2))

def ca : ℕ → ℤ
  | 0 => 0
  | i+1 => 4 * ca i - 6 + 2*(1-((i+1:ℕ):ℤ))*cached nextP (i+1) (i+1)

def cdv : ℕ → ℤ
  | 0 => 9
  | i+1 => 8 * cdv i - 33*2^(i+1) + (3-2*((i+1:ℕ):ℤ))*cached nextQ (i+1) (i+1)

def clearTo : ℕ → Bool
  | 0 => true
  | h+1 => clearTo h && (decide (h+1 < 4) ||
      decide (ca (h+1) % ((h+1:ℕ):ℤ) ≠ 0) ||
      decide (cdv (h+1) % (2*((h+1:ℕ):ℤ)-1) ≠ 0))


private lemma cp (n k : ℕ) (hk : 1 ≤ k) (kn : k ≤ n) : cached nextP n k = P k := by
  induction n generalizing k with
  | zero => omega
  | succ n ih =>
    rw [cached]
    split
    · subst k
      rw [P,nextP]
      split
      · rfl
      rw [ih _ (by omega) (by omega), ih _ (by omega) (by omega), ih _ (by omega) (by omega)]
    exact ih k hk (by omega)

private lemma cq (n k : ℕ) (hk : 1 ≤ k) (kn : k ≤ n) : cached nextQ n k = Q k := by
  induction n generalizing k with
  | zero => omega
  | succ n ih =>
    rw [cached]
    split
    · subst k
      rw [Q,nextQ]
      split
      · rfl
      rw [ih _ (by omega) (by omega), ih _ (by omega) (by omega), ih _ (by omega) (by omega)]
    exact ih k hk (by omega)

private lemma ca_correct (h : ℕ) : ca h = testA h := by
  induction h with
  | zero => rfl
  | succ h ih => rw [ca, testA, ih, cp _ _ (by omega) le_rfl]

private lemma cd_correct (h : ℕ) : cdv h = testD h := by
  induction h with
  | zero => rfl
  | succ h ih => rw [cdv, testD, ih, cq _ _ (by omega) le_rfl]

theorem checked {n h : ℕ} (e : clearTo n = true) (lo : 4 ≤ h) (hi : h ≤ n) :
    ¬ ((h:ℤ) ∣ testA h ∧ (2*(h:ℤ)-1) ∣ testD h) := by
  induction n with
  | zero => omega
  | succ n ih =>
    rw [clearTo, Bool.and_eq_true] at e
    rcases eq_or_lt_of_le hi with u | u
    · subst h
      have t := e.2
      simp only [Bool.or_eq_true, decide_eq_true_eq, ca_correct, cd_correct] at t
      rintro ⟨a,b⟩
      rw [Int.emod_eq_zero_of_dvd a,Int.emod_eq_zero_of_dvd b] at t
      omega
    exact ih e.1 (by omega)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
theorem finite_part : clearTo 256 = true := by decide +kernel
end OddSomos
