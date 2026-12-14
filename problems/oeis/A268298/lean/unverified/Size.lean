import Mathlib
open Finset
namespace A268298

lemma choose_step {k n : ℕ} (_hk : k ≤ n) :
    (n+1).choose k * (n+1-k) = n.choose k * (n+1) :=
  (Nat.choose_mul_succ_eq n k).symm

lemma triple_step {k n : ℕ} (hk : k ≤ n) :
    (n+3).choose k * ((n+1-k)*(n+2-k)*(n+3-k)) =
    n.choose k * ((n+1)*(n+2)*(n+3)) := by
  rw [mul_comm ((n+1-k)*(n+2-k)),← mul_assoc,choose_step (show k ≤ n+2 by omega)]
  rw [mul_comm (n+1-k),mul_right_comm,← mul_assoc,choose_step (show k ≤ n+1 by omega)]
  calc
    _ = ((n+1).choose k * (n+1-k)) * ((n+1+1)*(n+2+1)) := by ac_rfl
    _ = _ := by rw [choose_step hk]; simp only [show n+1+1=n+2 by omega,show n+2+1=n+3 by omega]; ring

lemma step_comparison {p q : ℕ} (hp : 5 ≤ p) (hq : 3*p ≤ q) :
    ((3*q+1)*(3*q+2)*(3*q+3))*(q+1-(3*p-1)) ≤
      (q+1)*((3*q+1-(p-1))*(3*q+2-(p-1))*(3*q+3-(p-1))) := by
  obtain ⟨u,hu⟩ := Nat.exists_eq_add_of_le hp
  obtain ⟨v,hv⟩ := Nat.exists_eq_add_of_le hq
  rw [show q+1-(3*p-1)=v+2 by omega,
      show 3*q+1-(p-1)=8*p+3*v+2 by omega,
      show 3*q+2-(p-1)=8*p+3*v+3 by omega,
      show 3*q+3-(p-1)=8*p+3*v+4 by omega,hv,hu]
  rw [← Nat.cast_le (α := ℤ), ← sub_nonneg]
  push_cast
  ring_nf
  positivity

def A (p q : ℕ) := (3*q).choose (p-1)
def B' (p q : ℕ) := q.choose (3*p-1)

lemma ratio_step {p q : ℕ} (hp : 5 ≤ p) (hq : 3*p ≤ q) :
    A p (q+1) * B' p q ≤ A p q * B' p (q+1) := by
  let U := (3*q+1-(p-1))*(3*q+2-(p-1))*(3*q+3-(p-1))
  let V := q+1-(3*p-1)
  let X := (3*q+1)*(3*q+2)*(3*q+3)
  have hu : 0 < U := by
    unfold U
    exact Nat.mul_pos (Nat.mul_pos (by omega) (by omega)) (by omega)
  have hv : 0 < V := by unfold V; omega
  have hA : A p (q+1)*U = A p q*X := by
    unfold A
    rw [mul_add 3 q 1, mul_one]
    exact triple_step (by omega)
  have hB : B' p (q+1)*V = B' p q*(q+1) := choose_step (by omega)
  apply (Nat.mul_le_mul_right_iff (Nat.mul_pos hu hv)).mp
  calc
    _ = A p (q+1)*U * (B' p q*V) := by ac_rfl
    _ = A p q*B' p q * (X*V) := by rw [hA]; ac_rfl
    _ ≤ A p q*B' p q * ((q+1)*U) := Nat.mul_le_mul_left _ (step_comparison hp hq)
    _ = A p q * U * (B' p (q+1) * V) := by rw [hB]; ac_rfl
    _ = _ := by ac_rfl

lemma ratio_mono {p q r : ℕ} (hp : 5 ≤ p) (hq : 3*p ≤ q) (hr : q ≤ r) :
    A p r * B' p q ≤ A p q * B' p r := by
  induction r, hr using Nat.le_induction with
  | base => exact le_rfl
  | succ r hr ih =>
    have h0 : 0 < B' p r := Nat.choose_pos (by omega)
    apply (Nat.mul_le_mul_right_iff h0).mp
    calc
      _ = A p (r+1) * B' p r * B' p q := by ac_rfl
      _ ≤ A p r * B' p (r+1) * B' p q :=
        Nat.mul_le_mul_right _ (ratio_step hp (by omega))
      _ = A p r * B' p q * B' p (r+1) := by ac_rfl
      _ ≤ A p q * B' p r * B' p (r+1) := Nat.mul_le_mul_right _ ih
      _ = _ := by ac_rfl

lemma quartic {p q : ℕ} (hp : 5 ≤ p) (hq : p ≤ q) : q^4 < A p q := by
  have h : (3*q).choose 4 ≤ A p q := by
    suffices ∀ i, 4 ≤ i → i ≤ p-1 → (3*q).choose 4 ≤ (3*q).choose i from
      this (p-1) (by omega) le_rfl
    intro i hi
    induction i, hi using Nat.le_induction with
    | base => exact fun _ => le_rfl
    | succ i h ih =>
      intro h'
      exact (ih (by omega)).trans (Nat.choose_le_succ_of_lt_half_left (by omega))
  apply lt_of_lt_of_le _ h
  have hh := Nat.descFactorial_eq_factorial_mul_choose (3*q) 4
  simp only [Nat.descFactorial_succ, Nat.descFactorial_zero] at hh
  rw [show Nat.factorial 4 = 24 by decide] at hh
  have h2 : (2*q)^2 * (3*q-1) * (3*q) ≤ 24*((3*q).choose 4) := by
    rw [← hh, sq]
    simp only [mul_one, Nat.sub_zero]
    rw [mul_assoc (2*q*_),mul_assoc]
    gcongr <;> omega
  have hq0 : 0 < q := by omega
  nlinarith [show 0 < q^3 by positivity, Nat.mul_le_mul_left (q^3) (by omega : 2*q+1 ≤ 3*q-1)]
def wt (n a b i : ℕ) : ℕ := n.choose i * a^i * b^(n-i)

lemma wt_succ {n i : ℕ} (a b : ℕ) (h : i < n) :
    wt n a b (i+1) * ((i+1)*b) = wt n a b i * ((n-i)*a) := by
  unfold wt
  rw [pow_succ a]
  have he : b^(n-i) = b^(n-(i+1))*b := by rw [← pow_succ,show n-(i+1)+1=n-i by omega]
  rw [he]
  calc
    _ = n.choose (i+1)*(i+1) * (a^i * a * b^(n-(i+1)) * b) := by ring
    _ = _ := by rw [Nat.choose_succ_right_eq]; ring

lemma wt_peak {n k a b : ℕ} (_ha : 0 < a) (hb : 0 < b) (hk : k ≤ n)
    (hl : k*b ≤ (n-k+1)*a) (hu : (n-k)*a ≤ (k+1)*b)
    (i : ℕ) (hi : i ≤ n) : wt n a b i ≤ wt n a b k := by
  rcases le_total i k with h | h
  · clear hi
    induction h using Nat.decreasingInduction with
    | self => exact le_rfl
    | of_succ i h ih =>
      apply le_trans _ ih
      apply (Nat.mul_le_mul_right_iff (Nat.mul_pos (Nat.succ_pos i) hb)).mp
      rw [wt_succ _ _ (by omega)]
      exact Nat.mul_le_mul_left _ ((Nat.mul_le_mul_right _ h).trans
        (hl.trans (Nat.mul_le_mul_right _ (by omega))))
  · induction i, h using Nat.le_induction with
    | base => exact le_rfl
    | succ i h ih =>
      apply le_trans _ (ih (by omega))
      apply (Nat.mul_le_mul_right_iff (Nat.mul_pos (Nat.succ_pos i) hb)).mp
      rw [wt_succ _ _ hi]
      exact Nat.mul_le_mul_left _ ((Nat.mul_le_mul_right _ (by omega : n-i ≤ n-k)).trans
        (hu.trans (Nat.mul_le_mul_right _ (by omega))))

lemma wt_sum (n a b : ℕ) : (∑ i ∈ range (n+1), wt n a b i) = (a+b)^n := by
  rw [add_pow]
  exact sum_congr rfl fun i _ => by unfold wt; rw [Nat.cast_id]; ring

lemma wt_upper {n k : ℕ} (a b : ℕ) (hk : k ≤ n) :
    n.choose k * a^k * b^(n-k) ≤ (a+b)^n := by
  rw [← wt_sum]
  exact single_le_sum (f := wt n a b) (fun _ _ => Nat.zero_le _)
    (show k ∈ range (n+1) from mem_range.mpr (by omega))

lemma wt_lower {n k a b : ℕ} (ha : 0 < a) (hb : 0 < b) (hk : k ≤ n)
    (hl : k*b ≤ (n-k+1)*a) (hu : (n-k)*a ≤ (k+1)*b) :
    (a+b)^n ≤ (n+1) * (n.choose k * a^k * b^(n-k)) := by
  rw [← wt_sum]
  calc
    _ ≤ ∑ _ ∈ range (n+1), wt n a b k := by
      exact sum_le_sum fun i hi => wt_peak ha hb hk hl hu i (Nat.le_of_lt_succ (mem_range.mp hi))
    _ = _ := by rw [sum_const,card_range,smul_eq_mul]; rfl

lemma weight_upper {n p k d a b c : ℕ} (hd : 0 < d) (ha : 0 < a) (hb : 0 < b)
    (he : k*d = a*p) (hk : k ≤ n) (hn : n*d ≤ (a+b)*p)
    (hh : (a+b)^(a+b) ≤ c^d * (a^a*b^b)) : n.choose k ≤ c^p := by
  have ht := Nat.pow_le_pow_left (wt_upper a b hk) d
  rw [mul_pow, mul_pow, ← pow_mul a, ← pow_mul b, ← pow_mul (a+b), he] at ht
  let r := (a+b)*p - n*d
  have hr : n*d+r = (a+b)*p := by unfold r; omega
  have hr' : (n-k)*d+r=b*p := by rw [Nat.sub_mul, he]; rw [add_mul] at hr; have := Nat.mul_le_mul_right d hk; omega
  have hi := Nat.mul_le_mul ht (Nat.pow_le_pow_left (show b ≤ a+b by omega) r)
  rw [mul_assoc (_ * _) (b^_), ← pow_add, hr', ← pow_add, hr] at hi
  have hu := Nat.pow_le_pow_left hh p
  rw [← pow_mul (a+b),mul_pow, mul_pow, ← pow_mul a, ← pow_mul b, ← pow_mul c, mul_comm d p,
    pow_mul c] at hu
  have hf := hi.trans hu
  rw [mul_assoc] at hf
  exact (Nat.pow_le_pow_iff_left hd.ne').mp ((Nat.mul_le_mul_right_iff (by positivity : 0 < a^(a*p)*b^(b*p))).mp hf)

lemma weight_lower {n p k d a b c : ℕ} (hd : 0 < d) (ha : 0 < a) (hb : 0 < b)
    (he : k*d = a*p) (hk : k ≤ n) (hn : (a+b)*p ≤ n*d) (hn' : n*d ≤ (a+b)*p+d)
    (hl : k*b ≤ (n-k+1)*a) (hu : (n-k)*a ≤ (k+1)*b)
    (hh : c^d * (a^a*b^b) ≤ (a+b)^(a+b)) : c^p ≤ (n+1)*n.choose k*b := by
  have ht := Nat.pow_le_pow_left (wt_lower ha hb hk hl hu) d
  rw [mul_pow, mul_pow, mul_pow, ← pow_mul a, ← pow_mul b, ← pow_mul (a+b), he] at ht
  have hv := Nat.pow_le_pow_left hh p
  rw [← pow_mul (a+b),mul_pow, mul_pow, ← pow_mul a, ← pow_mul b, ← pow_mul c, mul_comm d p,
    pow_mul c] at hv
  have hi := (hv.trans (Nat.pow_le_pow_right (by omega) hn)).trans ht
  have hs : (n-k)*d ≤ b*p+d := by rw [Nat.sub_mul, he]; rw [add_mul] at hn'; omega
  have h : (c^p)^d ≤ ((n+1)*n.choose k*b)^d := by
    apply (Nat.mul_le_mul_right_iff (by positivity : 0 < a^(a*p)*b^(b*p))).mp
    apply hi.trans
    calc
      _ ≤ (n+1)^d * ((n.choose k^d * a^(a*p)) * b^(b*p+d)) :=
        Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hb hs))
      _ = _ := by rw [pow_add, mul_pow, mul_pow]; ring
  exact (Nat.pow_le_pow_iff_left hd.ne').mp h

lemma shift_choose {k n : ℕ} (hk : 0 < k) (h : k ≤ n) :
    n.choose k * k = n.choose (k-1) * (n-k+1) := by
  · simpa [Nat.sub_add_cancel hk, show n-(k-1) = n-k+1 by omega]
      using Nat.choose_succ_right_eq n (k-1)

lemma choose_prev_upper {k n c : ℕ} (hk : 0 < k) (hk' : k ≤ n) (h : k ≤ c*(n-k+1)) :
    n.choose (k-1) ≤ c*n.choose k := by
  apply (Nat.mul_le_mul_right_iff hk).mp
  calc
    _ ≤ n.choose (k-1) * (c*(n-k+1)) := Nat.mul_le_mul_left _ h
    _ = _ := by rw [mul_left_comm, ← shift_choose hk hk', mul_assoc]

lemma choose_prev_lower {k n c : ℕ} (hk : 0 < k) (hk' : k ≤ n) (h : n-k+1 ≤ c*k) :
    n.choose k ≤ c*n.choose (k-1) := by
  apply (Nat.mul_le_mul_right_iff hk).mp
  rw [shift_choose hk hk',mul_assoc,mul_left_comm]
  exact Nat.mul_le_mul_left _ h

lemma exp_poly {a b c k r n : ℕ} (hr : 0 < r) (hb : 0 < b) (hn : r ≤ n)
    (h0 : c*(k*r+1)*a^r < b^r) (hs : (r+1)*a ≤ r*b) :
    c*(k*n+1)*a^n < b^n := by
  induction n, hn using Nat.le_induction with
  | base => exact h0
  | succ n hn ih =>
    have hba : a ≤ b := by nlinarith
    have h : (k*(n+1)+1)*a ≤ (k*n+1)*b := by
      have hl : (n+1)*a ≤ n*b := by nlinarith
      nlinarith [Nat.mul_le_mul_left k hl]
    rw [pow_succ,pow_succ]
    refine lt_of_le_of_lt ?_ (Nat.mul_lt_mul_of_pos_right ih hb)
    convert! Nat.mul_le_mul_left (c*a^n) h using 1 <;> ring

lemma far_size {p : ℕ} (hp : 5 ≤ p) :
    A p (9*p) < B' p (9*p) := by
  have hA : A p (9*p) ≤ 73^p := by
    have h := choose_prev_upper (n := 3*(9*p)) (c := 1) (by omega : 0 < p) (by omega) (by omega)
    rw [one_mul] at h
    exact h.trans (weight_upper (d := 1) (a := 1) (b := 26) (p := p)
      (by decide) (by decide) (by decide) (by omega) (by omega) (by omega) (by decide))
  have hB : 300^p ≤ 18*(9*p+1)*B' p (9*p) := by
    have h := weight_lower (n := 9*p) (k := 3*p) (p := p) (c := 300)
      (d := 1) (a := 3) (b := 6) (by decide) (by decide) (by decide) (by omega)
      (by omega) (by omega) (by omega) (by omega) (by omega) (by decide)
    have he := choose_prev_lower (n := 9*p) (c := 3) (by omega : 0 < 3*p) (by omega) (by omega)
    apply h.trans
    unfold B'
    convert! Nat.mul_le_mul_right 6 (Nat.mul_le_mul_left (9*p+1) he) using 1
    ring
  have hg := exp_poly (a := 73) (b := 300) (c := 18) (k := 9)
    (by decide) (by decide) hp (by decide) (by decide)
  exact lt_of_le_of_lt hA (lt_of_mul_lt_mul_left (hg.trans_le hB) (Nat.zero_le _))

lemma upper_size {p q : ℕ} (hp : 640 ≤ p) (hl : 28*p ≤ 5*q) (hu : 5*q < 28*p+5) :
    A p q < B' p q := by
  have hA : A p q ≤ 45^p := by
    have h := choose_prev_upper (n := 3*q) (c := 1) (by omega : 0 < p)
      (by omega) (by omega)
    rw [one_mul] at h
    exact h.trans (weight_upper (d := 1) (a := 1) (b := 16) (p := p)
      (by decide) (by decide) (by decide) (by omega) (by omega) (by omega) (by decide))
  have hB : 47^p ≤ 13*(6*p+1)*B' p q := by
    have h := weight_lower (n := q) (k := 3*p) (p := p) (c := 47)
      (d := 5) (a := 15) (b := 13) (by decide) (by decide) (by decide) (by omega)
      (by omega) (by omega) (by omega) (by omega) (by omega) (by decide)
    have he := choose_prev_lower (n := q) (c := 1) (by omega : 0 < 3*p) (by omega) (by omega)
    rw [one_mul] at he
    apply h.trans
    unfold B'
    convert! Nat.mul_le_mul_right 13 (Nat.mul_le_mul (by omega : q+1 ≤ 6*p+1) he) using 1
    ring
  have hg := exp_poly (a := 45) (b := 47) (c := 13) (k := 6)
    (by decide) (by decide) hp (by decide +kernel) (by decide)
  exact lt_of_le_of_lt hA (lt_of_mul_lt_mul_left (hg.trans_le hB) (Nat.zero_le _))

lemma lower_size {p q : ℕ} (hp : 640 ≤ p) (hl : 107*p < 20*q+20) (hu : 20*q ≤ 107*p) :
    2*B' p q < A p q := by
  have hB : B' p q ≤ 2*40^p := by
    have h := choose_prev_upper (n := q) (c := 2) (by omega : 0 < 3*p)
      (by omega) (by omega)
    apply h.trans
    exact Nat.mul_le_mul_left _ (weight_upper (d := 20) (a := 60) (b := 47) (p := p)
      (by decide) (by decide) (by decide) (by omega) (by omega) (by omega) (by decide +kernel))
  have hA : 42^p ≤ 240*(16*p+1)*A p q := by
    have h := weight_lower (n := 16*p) (k := p) (p := p) (c := 42)
      (d := 1) (a := 1) (b := 15) (by decide) (by decide) (by decide) (by omega)
      (by omega) (by omega) (by omega) (by omega) (by omega) (by decide)
    have he := choose_prev_lower (n := 16*p) (c := 16) (by omega : 0 < p) (by omega) (by omega)
    have h1 := he.trans (Nat.mul_le_mul_left 16 (Nat.choose_le_choose (p-1)
      (by omega : 16*p ≤ 3*q)))
    apply h.trans
    unfold A
    convert! Nat.mul_le_mul_right 15 (Nat.mul_le_mul_left (16*p+1) h1) using 1
    ring
  have hg := exp_poly (a := 40) (b := 42) (c := 960) (k := 16)
    (by decide) (by decide) hp (by decide +kernel) (by decide)
  apply lt_of_mul_lt_mul_left _ (Nat.zero_le (240*(16*p+1)))
  refine lt_of_le_of_lt ?_ (hg.trans_le hA)
  convert! Nat.mul_le_mul_left (480*(16*p+1)) hB using 1 <;> ring
