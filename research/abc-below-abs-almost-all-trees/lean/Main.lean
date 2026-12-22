import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr

set_option maxHeartbeats 180000
set_option maxRecDepth 1800
namespace FreeTreeSign

def D : ℕ := 10000000
def r (k i : ℕ) : ℕ :=
  let row : List ℕ := match k with
  | 1 => [0, 3383200, 3383200, 1913617, 831387, 315993, 112461, 38838, 13243, 4420, 1427]
  | 2 => [0, 1144604, 150226, 17457, 2001, 180, 15, 1]
  | 3 => [0, 387242, 15624, 605, 15]
  | 4 => [0, 131011, 1739, 11]
  | 5 => [0, 44323, 197]
  | 6 => [0, 14995, 22]
  | 7 => [0, 5073, 2]
  | _ => []
  row.getD i 0

def p (k : ℕ) : ℕ :=
  [0, 10000000, 1312473, 403489, 132774, 44522, 15018, 5075].getD k 0

def rad (a b : ℕ) := Nat.sqrt (a * D^2 / b)
def w (i j : ℕ) := D + rad (i+j-2) (i+j) - (rad (i+j-2) (i*j) + 1)
def sum1 (f : ℕ → ℕ) : ℕ → ℕ
  | 0 => 0
  | n+1 => sum1 f n + f (n+1)

def all1 (f : ℕ → Bool) : ℕ → Bool
  | 0 => true
  | n+1 => all1 f n && f (n+1)

def okR (k a : ℕ) :=
  decide (a * r k (a+1) * D ≤ sum1 (fun h => r k (a+1-h) * p (k*h)) a)

def okP (k : ℕ) :=
  let t := 33832^k
  let b := 100000^k
  decide (r k 1 * b ≤ D * t) &&
  (k == 1 || decide (p k * b^4 ≤ D * (t*b^3 + t^2*b^2 + 2*t^3*b + 4*t^4)))

def cost (a j : ℕ) :=
  w (a+1) j * sum1 (fun h => r 1 (a+1-h) * r h j) a

def H := sum1 (fun a => sum1 (cost a) 10) 9

theorem testP : all1 okP 7 = true := by decide +kernel
theorem testR : all1 (fun k => all1 (okR k) 9) 7 = true := by decide +kernel
theorem testH : 1218 * D^3 < 1000 * H := by decide +kernel

theorem testW : all1 (fun a => all1 (fun j =>
  decide (w (a+1) j + (rad (a+1+j-2) ((a+1)*j) + 1)
    ≤ D + rad (a+1+j-2) (a+1+j))) 10) 9 = true := by decide +kernel

theorem takeAll {f : ℕ → Bool} {n i : ℕ} (h : all1 f n = true)
    (hi : 1 ≤ i) (hin : i ≤ n) : f i = true := by
  induction n with
  | zero => omega
  | succ n ih =>
    rw [all1, Bool.and_eq_true] at h
    by_cases e : i = n+1
    · exact e.symm ▸ h.2
    · exact ih h.1 (by omega)

def total (f : ℕ → ℝ) : ℕ → ℝ
  | 0 => 0
  | n+1 => total f n + f (n+1)

theorem compare_sum {n : ℕ} {f : ℕ → ℕ} {g : ℕ → ℝ} {b : ℝ}
    (h : ∀ i, 1 ≤ i → i ≤ n → (f i : ℝ) ≤ b * g i) :
    ((sum1 f n : ℕ) : ℝ) ≤ b * total g n := by
  induction n with
  | zero => simp [sum1,total]
  | succ n ih =>
    rw [sum1,total,Nat.cast_add,mul_add]
    exact add_le_add (ih (fun i a c => h i a (by omega))) (h _ (by omega) (by omega))

theorem posD : (0:ℝ) < D := by norm_num [D]

noncomputable section
def root (a b : ℕ) : ℝ := Real.sqrt ((a : ℝ) / b)
def score (i j : ℕ) : ℝ := root (i+j-2) (i*j) - root (i+j-2) (i+j)

theorem radineq (a b : ℕ) (hb : 0 < b) :
    (rad a b : ℝ) ≤ D * root a b ∧ D * root a b ≤ (rad a b : ℝ) + 1 := by
  have hp := posD
  have hb' : (0:ℝ) < b := by exact_mod_cast hb
  have lo : rad a b ^ 2 * b ≤ a * D^2 :=
    le_trans (Nat.mul_le_mul_right b (by rw [pow_two]; exact Nat.sqrt_le _))
      (Nat.div_mul_le_self _ _)
  have hi : a * D^2 ≤ (rad a b + 1)^2 * b := by
    apply le_of_lt
    apply Nat.lt_mul_of_div_lt _ hb
    rw [pow_two (rad a b + 1)]
    exact Nat.lt_succ_sqrt _
  have lo' : (rad a b : ℝ)^2 * b ≤ (a : ℝ) * D^2 := by exact_mod_cast lo
  have hi' : (a : ℝ) * D^2 ≤ ((rad a b : ℝ)+1)^2 * b := by exact_mod_cast hi
  unfold root
  constructor
  · rw [← div_le_iff₀' hp]
    apply Real.le_sqrt_of_sq_le
    rw [div_pow]
    rw [div_le_div_iff₀ (by positivity) hb']
    exact lo'
  · rw [← le_div_iff₀' hp, Real.sqrt_le_left (by positivity), div_pow]
    rw [div_le_div_iff₀ hb' (by positivity)]
    exact hi'

theorem wbound {a j : ℕ} (ha : 1 ≤ a) (ha' : a ≤ 9) (hj : 1 ≤ j) (hj' : j ≤ 10) :
    (w (a+1) j : ℝ) ≤ D * (1 - score (a+1) j) := by
  have ht0 := takeAll testW ha ha'
  have ht1 := takeAll (n := 10) ht0 hj hj'
  simp only [decide_eq_true_eq] at ht1
  have hu : (w (a+1) j : ℝ) + (rad (a+1+j-2) ((a+1)*j) + (1:ℝ)) ≤
      (D:ℝ) + rad (a+1+j-2) (a+1+j) := by exact_mod_cast ht1
  unfold score
  linarith only [hu,(radineq (a+1+j-2) ((a+1)*j) (by positivity)).2,
    (radineq (a+1+j-2) (a+1+j) (by omega)).1]

def x0 : ℝ := 33832 / 100000
def poly (t : ℝ) := t+t^2+2*t^3+4*t^4

theorem pbound {k : ℕ} (hk : 1 ≤ k) (hk' : k ≤ 7) :
    (r k 1 : ℝ) ≤ D * x0^k ∧ (k = 1 ∨ (p k : ℝ) ≤ D * poly (x0^k)) := by
  have ht := takeAll testP hk hk'
  simp only [okP,Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq] at ht
  let t : ℝ := 33832^k
  let b : ℝ := 100000^k
  have hb : 0 < b := by unfold b; positivity
  have hx : x0^k = t/b := by unfold x0 t b; rw [div_pow]
  rw [hx]
  constructor
  · rw [← mul_div_assoc, le_div_iff₀ hb]
    unfold t b
    exact_mod_cast ht.1
  · rcases ht.2 with e|h
    · exact Or.inl e
    right
    have h' : (p k : ℝ) * b^4 ≤ (D : ℝ) * (t*b^3+t^2*b^2+2*t^3*b+4*t^4) := by
      unfold t b
      exact_mod_cast h
    apply le_of_mul_le_mul_right _ (show 0 < b^4 by positivity)
    unfold poly
    refine h'.trans_eq ?_
    field_simp

structure Critical (R : ℕ → ℕ → ℝ) (P : ℕ → ℝ) : Prop where
  nonneg : ∀ k i, 1 ≤ k → 1 ≤ i → 0 ≤ R k i
  pnonneg : ∀ k, 1 ≤ k → 0 ≤ P k
  first : ∀ k, 1 ≤ k → x0^k ≤ R k 1
  base : P 1 = 1
  init : ∀ k, 2 ≤ k → poly (x0^k) ≤ P k
  recur : ∀ k a : ℕ, 1 ≤ k → 1 ≤ a →
    (a:ℝ) * R k (a+1) = total (fun h => R k (a+1-h) * P (k*h)) a

variable {R : ℕ → ℕ → ℝ} {P : ℕ → ℝ}

theorem outside {k : ℕ} (hk : 7 < k) : p k = 0 ∧ ∀ i, r k i = 0 := by
  obtain ⟨v, rfl⟩ := Nat.exists_eq_add_of_le (show 8 ≤ k from hk)
  rw [Nat.add_comm]
  constructor
  · rfl
  · intro i
    simp [r,List.getD]

theorem P_lower (c : Critical R P) {k : ℕ} (hk : 1 ≤ k) : (p k : ℝ) ≤ D * P k := by
  by_cases e : k ≤ 7
  · rcases (pbound hk e).2 with h|h
    · rw [h, c.base, mul_one]
      exact le_rfl
    · by_cases u : k = 1
      · rw [u, c.base, mul_one]
        exact le_rfl
      exact h.trans (mul_le_mul_of_nonneg_left (c.init k (by omega)) posD.le)
  rw [(outside (by omega : 7 < k)).1,Nat.cast_zero]
  exact mul_nonneg posD.le (c.pnonneg k hk)

theorem R_lower (c : Critical R P) (k : ℕ) (hk : 1 ≤ k) (i : ℕ)
    (hi : 1 ≤ i) (hi' : i ≤ 10) : (r k i : ℝ) ≤ D * R k i := by
  by_cases e : k ≤ 7
  · induction i using Nat.strong_induction_on with
    | h i ih =>
      match i with
      | 0 => omega
      | 1 => exact (pbound hk e).1.trans (mul_le_mul_of_nonneg_left (c.first k hk) posD.le)
      | a+2 =>
        have ht := takeAll testR hk e
        have ht' := takeAll (n := 9) ht (i := a+1) (by omega) (by omega)
        simp only [okR,decide_eq_true_eq] at ht'
        have hl : ((a+1 : ℕ) : ℝ) * r k (a+2) * D ≤
            ((sum1 (fun h => r k (a+2-h) * p (k*h)) (a+1)) : ℝ) := by exact_mod_cast ht'
        have hsum : ((sum1 (fun h => r k (a+2-h) * p (k*h)) (a+1)) : ℝ) ≤
            (D:ℝ)^2 * total (fun h => R k (a+2-h) * P (k*h)) (a+1) := by
          apply compare_sum
          intro h h1 h2
          rw [Nat.cast_mul,pow_two,mul_mul_mul_comm]
          exact mul_le_mul (ih (a+2-h) (by omega) (by omega) (by omega))
            (P_lower c (by exact Nat.mul_pos hk h1 : 1 ≤ k*h)) (Nat.cast_nonneg _)
            (mul_nonneg posD.le (c.nonneg _ _ hk (by omega)))
        rw [← c.recur k (a+1) hk (by omega)] at hsum
        have hd := posD
        apply le_of_mul_le_mul_left _ (show 0 < ((a+1:ℕ):ℝ) * D by positivity)
        convert hl.trans hsum using 1 <;> ring
  rw [(outside (by omega : 7 < k)).2,Nat.cast_zero]
  exact mul_nonneg posD.le (c.nonneg k i hk hi)

def part (R : ℕ → ℕ → ℝ) (a j : ℕ) :=
  (1 - score (a+1) j) * total (fun h => R 1 (a+1-h) * R h j) a

def localMass (R : ℕ → ℕ → ℝ) := total (fun a => total (part R a) 10) 9

theorem H_lower (c : Critical R P) : (1218:ℝ)/1000 < localMass R := by
  have hd := posD
  have hv : (H : ℝ) ≤ (D:ℝ)^3 * localMass R := by
    unfold H localMass
    apply compare_sum
    intro a ha ha'
    apply compare_sum
    intro j hj hj'
    unfold cost part
    rw [Nat.cast_mul, pow_succ',mul_mul_mul_comm]
    have hu := wbound ha ha' hj hj'
    apply mul_le_mul hu _ (Nat.cast_nonneg _) ((Nat.cast_nonneg _).trans hu)
    apply compare_sum
    intro h h1 h2
    rw [Nat.cast_mul,pow_two,mul_mul_mul_comm]
    exact mul_le_mul (R_lower c 1 le_rfl _ (by omega) (by omega))
      (R_lower c h h1 _ hj hj') (Nat.cast_nonneg _)
      (mul_nonneg hd.le (c.nonneg _ _ le_rfl (by omega)))
  have hh : (1218:ℝ) * D^3 < 1000 * H := by exact_mod_cast testH
  apply lt_of_mul_lt_mul_left _ (show 0 ≤ (D:ℝ)^3 by positivity)
  refine lt_of_lt_of_le ?_ hv
  linarith only [hh]

theorem negative (c : Critical R P) {Q μ : ℝ} (hQ : 0 < Q)
    (hQ' : Q ≤ 1218/1000) (hN : localMass R ≤ (1-μ)*Q) : μ < 0 := by
  have h := (hQ'.trans_lt (H_lower c)).trans_le hN
  by_contra! he
  nlinarith only [he,hQ,h]

open Filter Topology
def freq (m : ℕ) (z : ℕ → ℝ) :=
  total (fun i => if z i < 0 then (1:ℝ) else 0) m / m
def mse (m : ℕ) (z : ℕ → ℝ) (μ : ℝ) :=
  total (fun i => (z i - μ)^2) m / m

theorem freq_bounds (m : ℕ) (z : ℕ → ℝ) (hm : 0 < m) {μ : ℝ} (hμ : μ < 0) :
    1 - mse m z μ / μ^2 ≤ freq m z ∧ freq m z ≤ 1 := by
  let a := fun i => if z i < 0 then (1:ℝ) else 0
  have aux : ∀ n : ℕ, total a n ≤ n ∧
      ((n:ℝ)-total a n)*μ^2 ≤ total (fun i => (z i - μ)^2) n := by
    intro n
    induction n with
    | zero => simp [total]
    | succ n ih =>
      rw [total, total, Nat.cast_succ]
      have e : a (n+1) ≤ 1 ∧ (1 - a (n+1))*μ^2 ≤ (z (n+1) - μ)^2 := by
        unfold a
        split
        · simp [sq_nonneg]
        · rename_i h
          constructor
          · norm_num
          · nlinarith [not_lt.mp h]
      constructor
      · exact add_le_add ih.1 e.1
      · linarith only [ih.2,e.2]
  have hp : (0:ℝ) < m := by exact_mod_cast hm
  have hsq := sq_pos_of_neg hμ
  change 1 - mse m z μ / μ^2 ≤ total a m / m ∧ total a m / m ≤ 1
  constructor
  · rw [sub_le_comm, le_div_iff₀ hsq]
    unfold mse
    field_simp
    linarith only [(aux m).2]
  · exact (div_le_one hp).mpr (aux m).1

theorem sign_limit (c : Critical R P) {Q μ : ℝ} (hQ : 0 < Q)
    (hQ' : Q ≤ 1218/1000) (hN : localMass R ≤ (1-μ)*Q)
    (m : ℕ → ℕ) (z : ℕ → ℕ → ℝ) (hm : ∀ n, 0 < m n)
    (concentration : Tendsto (fun n => mse (m n) (z n) μ) atTop (𝓝 0)) :
    Tendsto (fun n => freq (m n) (z n)) atTop (𝓝 1) := by
  have h := negative c hQ hQ' hN
  have lim := (concentration.div_const (μ^2)).const_sub (1:ℝ)
  rw [zero_div,sub_zero] at lim
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le lim tendsto_const_nhds
    (fun n => (freq_bounds _ _ (hm n) h).1) (fun n => (freq_bounds _ _ (hm n) h).2)

#print axioms FreeTreeSign.sign_limit
end
end FreeTreeSign
