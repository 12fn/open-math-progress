import Table

namespace Delayed
noncomputable section

-- The inward probability, indexed by distance.
def p (j : ℕ) : ℝ := if j < 14 then 1/2 else 101/200

theorem valid : Monotone p ∧ (∀ j, 1/2 ≤ p j ∧ p j ≤ 1) ∧
    IsGreatest {u : ℝ | ∃ j : ℕ, 0 < j ∧ u = 2*p j-1} (1/100) := by
  refine ⟨?_, ?_, ⟨14,by decide,by norm_num [p]⟩, ?_⟩
  · intro a b hab
    unfold p
    split_ifs <;> first | omega | norm_num
  · intro j
    unfold p
    split_ifs <;> norm_num
  · rintro u ⟨j,_,rfl⟩
    unfold p
    split_ifs <;> norm_num

-- At trial time t, k previous assignments are plus. The signed imbalance is 2k-t.
def up (d : ℤ) : ℝ :=
  if d = 0 then 1/2 else if d < 0 then p d.natAbs else 1 - p d.natAbs

lemma up_formula (t k : ℕ) :
    up (2*(k:ℤ)-t) = (plus t k : ℝ)/200 := by
  unfold up p plus
  split_ifs <;> first | omega | norm_num

def weight (t : ℕ) : ℝ := (pos t : ℝ) - neg t

-- Path expectation of f applied to the remaining weighted sum of signs.
def avg (t k : ℕ) : ℕ → (ℝ → ℝ) → ℝ
  | 0, f => f 0
  | s+1, f =>
    let u := up (2*(k:ℤ)-t)
    (1-u)*avg (t+1) k s (fun x => f (x - weight t)) +
    u*avg (t+1) (k+1) s (fun x => f (x + weight t))

def variance (n : ℕ) : ℝ :=
  avg 0 0 n (fun x => (x - avg 0 0 n id)^2)

def energy (t : ℕ) : ℕ → ℝ
  | 0 => 0
  | s+1 => weight t ^ 2 + energy (t+1) s

lemma energy_nat (t s : ℕ) : energy t s = (normSq t s : ℝ) := by
  induction s generalizing t with
  | zero => simp [energy,normSq]
  | succ s ih =>
    rw [energy, ih, normSq, weight]
    rcases le_total (neg t) (pos t) with h|h
    · rw [Nat.sub_eq_zero_of_le h]
      push_cast [Nat.cast_sub h]
      ring
    · rw [Nat.sub_eq_zero_of_le h]
      push_cast [Nat.cast_sub h]
      ring

def polynomial (z : ℕ) (a : Moments) (x : ℝ) : ℝ :=
  z*x^2 + 4*x*a.1 + 4*(a.2:ℝ)

lemma translate (z d : ℕ) (a : Moments) (x : ℝ) :
    polynomial z (shift z d a) x = polynomial z a (x+2*d) := by
  simp [polynomial,shift]
  ring

lemma combine (t k s : ℕ) (a b : Moments) (x : ℝ) :
    polynomial (200^(s+1)) (merge t k (200^s) a b) x =
      (200 - (plus t k : ℝ))*polynomial (200^s) a (x+2*neg t) +
        (plus t k : ℝ)*polynomial (200^s) b (x+2*pos t) := by
  rw [← translate, ← translate]
  have h : plus t k ≤ 200 := by unfold plus; split_ifs <;> decide
  simp only [merge, polynomial, Nat.cast_add, Nat.cast_mul, Nat.cast_sub h,
    Nat.cast_pow, Nat.cast_ofNat, pow_succ]
  ring

lemma zeros (k n : ℕ) : get (List.replicate n (0,0)) k = (0,0) := by
  induction k generalizing n with
  | zero => cases n <;> simp [get,List.replicate_succ]
  | succ k ih => cases n <;> simp [get,List.replicate_succ,ih]

theorem identity (t k s : ℕ) (h : k ≤ t) (y : ℝ) :
    200^s * avg t k s (fun x => (x+y)^2) =
    polynomial (200^s) (get (table (t+s) s) k) (y-l1 t s) := by
  induction s generalizing t k y with
  | zero => simp [avg,table,zeros,polynomial,l1]
  | succ s ih =>
    rw [get_step t k s h, combine, avg, up_formula, l1]
    have hm : y - ((pos t + neg t + l1 (t+1) s : ℕ) : ℝ) + 2*neg t =
        (y - weight t) - l1 (t+1) s := by
      unfold weight; push_cast; ring
    have hp : y - ((pos t + neg t + l1 (t+1) s : ℕ) : ℝ) + 2*pos t =
        (y + weight t) - l1 (t+1) s := by
      unfold weight; push_cast; ring
    simp_rw [hm,hp,show ∀ x : ℝ, x - weight t + y = x+(y-weight t) by intro x; ring,
      show ∀ x : ℝ, x + weight t + y = x+(y+weight t) by intro x; ring]
    rw [← ih (t+1) k (by omega), ← ih (t+1) (k+1) (by omega), pow_succ]
    ring

theorem lower (y : ℝ) : (1+1/100)*energy 0 240 <
    avg 0 0 240 (fun x => (x+y)^2) := by
  let a := get (table 240 240) 0
  have hc : check a = true := computation
  simp only [check, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hc
  have h1 : (a.1:ℝ) = 180*200^240 := by exact_mod_cast hc.1
  have h2 : ((360:ℝ)^2*100+101*880)*200^240 < 400*(a.2:ℝ) := by exact_mod_cast hc.2
  apply lt_of_mul_lt_mul_left _ (show (0:ℝ) ≤ 200^240 by positivity)
  rw [identity 0 0 240 (by decide), nums.1, energy_nat, nums.2]
  change _ < polynomial _ a _
  rw [polynomial, h1, Nat.cast_pow]
  push_cast
  have hy := mul_nonneg (show (0:ℝ) ≤ 200^240 by positivity) (sq_nonneg y)
  linarith only [h2,hy]

theorem refutation : (1+1/100)*energy 0 240 < variance 240 := by
  simpa only [variance,sub_eq_add_neg] using lower (-avg 0 0 240 id)

#print axioms Delayed.refutation
#print axioms Delayed.valid

end
end Delayed
