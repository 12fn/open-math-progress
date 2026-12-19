import Product

namespace AndrewsUncu
open Finset

def relevant (m : ℕ) : Prop := m % 12 = 7 ∨ m % 12 = 11

noncomputable def term (m n d : ℕ) : ℕ :=
  if d ∣ m ∧ d ∣ n then d^15 * a (m*n/d^2) else 0

/-- For positive arguments all common divisors are in 1 through m+n. -/
noncomputable def C (m n : ℕ) := ∑ i ∈ range (m+n), term m n (i+1)

lemma symmetric (m n : ℕ) : C m n = C n m := by
  unfold C
  rw [add_comm m n]
  apply sum_congr rfl
  intro i _
  unfold term
  simp only [and_comm, mul_comm m n]

def scan (m n : ℕ) : ℕ → ℕ
  | 0 => 0
  | i+1 => scan m n i +
    if m % (i+1) == 0 && n % (i+1) == 0 then
      (i+1)^15 * readShift (m*n/(i+1)^2)
    else 0

lemma scan_correct (m n : ℕ) (hm : m ≤ 48) (hn : n ≤ 48) (k : ℕ) :
    scan m n k = ∑ i ∈ range k, term m n (i+1) := by
  induction k with
  | zero => simp [scan]
  | succ i ih =>
    have h : m*n/(i+1)^2 ≤ 48*48 :=
      (Nat.div_le_self ..).trans (Nat.mul_le_mul hm hn)
    rw [scan, ih, sum_range_succ, term, shift_correct _ h]
    simp only [Bool.and_eq_true, beq_iff_eq, Nat.dvd_iff_mod_eq_zero]

def test (m n : ℕ) : Bool := scan m n (m+n) % 64 == 0
def rows : List ℕ := [7,11,19,23,31,35,43,47]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
theorem finite_check : (rows.all fun m =>
    (List.range 48).all fun i => test m (i+1)) = true := by decide +kernel

theorem box (m n : ℕ) (hr : relevant m) (hm : m ≤ 48)
    (hn : 0 < n) (hn' : n ≤ 48) : C m n % 64 = 0 := by
  have hmem : m ∈ rows := by
    unfold relevant at hr
    simp only [rows, List.mem_cons, List.not_mem_nil, or_false]
    omega
  have ok := List.all_eq_true.mp (List.all_eq_true.mp finite_check m hmem) (n-1)
    (List.mem_range.mpr (by omega))
  rw [Nat.sub_add_cancel hn, test, beq_iff_eq, scan_correct m n hm hn'] at ok
  exact ok

/-- Units in the relevant classes are their own inverses. -/
lemma square (m : ℕ) (hr : relevant m) : m^2 ≡ 1 [MOD 12] := by
  unfold relevant at hr
  unfold Nat.ModEq
  rw [sq, Nat.mul_mod]
  rcases hr with e | e <;> rw [e]

lemma square_divisor (d m : ℕ) (hd : d ∣ m) (hr : relevant m) : d^2 ≡ 1 [MOD 12] := by
  have h : ∀ x y : Fin 12, relevant (x.val*y.val) → x.val^2 % 12 = 1 := by
    unfold relevant
    decide +kernel
  obtain ⟨k, rfl⟩ := hd
  have e : relevant ((d % 12)*(k % 12)) := by
    unfold relevant at *
    rwa [← Nat.mul_mod]
  have he := h ⟨d % 12, by omega⟩ ⟨k % 12, by omega⟩ e
  exact ((Nat.mod_modEq d 12).pow 2).symm.trans he

lemma support (m n : ℕ) (hr : relevant m) (h : n % 12 ≠ m % 12) : C m n = 0 := by
  apply sum_eq_zero
  intro i _
  unfold term
  split
  · rename_i hd
    let d := i+1
    have div : d^2 ∣ m*n := by rw [sq]; exact Nat.mul_dvd_mul hd.1 hd.2
    have ne : m*n/d^2 % 12 ≠ 1 := by
      intro he
      have eq : m*n/d^2 ≡ 1 [MOD 12] := he
      have mn := (square_divisor d m hd.1 hr).mul eq
      rw [Nat.mul_div_cancel' div, mul_one] at mn
      have eq' := mn.mul_left m
      rw [← mul_assoc, ← sq, mul_one] at eq'
      have e := ((square m hr).mul_right n).symm.trans eq'
      rw [one_mul] at e
      exact h e
    rw [a, if_neg ne, mul_zero]
  · rfl

/-- The only propagation input, proved in §§1–3 of proof.md. -/
def RowBound : Prop :=
  ∀ m : ℕ, relevant m →
    (∀ n : ℕ, 0 < n → n ≤ 48 → C m n % 64 = 0) →
      ∀ n : ℕ, 0 < n → C m n % 64 = 0

theorem vanish (bound : RowBound) (m : ℕ) (hr : relevant m) :
    ∀ n : ℕ, 0 < n → C m n % 64 = 0 := by
  apply bound m hr
  intro n hn hn'
  by_cases eq : n % 12 = m % 12
  · have r : relevant n := by unfold relevant at *; omega
    rw [symmetric]
    exact bound n r (fun j => box n j r hn') m (by unfold relevant at hr; omega)
  · rw [support _ _ hr eq]

#print axioms finite_check
#print axioms box
#print axioms vanish
end AndrewsUncu
