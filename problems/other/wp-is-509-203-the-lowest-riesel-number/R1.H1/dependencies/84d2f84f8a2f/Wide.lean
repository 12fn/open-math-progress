import Third
namespace RieselBatch

def stepWide (k n m z : ℕ) : ℕ :=
  let q := (z >>> n)/k
  (z+q - ((q*k) <<< n)) % m

theorem stepWide_eq (k n m z : ℕ) (hm : m+1 = k*2^n) :
    stepWide k n m z = z % m := by
  unfold stepWide
  rw [Nat.shiftRight_eq_div_pow]
  dsimp only
  rw [Nat.shiftLeft_eq]
  let q := z/2^n/k
  have hle : q*k*2^n ≤ z :=
    (Nat.mul_le_mul_right _ (Nat.div_mul_le_self _ _)).trans (Nat.div_mul_le_self z _)
  have eq : (z + q - q*k*2^n) + q*m = z := by
    have eq' : q*k*2^n = q*m+q := by rw [mul_assoc, ← hm]; ring
    rw [eq'] at hle ⊢
    rw [Nat.add_sub_add_right, Nat.sub_add_cancel ((Nat.le_add_right _ _).trans hle)]
  exact (Nat.add_mul_mod_self_right _ q m).symm.trans (congrArg (· % m) eq)

def wide (k n x : ℕ) : ℕ → ℕ
  | 0 => x
  | j+1 =>
    let y := wide k n x j
    let m := (k <<< n)-1
    stepWide k n m (y*y+(m-2))

theorem wide_eq (k n x j : ℕ) (hm : 3 ≤ k*2^n) :
    wide k n x j = fast k n x j := by
  rw [fast_eq _ _ _ _ hm]
  induction j with
  | zero => rfl
  | succ j ih =>
    rw [wide, ih, Nat.shiftLeft_eq, stepWide_eq _ _ _ _ (Nat.sub_add_cancel (by omega)), loop]
    congr 1
    omega

end RieselBatch
#print axioms RieselBatch.wide_eq
