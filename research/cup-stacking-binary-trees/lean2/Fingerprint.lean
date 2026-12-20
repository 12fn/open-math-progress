import Exchange

/-! Exact count vectors encoded in base 2^48. Both vectors are checked
for overflow before their codes are compared. -/
namespace Cup.Rows
open Multiset

def B : ℕ := 2^48
def bin (a : ℕ) := 1 <<< (48*a)
lemma bin_eq (a) : bin a = B^a := by rw [bin,Nat.shiftLeft_eq,one_mul,pow_mul];rfl

def code (p : Multiset ℕ) : ℕ := (p.map bin).sum

@[simp] lemma code_add (p q : Multiset ℕ) : code (p+q) = code p + code q := by
  simp [code]
@[simp] lemma code_zero : code 0 = 0 := by simp [code]
@[simp] lemma code_cons (a p) : code (a ::ₘ p) = bin a + code p := by simp [code]
lemma code_scale (n : ℕ) (p) : code (n • p) = n*code p := by
  induction n with
  | zero => simp
  | succ n ih => rw [succ_nsmul,code_add,ih,Nat.succ_mul]
lemma code_rep (n x) : code (replicate n x) = n*bin x := by
  simp [code]

lemma code_get {p : Multiset ℕ} (hp : p.card < B) (x : ℕ) :
    code p / B^x % B = p.count x := by
  have b : 1 < B := by decide +kernel
  induction p using Multiset.induction_on generalizing x with
  | empty => simp
  | cons y p ih =>
    rw [card_cons] at hp
    have ihy := ih (by omega) y
    specialize ih (by omega) x
    rw [code_cons,bin_eq,add_comm,count_cons]
    rcases lt_trichotomy x y with e | e | e
    · obtain ⟨j,hj⟩ := Nat.exists_eq_add_of_le (show x+1 ≤ y by omega)
      rw [if_neg (by omega),hj,pow_add,pow_succ,mul_assoc,
        Nat.add_mul_div_left _ _ (by positivity),Nat.add_mul_mod_self_left,add_zero]
      exact ih
    · subst y
      rw [if_pos rfl, Nat.add_div_right _ (by positivity), Nat.add_mod,ih,
          Nat.mod_eq_of_lt b,Nat.mod_eq_of_lt (by have := count_le_card x p;omega)]
    · obtain ⟨j,hj⟩ := Nat.exists_eq_add_of_le (show y+1 ≤ x by omega)
      rw [if_neg (by omega),add_zero,hj,pow_add,pow_succ,← Nat.div_div_eq_div_mul,
        ← Nat.div_div_eq_div_mul,Nat.add_div_right _ (by positivity)]
      have z := ihy
      have eq : (code p / B^y + 1) / B = code p / B^y / B := by
        have := Nat.mod_add_div (code p / B^y) B
        have h : code p / B^y + 1 = (code p / B^y % B + 1) + B*(code p / B^y / B) := by omega
        rw [h,Nat.add_mul_div_left _ _ (by omega),Nat.div_eq_of_lt (by
          have := count_le_card y p;omega),zero_add]
      rw [eq]
      rw [hj,pow_add,pow_succ,← Nat.div_div_eq_div_mul,← Nat.div_div_eq_div_mul] at ih
      exact ih

theorem code_inj {p q} (hp : Multiset.card p < B) (hq : Multiset.card q < B)
    (h : code p = code q) : p = q := by
  apply Multiset.ext.mpr
  intro x
  rw [← code_get hp,← code_get hq,h]

end Cup.Rows
