import LowG
namespace Granvik
open Polynomial OMA.S_oeis_a275345
noncomputable section


def pickN : List ℕ → ℕ → ℕ
  | [], _ => 0
  | x :: _, 0 => x
  | _ :: l, n+1 => pickN l n

def raiseN (a : ℕ) : ℕ → ℕ → List ℕ → List ℕ
  | k, z, [] => [k*z]
  | k, z, x :: l => ((a+k)*x + k*z) :: raiseN a (k+1) x l

def newPart : ℕ → List ℕ → List ℕ
  | 0, l => l
  | a+1, l => raiseN (a+1) 0 0 (newPart a l)

def codeList : List ℕ → List ℕ
  | [] => [1]
  | a :: l => newPart a (codeList l)

lemma raise_length (a k z : ℕ) (l : List ℕ) :
    (raiseN a k z l).length = l.length+1 := by
  induction l generalizing k z with
  | nil => rfl
  | cons x xs ih => simp [raiseN,ih]

lemma new_length (a : ℕ) (l : List ℕ) : (newPart a l).length = l.length+a := by
  induction a <;> simp [newPart,raise_length, Nat.add_assoc, *]

lemma code_length (l : List ℕ) : (codeList l).length = (l : Multiset ℕ).sum+1 := by
  induction l <;> simp [codeList,new_length, *] <;> omega

lemma raise_zero (a k z : ℕ) (l : List ℕ) :
    pickN (raiseN a k z l) 0 = (a+k)*pickN l 0 + k*z := by
  cases l <;> simp [raiseN,pickN]

lemma raise_succ (a k z i : ℕ) (l : List ℕ) :
    pickN (raiseN a k z l) (i+1) = (a+(k+i+1))*pickN l (i+1)+(k+i+1)*pickN l i := by
  induction l generalizing k z i with
  | nil => simp [raiseN,pickN]
  | cons x xs ih =>
    cases i with
    | zero => simp [raiseN,pickN,raise_zero]
    | succ i =>
      rw [raiseN,pickN,ih,pickN,pickN]
      rw [show k+1+i+1 = k+(i+1)+1 by omega]

def Codes (s : Multiset ℕ) (l : List ℕ) : Prop :=
  ∀ k, (pickN l k : ℤ) = (denominator s : ℤ) * ladder s k

lemma Codes.grow {s : Multiset ℕ} {l : List ℕ} (h : Codes s l) (a : ℕ) :
    Codes (a ::ₘ s) (newPart a l) := by
  induction a with
  | zero =>
    have hh : counts (0 ::ₘ s) = counts s := by ext i; simp [counts_cons]
    intro k
    simpa [ladder,hh,denominator,newPart] using h k
  | succ a ih =>
    have hd : (denominator ((a+1) ::ₘ s) : ℤ) =
        (denominator (a ::ₘ s) : ℤ) * ((a : ℤ)+1) := by
      simp [denominator,Nat.factorial_succ];ring
    intro k
    rw [hd,mul_assoc,newPart]
    cases k with
    | zero =>
      rw [raise_zero,Nat.cast_add,Nat.cast_mul,ih,ladder_zero,ladder_zero]
      push_cast
      ring
    | succ k =>
      rw [raise_succ,Nat.cast_add,Nat.cast_mul,Nat.cast_mul,ih,ih,ladder_step]
      push_cast
      ring

lemma code_correct (l : List ℕ) : Codes l (codeList l) := by
  induction l with
  | nil =>
    intro k
    cases k with
    | zero => simp [pickN,codeList,ladder_zero,denominator]
    | succ k => rw [ladder_end _ (by simp)];simp [pickN,codeList]
  | cons a l ih => exact ih.grow a

end
end Granvik
