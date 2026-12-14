import R6c
open OMA.S_oeis_a262954
namespace A262954
namespace Pack
open Finset
open scoped Classical
variable {s t i j n m d w k X Y Z r H L U K : ℕ} {f : ℕ → ℕ}

def tree (w : ℕ) (f : ℕ → ℕ) (K : ℕ) : ℕ → ℕ → ℕ
  | 0,s => if s < K then 1 else 0
  | d+1,s => if s < K then
      tree w f K d s + (tree w f K d (s+2^d) <<< (w*(f (s+2^d)-f s)))
    else 0

def series (w : ℕ) (f : ℕ → ℕ) (K d : ℕ) :=
  tree w f K d 0 <<< (w*f 0)

def unitSum (w K : ℕ) := ((1 <<< (w*K))-1)/(2^w-1)
def marker (w : ℕ) := 2^(w-1)
def checkBits (w L U A : ℕ) :=
  let mask := marker w*(unitSum w U-unitSum w L)
  ((A+(marker w-2)*unitSum w U) &&& mask) = mask

def tri (i : ℕ) := (i+1)*(i+2)/2
def fourth (x : ℕ) := x^4
def quad (x : ℕ) := x^2
def plus (x : ℕ) := 8*(x+1)^2

def total (w X Y Z H : ℕ) :=
  series w fourth X (Nat.log 2 X + 1) *
    (series w tri Y (Nat.log 2 Y + 1) *
      (series w quad Z (Nat.log 2 Z + 1) + series w plus H (Nat.log 2 H + 1)))


theorem tree_sum (hf : Monotone f) (w K d s : ℕ) :
    tree w f K d s * (2^w)^f s =
      ∑ i ∈ range (2^d), if s+i < K then (2^w)^f (s+i) else (0:ℕ) := by
  induction d generalizing s with
  | zero => by_cases h : s < K <;> simp [tree,h]
  | succ d ih =>
    rw [tree]
    split
    next h =>
      rw [pow_succ,mul_two,sum_range_add,add_mul,ih, Nat.shiftLeft_eq,mul_assoc,
        pow_mul,← pow_add, Nat.sub_add_cancel (hf (Nat.le_add_right _ _)), ih]
      simp only [add_assoc]
    next h =>
      rw [zero_mul]
      exact (sum_eq_zero fun i _ => if_neg (by omega)).symm

theorem series_eq (hf : Monotone f) (w K : ℕ) :
    series w f K (Nat.log 2 K+1) = ∑ i ∈ range K, (2^w)^f i := by
  rw [series,Nat.shiftLeft_eq,pow_mul,tree_sum hf]
  simp only [zero_add,← sum_filter]
  have hh := Nat.lt_pow_succ_log_self (by decide : 1 < 2) K
  congr 1
  ext i
  simp only [mem_filter,mem_range]
  omega

theorem base_large (hw : 0 < w) : 2 ≤ (2:ℕ)^w :=
  Nat.le_self_pow hw.ne' _

theorem unit_eq (hw : 0 < w) (K : ℕ) :
    unitSum w K = ∑ i ∈ range K, (2^w)^i := by
  rw [unitSum,Nat.shiftLeft_eq,one_mul,pow_mul,Nat.geomSum_eq (base_large hw)]

end Pack


end A262954
