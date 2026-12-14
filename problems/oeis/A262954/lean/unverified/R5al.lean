import R5ak
open OMA.S_oeis_a262954
namespace A262954
namespace Calibrated
open Finset Sift SplitSieve Linear
open RedLog (pool mem_pool rate)
open scoped Classical
noncomputable section
variable {n H i j K p q k m r a b X Y Z M N U V : ℕ} {S T d : Finset ℕ}
variable {x y z u v t c W A η : ℝ} {h : Bool} {f : ℕ → ℝ}
variable {F : Pattern} {r₁ r₂ E₁ E₂ : ℝ}
open Linear (level)
variable {J : ℕ} {L : LocalWeights}
open Progressions (Plan Can Test reach initial factor quota prediction)
open RootMoment (drift interval slice recips)
set_option exponentiation.threshold 65000
set_option maxRecDepth 4000

def jAt (i : ℕ) := 90 + 4*i
def dAt (i : ℕ) := 90000 / jAt i
def denom (i : ℕ) := 3604 - dAt i
def expected (i : ℕ) :=
  (((dAt i:ℝ)/dAt (i+1)-1)/2 + 0.00002)

theorem j_low (i : ℕ) : 90 ≤ jAt i := by unfold jAt; omega
theorem j_high (hi : i ≤ 10) : jAt i ≤ 130 := by unfold jAt; omega
theorem d_order (hi : i ≤ j) : dAt j ≤ dAt i :=
  Nat.div_le_div_left (by unfold jAt; omega) (by unfold jAt; omega)
theorem d_zero : dAt 0 = 1000 := by decide
theorem d_ten : dAt 10 = 692 := by decide
theorem d_high (i : ℕ) : dAt i ≤ 1000 := d_zero ▸ d_order (Nat.zero_le i)
theorem d_low (hi : i ≤ 10) : 692 ≤ dAt i := d_ten ▸ d_order hi
theorem denom_gt (i : ℕ) : 0 < denom i := by unfold denom; have := d_high i; omega
theorem fits (i : ℕ) : jAt i * dAt i ≤ 90000 := Nat.mul_div_le .. 

def num (i : ℕ) := 25000 * (dAt i - dAt (i+1)) + dAt (i+1)
def den (i : ℕ) := 50000 * dAt (i+1)

theorem den_pos (hi : i < 10) : 0 < den i := by unfold den; have := d_low (i:=i+1) hi; omega

theorem expected_eq (hi : i < 10) : expected i = (num i:ℝ)/den i := by
  have he := d_order (Nat.le_succ i)
  have hp : 0 < (dAt (i+1):ℝ) := by exact_mod_cast (show 0 < dAt (i+1) by have := d_low (i:=i+1) hi; omega)
  rw [expected,num,den,Nat.cast_add,Nat.cast_mul,Nat.cast_sub he,Nat.cast_mul]
  push_cast
  field_simp
  <;> ring

def due (h : Bool) (i : ℕ) :=
  1001*val (!h) (jAt i-25)*num i / (denom i * den i) + 1

def price (h : Bool) (i : ℕ) : ℝ :=
  (1001 * node (!h) (jAt i-25) / denom i) * expected i

def tab (h : Bool) : ℕ → ℕ
  | 0 => 1001*val h 130/3604 + 1
  | i+1 => tab h i + due h i

theorem table (h : Bool) : tab h 10 ≤ 4100000 := by cases h <;> decide +kernel


theorem due_ceiling (h : Bool) (hi : i < 10) :
    price h i ≤ (due h i:ℝ)/100000000 := by
  have he : 0 < denom i * den i := Nat.mul_pos (denom_gt _) (den_pos hi)
  have ha := Nat.lt_mul_div_succ (1001*val (!h) (jAt i-25)*num i) he
  change _ < denom i * den i * due h i at ha
  have hb : 1001*(val (!h) (jAt i-25):ℝ)*num i < (denom i:ℝ)*den i*due h i :=
    by exact_mod_cast ha
  have hp := den_pos hi
  have hq := denom_gt i
  rw [price,expected_eq hi,node]
  field_simp
  linarith only [hb]

def basic (h : Bool) : ℝ := 1001 * node h 130 / 3604

theorem basic_ceiling (h : Bool) : basic h ≤ (tab h 0:ℝ)/100000000 := by
  have ha := Nat.lt_mul_div_succ (1001*val h 130) (by decide : 0 < 3604)
  have hb : 1001 * (val h 130:ℝ) < 3604*tab h 0 := by
    exact_mod_cast (show 1001*val h 130 < 3604*tab h 0 from ha)
  rw [basic,node]
  linarith only [hb]

theorem cumulative (h : Bool) (hi : i ≤ 10) :
    basic h + ∑ j ∈ range i, price h j ≤ (tab h i:ℝ)/100000000 := by
  induction i with
  | zero => simpa using basic_ceiling h
  | succ i ih =>
    rw [sum_range_succ,← add_assoc,tab,Nat.cast_add,add_div]
    exact add_le_add (ih (by omega)) (due_ceiling h hi)

theorem combined (h : Bool) :
    basic h + ∑ i ∈ range 10, price h i ≤ 0.041 := by
  have ht : (tab h 10:ℝ) ≤ 4100000 := by exact_mod_cast table h
  linarith only [ht,cumulative h (le_refl 10)]

end
end Calibrated



end A262954
