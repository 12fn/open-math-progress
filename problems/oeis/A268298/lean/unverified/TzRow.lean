import TzSmall
open Finset OMA.S_oeis_a268298
namespace A268298

open Filter MeasureTheory Topology Set ArithmeticFunction

def tzM (x y : ℕ) := min (x-1) (y-(x-1))

lemma tz_mag {k n : ℕ} (r : TmRow k n) (j : Fin n) :
    1<r.x j ∧ r.x j<r.y j ∧
    ((r.y j).choose (r.x j-1):ℤ)≤|r.W j| ∧ |r.W j|≤2*((r.y j).choose (r.x j-1):ℤ) := by
  obtain ⟨h1,h2,h3⟩ := tm_row_props r j
  have hne : 3^(k+1)*(r.e j).val.2 ≠ (r.e j).val.1 := by
    intro h
    apply r.free
    rw [←h3,←h]
    exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_pow_self _ (by omega)) _) _
  have h : 3^(k+1)*r.M=3^(k+1)*(r.e j).val.2*(r.e j).val.1 := by
    rw [mul_assoc,mul_comm (r.e j).val.2,h3]
  have hx : 1<r.x j := lt_min h1 h2
  have hh := mag_unequal (Nat.zero_lt_of_lt h1) (Nat.zero_lt_of_lt h2) h hne
  have hx' : 0<r.x j := by omega
  have hh' : r.x j < 3^(k+1)*r.M/r.x j := hh.2.1
  rw [tm_row_factor r j,Nat.mul_div_cancel_left _ hx'] at hh'
  refine ⟨hx,hh',?_⟩
  rw [TmRow.W,G,if_neg h2.ne',if_neg h1.ne',sub_zero,add_zero,←mag_prod hx' (tm_row_factor r j)]
  exact hh.2.2.2

lemma tz_m {x y : ℕ} (hx : 1<x) (hy : x<y) :
    0<tzM x y ∧ 2*tzM x y≤y ∧ y.choose (x-1)=y.choose (tzM x y) := by
  unfold tzM
  refine ⟨by omega,by omega,?_⟩
  rcases le_total (x-1) (y-(x-1)) with h|h
  · rw [min_eq_left h]
  rw [min_eq_right h,Nat.choose_symm (by omega : x-1≤y)]

lemma tz_large {k n : ℕ} (r : TmRow k n) (j : Fin n) :
    (2:ℤ)^tzM (r.x j) (r.y j) ≤ |r.W j| := by
  obtain ⟨hx,hy,h,_⟩ := tz_mag r j
  obtain ⟨_,hu,he⟩ := tz_m hx hy
  apply le_trans _ h
  rw [he]
  have hh := bin_lower_nat (a:=2) (b:=1) (n:=r.y j) (k:=tzM (r.x j) (r.y j)) (by omega)
  rw [one_pow,one_mul] at hh
  exact_mod_cast hh
