import AtomEnergy
namespace A262954.Window
open Finset Sift DivSum LogBound Local
open Arc (char2 kernelL series series_pos series_abs series_diff)
open Wide (shallow)
open Spectrum (bits)
open scoped Classical
noncomputable section
variable {c n M R T U d a i b L H A X W q V k j m s h p r e Y Z g D x y P Q : ℕ} {u v t z ε δ : ℝ}
open Wide (height grid transition start)
open Majority (spanT)
variable {w B N : ℕ}
open Typical (tilt drift tilt_le tilt_eq)
variable {l t₀ r₀ K F : ℕ} {S : Finset ℕ}
open Arc (trace segment cut)
open Mesh (har har_pow har_mono meet)
variable {E C J : ℕ}
open OMA.S_oeis_a262954 (a)
open scoped ComplexConjugate
open MainWeight (roughSet)
open Wide (rootAmp rootAvg odd_mem)
open Spectrum (Index freq)
open LowFreq (band band_size)

def taxed (n D q g : ℕ) : ℝ :=
  if g≤D then (q.gcd g:ℝ)*(blocked n g).card/g else 0

def taxedSum (n D q M : ℕ) := ∑ g ∈ M.divisors, taxed n D q g
theorem taxed_nn (n D q g : ℕ) : 0 ≤ taxed n D q g := by unfold taxed;split <;> positivity
theorem taxedSum_nn (n D q M : ℕ) : 0 ≤ taxedSum n D q M :=
  sum_nonneg fun _ _ => taxed_nn ..

theorem taxed_mul (hc : a.Coprime b) (ha : 0<a) (hb : 0<b) (n D q : ℕ) :
    taxed n D q (a*b) ≤ taxed n D q a * taxed n D q b := by
  by_cases he : a*b≤D
  · rw [taxed,taxed,taxed,if_pos he,if_pos ((Nat.le_mul_of_pos_right a hb).trans he),
      if_pos ((Nat.le_mul_of_pos_left b ha).trans he),blocked_mul ha hb hc,hc.gcd_mul q]
    push_cast
    exact le_of_eq (by ring)
  rw [taxed,if_neg he]
  exact mul_nonneg (taxed_nn ..) (taxed_nn ..)

theorem taxed_coprime (hc : q.Coprime M) (n D : ℕ) : taxedSum n D q M ≤ badLight n D M := by
  refine sum_le_sum fun g hg => ?_
  have hd := (Nat.mem_divisors.mp hg).1
  have hp := Nat.pos_of_mem_divisors hg
  rw [taxed,(hc.of_dvd_right hd).gcd_eq_one,Nat.cast_one,one_mul,toll]
  split
  · have hh : 1≤g.divisors.card := Finset.card_pos.mpr
      ⟨1,Nat.mem_divisors.mpr ⟨one_dvd _,hp.ne'⟩⟩
    exact div_le_div_of_nonneg_right (le_mul_of_one_le_left (Nat.cast_nonneg _)
      (by unfold LogBound.tau;exact_mod_cast hh)) (Nat.cast_nonneg _)
  exact le_rfl

theorem taxed_prime (hw : shallow n D) (hp : p.Prime) (hd : p^k∣8*n+1)
    (hs : Squarefree (q.gcd (8*n+1))) :
    taxedSum n D q (p^k) ≤ 5 := by
  rw [taxedSum,Nat.sum_divisors_prime_pow hp]
  have h (i : ℕ) (hi : i∈range (k+1)) : taxed n D q (p^i) ≤ if i<5 then 1 else 0 := by
    have hm := (pow_dvd_pow p (show i≤k from Nat.le_of_lt_succ (mem_range.mp hi))).trans hd
    unfold taxed
    split
    · rename_i hl
      have he : i<5 := by
        by_contra! he
        exact hw p hp ((Nat.pow_le_pow_right hp.pos he).trans hl)
          ((pow_dvd_pow p (show 4 ≤ i by omega)).trans hm)
      rw [if_pos he,div_le_one (by exact_mod_cast pow_pos hp.pos i : (0:ℝ) < ↑(p^i:ℕ))]
      exact_mod_cast sparse_singular (pow_pos hp.pos i) hm (Nat.gcd_dvd_right q _)
        (hs.squarefree_of_dvd (Nat.dvd_gcd (Nat.gcd_dvd_left ..) ((Nat.gcd_dvd_right ..).trans hm)))
    split <;> norm_num
  apply (sum_le_sum h).trans
  rw [← sum_filter,sum_const,nsmul_eq_mul,mul_one]
  have hsub : (range (k+1)).filter (fun i => i<5) ⊆ range 5 := fun _ h =>
    mem_range.mpr (mem_filter.mp h).2
  exact_mod_cast (card_le_card hsub).trans_eq (card_range 5)

end
end A262954.Window
