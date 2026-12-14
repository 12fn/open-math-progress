import Cofactor
import Reciprocal
namespace PiPrefix.Parity
open Polynomial OMA.S_oeis_a175799 Coeffs
set_option maxRecDepth 100000
set_option maxHeartbeats 0
private def lbits := (List.range 900).map (fun j => if (0x1d785c79948cda7e7f024da5fbeec012011051e174ca51cb4cffeb3ae119685d4d83e007bd038d40656359084df97950501bf9d1cf4332cc2597bf1f41df9394ebf70be6b489db52faa50019521a208e36e367da0c02f6ceb2a6ea2b42f8dce7910d39765cfb981f152fbff6202fb9d21 : ℕ).testBit (899-j) then (1 : ℤ) else 0)
private def digits := (List.range 1800).map (fun i => ((truncation1800/10^(1800-i)%10 : ℕ) : ℤ))
private def base : ℕ := 2^24
private def c := unpack base 3600 (atInt base (spread lbits) * atInt base digits)
private theorem packed : asPoly (spread lbits) * asPoly digits = asPoly c := by
  apply packed_mul_eq (b := base) <;> decide +kernel

def parityRun : ℕ → List ℤ → Bool
  | 0, x::_ => decide (x%2=1)
  | k+1, x::xs => decide (x%2=0) && parityRun k xs
  | _, [] => false

theorem parityRun_spec {l : List ℤ} {k : ℕ} (h : parityRun k l = true)
    (j : ℕ) (hj : j ≤ k) : l[j]?.getD 0 % 2 = if j = k then 1 else 0 := by
  induction k generalizing l j with
  | zero =>
    have := Nat.eq_zero_of_le_zero hj
    subst j
    cases l <;> simp_all [parityRun]
  | succ k ih =>
    cases l with
    | nil => simp [parityRun] at h
    | cons x xs =>
      obtain ⟨hx,ht⟩ := Bool.and_eq_true_iff.mp h
      cases j with
      | zero => simpa using of_decide_eq_true hx
      | succ j => simpa using ih ht j (by omega)

private theorem c_run : parityRun 899 (c.drop 900) = true := by decide +kernel

private theorem c_gap (i : ℕ) (hi : i ≤ 1799) (hl : 900 ≤ i) :
    ((asPoly c).coeff i : ZMod 2) = if i=1799 then 1 else 0 := by
  have h := parityRun_spec c_run (i-900) (by omega)
  rw [List.getElem?_drop, Nat.add_sub_of_le hl] at h
  rw [asPoly_coeff]
  have hh := congrArg (fun x : ℤ => (x : ZMod 2)) h
  rw [← ZMod.intCast_mod _ 2]
  by_cases e : i = 1799
  · subst i; simpa using hh
  · rw [if_neg e]
    simpa [show i-900 ≠ 899 by omega] using hh

theorem cofactor_degree_ge_900 {n : ℕ} (hn : 1799 ≤ n) {H J : ℤ[X]}
    (hF : integerPrefix n = H*H*J) : 900 ≤ J.natDegree := by
  have hc := square_factor_constant (show H*H ∣ integerPrefix n from ⟨J,hF⟩)
  have hval := congrArg (fun f : ℤ[X] => f.coeff 0) hF
  simp only [integerPrefix_coeff, Nat.zero_le, if_true, decimal_zero, Nat.cast_ofNat, mul_coeff_zero] at hval
  have h0 : H.coeff 0 = 1 ∨ H.coeff 0 = -1 := by omega
  have h3 : J.coeff 0 = 3 := by rcases h0 with h|h <;> simpa [h] using hval.symm
  apply binary_cofactor_gap (L := asPoly lbits) hF (by rw [h3]; decide) 899 899
  intro i hi hl
  rw [← asPoly_spread]
  have he := mul_coeff_congr_below (asPoly (spread lbits)) (t := 1799)
      (F := integerPrefix n) (G := asPoly digits) (by
        intro j hj
        rw [integerPrefix_coeff, if_pos (by omega), asPoly_coeff]
        simp only [digits, List.getElem?_map, List.getElem?_range (show j < 1800 by omega),
          Option.map_some, Option.getD_some]
        exact_mod_cast decimal_from_floor (by omega : j ≤ 1800) floor_pi_1800) i hi
  rw [he, packed]
  exact c_gap i hi hl

#print axioms cofactor_degree_ge_900
end PiPrefix.Parity
