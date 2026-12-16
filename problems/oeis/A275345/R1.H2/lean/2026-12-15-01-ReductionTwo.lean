import BitCounts
import IntegralRoot
namespace Granvik
open Polynomial OMA.S_oeis_a275345
noncomputable section

lemma flat_diff (a d : ℕ) (ha : a ≤ d) :
    (fwdDiff 1)^[d+1] (counts {a}) = 0 := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le ha
  have h := counts_diff {a}
  rw [Multiset.sum_singleton] at h
  rw [show a+k+1 = k+(a+1) by omega, Function.iterate_add_apply, h]
  exact Function.iterate_fixed (show fwdDiff 1 (0 : ℕ → ℤ) = 0 by ext; simp [fwdDiff]) _

lemma single_gen (a d : ℕ) (ha : a ≤ d) :
    gen d (counts {a}) = (1-X)^(d-a) := by
  induction d generalizing a with
  | zero =>
    obtain rfl : a = 0 := by omega
    simp [gen, counts, sigPolyVal_one]
  | succ d ih =>
    cases a with
    | zero =>
      have hz (m : ℕ) : gen m (fun _ => 0) = 0 := by
        induction m with
        | zero => simp [gen]
        | succ m h =>
          rw [gen, show fwdDiff 1 (fun _ : ℕ => (0 : ℤ)) = (fun _ => 0) by ext; simp [fwdDiff], h]
          simp
      rw [gen, show fwdDiff 1 (counts {0}) = (fun _ => 0) by
            ext; simp [fwdDiff, counts, sigPolyVal], hz]
      simp [counts, sigPolyVal_one]
    | succ a =>
      have h : fwdDiff 1 (counts {a+1}) = fun i => counts {a} (i+1) := by
        ext i
        have hh := Nat.choose_succ_succ (a+1+i) a
        simp only [fwdDiff, counts, sigPolyVal_singleton,
          show ∀ a b : ℕ, a+(b+1)-1 = a+b by intros; omega]
        rw [← Nat.add_assoc, hh, show a+(i+1) = a+1+i by omega]
        simp [Nat.succ_eq_add_one]
      rw [gen, h, Nat.succ_sub_succ, ← ih a (by omega),
        gen_tail d (counts {a}) (flat_diff _ _ (by omega))]
      simp [counts, sigPolyVal_one]

lemma gen_mod {p : ℕ} {f g : ℕ → ℤ} (h : ∀ i, (f i : ZMod p) = (g i : ZMod p)) (d : ℕ) :
    (gen d f).map (Int.castRingHom (ZMod p)) = (gen d g).map (Int.castRingHom (ZMod p)) := by
  induction d generalizing f g with
  | zero => simp only [gen, map_C, Int.coe_castRingHom, h]
  | succ d ih =>
    have he : ∀ i, ((fwdDiff 1 f i : ℤ) : ZMod p) = ((fwdDiff 1 g i : ℤ) : ZMod p) := by
      simp [fwdDiff, h]
    simp only [gen, Polynomial.map_add, Polynomial.map_mul, map_C, Int.coe_castRingHom,
      h, ih he]

lemma radix_mod_two (s : Multiset ℕ) :
    (radix s).map (Int.castRingHom (ZMod 2)) =
      (1-X)^(s.sum-bits s) * ((1-X)^bits s - X^2) := by
  have hc (i : ℕ) : (counts s i : ZMod 2) = (counts {bits s} i : ZMod 2) := by
    rw [counts_bits, counts_bits]
    rw [show bits {bits s} = bits s by rw [show ({bits s} : Multiset ℕ) = bits s ::ₘ 0 from rfl, bits_cons]; simp [bits]]
  rw [radix, Polynomial.map_sub, Polynomial.map_mul, gen_mod hc, single_gen _ _ (bits_le s)]
  simp only [Polynomial.map_pow, Polynomial.map_sub, Polynomial.map_one, map_X, mul_sub,
    ← pow_add, Nat.sub_add_cancel (bits_le s), mul_comm (X^2)]

end
end Granvik
