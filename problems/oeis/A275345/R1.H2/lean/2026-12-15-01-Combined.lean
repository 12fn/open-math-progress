import Mathlib

/-!
# A275345: a modified divisor matrix and prime signatures

Source: https://oeis.org/A275345, Mats Granvik, September 30, 2017.


Start with the matrix whose (i,j) entry is one exactly when j divides i,
using indices 1 through N. Swap the entries (1,N) and (N,N).
For N = 1 this leaves the one-entry matrix [1] unchanged.

The prime signature is the multiset of positive prime exponents, with
the empty multiset at N = 1. The function b is the largest absolute
value of a complex eigenvalue, expressed by Mathlib's spectral radius.

We state the asserted grouping by prime signature in both directions.
The reverse direction is also explicit in the entry's linked program,
which tests that eigenvalues determine prime factorization signatures.
The decimal approximations in its illustrative table are not separate
exact-value claims.
-/

namespace OMA.S_oeis_a275345

def B (N : ℕ) : Matrix (Fin N) (Fin N) ℂ := fun i j =>
  if j.val + 1 = N then (if i.val = 0 then 1 else 0)
  else if j.val + 1 ∣ i.val + 1 then 1 else 0

def signature (N : ℕ) : Multiset ℕ := N.primeFactors.val.map N.factorization

noncomputable def b (N : ℕ) : ℝ := (spectralRadius ℂ (B N)).toReal

end OMA.S_oeis_a275345
namespace OMA.R_oeis_a275345_R1
open OMA.S_oeis_a275345 Matrix Polynomial
open scoped NNReal ENNReal


/-- On each fixed total number of prime factors, the extremal root norm
of the divisor block specifies the full multiset of exponents. -/
def H2 : Prop :=
  ∀ m n : ℕ, 0 < m → 0 < n → (signature m).sum = (signature n).sum →
    let B := fun k => (B k).submatrix
      (fun i : {i : Fin k // i.val + 1 ∣ k} => i.val)
      (fun i : {i : Fin k // i.val + 1 ∣ k} => i.val)
    let r := fun k => max ((B k).charpoly.roots.toFinset.sup (fun z => ‖z‖₊)) 1
    r m = r n → signature m = signature n


end OMA.R_oeis_a275345_R1
namespace Granvik
open OMA.S_oeis_a275345
open Polynomial Filter Topology
section
open Matrix
open scoped NNReal ENNReal
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/5412ce70900f7a5b3c66228db4edff1f3ef15089/reductions/oeis-a275345.R1.lean (via LTS Wiki)
private theorem charpoly_split (n : ℕ) :
    (B n).charpoly = (((B n).submatrix (fun i : {i : Fin n // i.val + 1 ∣ n} => i.val) (fun i : {i : Fin n // i.val + 1 ∣ n} => i.val))).charpoly *
      (X - C 1) ^ Fintype.card ({i : Fin n // ¬ i.val + 1 ∣ n}) := by
  classical
  let e : {i : Fin n // i.val + 1 ∣ n} ⊕ {i : Fin n // ¬ i.val + 1 ∣ n} ≃ Fin n := Equiv.sumCompl (fun i : Fin n => i.val + 1 ∣ n)
  let R : Matrix ({i : Fin n // ¬ i.val + 1 ∣ n}) ({i : Fin n // ¬ i.val + 1 ∣ n}) ℂ := (B n).submatrix Subtype.val Subtype.val
  have ndlast (i : {i : Fin n // ¬ i.val + 1 ∣ n}) : i.val.val + 1 ≠ n := fun hi => i.property (by rw [hi])
  have zeros (i : {i : Fin n // i.val + 1 ∣ n}) (j : {i : Fin n // ¬ i.val + 1 ∣ n}) : B n i.val j.val = 0 := by
    simp only [B, ndlast j, ↓reduceIte]
    exact if_neg fun h => j.property (dvd_trans h i.property)
  have blocks : reindex e.symm e.symm (B n) =
      fromBlocks (((B n).submatrix (fun i : {i : Fin n // i.val + 1 ∣ n} => i.val) (fun i : {i : Fin n // i.val + 1 ∣ n} => i.val))) 0 ((B n).submatrix
        (fun i : {i : Fin n // ¬ i.val + 1 ∣ n} => i.val) (fun i : {i : Fin n // i.val + 1 ∣ n} => i.val)) R := by
    ext i j
    cases i <;> cases j
    · rfl
    · exact zeros _ _
    · rfl
    · rfl
  have upper : Rᵀ.IsUpperTriangular := by
    intro i j h
    change B n j.val i.val = 0
    have hij : j.val.val + 1 < i.val.val + 1 := Nat.succ_lt_succ h
    simp only [B, ndlast i, ↓reduceIte]
    exact if_neg fun hd => (not_le_of_gt hij) (Nat.le_of_dvd (Nat.succ_pos _) hd)
  have diag (i : {i : Fin n // ¬ i.val + 1 ∣ n}) : R i i = 1 := by simp [R, B, ndlast]
  rw [← charpoly_reindex e.symm, blocks, charpoly_fromBlocks_zero₁₂, ← charpoly_transpose R,
    charpoly_of_isUpperTriangular _ upper]
  congr 1
  simpa only [Matrix.transpose_apply, diag, Finset.prod_const, Finset.card_univ]

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/5412ce70900f7a5b3c66228db4edff1f3ef15089/reductions/oeis-a275345.R1.lean (via LTS Wiki)
private theorem root_mem_iff (n : ℕ) (z : ℂ) :
    z ∈ (B n).charpoly.roots ↔
      z ∈ (((B n).submatrix (fun i : {i : Fin n // i.val + 1 ∣ n} => i.val) (fun i : {i : Fin n // i.val + 1 ∣ n} => i.val))).charpoly.roots ∨ (Fintype.card ({i : Fin n // ¬ i.val + 1 ∣ n}) ≠ 0 ∧ z = 1) := by
  rw [charpoly_split, Polynomial.roots_mul (mul_ne_zero (charpoly_monic _).ne_zero
    (pow_ne_zero _ (X_sub_C_ne_zero _))), Multiset.mem_add, Polynomial.roots_pow, roots_X_sub_C]
  simp [Multiset.mem_nsmul]

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/5412ce70900f7a5b3c66228db4edff1f3ef15089/reductions/oeis-a275345.R1.lean (via LTS Wiki)
private theorem dr_ge_one_small {n : ℕ} (hn : 0 < n) (hs : n ≤ 2) : 1 ≤ ((((B n).submatrix (fun i : {i : Fin n // i.val + 1 ∣ n} => i.val) (fun i : {i : Fin n // i.val + 1 ∣ n} => i.val))).charpoly.roots.toFinset.sup (fun z => ‖z‖₊)) := by
  have hx : n = 1 ∨ n = 2 := by omega
  rcases hx with rfl | rfl
  · let e : Fin 1 ≃ {i : Fin 1 // i.val + 1 ∣ 1} :=
      { toFun := fun i => ⟨i, by fin_cases i; decide⟩
        invFun := Subtype.val
        left_inv := fun _ => rfl
        right_inv := fun i => Subtype.ext rfl }
    have eh : reindex e.symm e.symm (((B 1).submatrix (fun i : {i : Fin 1 // i.val + 1 ∣ 1} => i.val) (fun i : {i : Fin 1 // i.val + 1 ∣ 1} => i.val))) = 1 := by
      ext i j
      fin_cases i
      fin_cases j
      simp [e, B]
    have hz : (1 : ℂ) ∈ (((B 1).submatrix (fun i : {i : Fin 1 // i.val + 1 ∣ 1} => i.val) (fun i : {i : Fin 1 // i.val + 1 ∣ 1} => i.val))).charpoly.roots := by
      rw [← charpoly_reindex e.symm, eh, Matrix.charpoly_one]
      rw [Fintype.card_fin, pow_one, ← Polynomial.C_1, Polynomial.roots_X_sub_C]
      exact Multiset.mem_singleton_self _
    have hsup : ‖(1 : ℂ)‖₊ ≤ ((((B 1).submatrix (fun i : {i : Fin 1 // i.val + 1 ∣ 1} => i.val) (fun i : {i : Fin 1 // i.val + 1 ∣ 1} => i.val))).charpoly.roots.toFinset.sup (fun z => ‖z‖₊)) := Finset.le_sup (Multiset.mem_toFinset.mpr hz)
    simpa only [nnnorm_one] using hsup
  · let e : Fin 2 ≃ {i : Fin 2 // i.val + 1 ∣ 2} :=
      { toFun := fun i => ⟨i, by fin_cases i <;> decide⟩
        invFun := Subtype.val
        left_inv := fun _ => rfl
        right_inv := fun i => Subtype.ext rfl }
    have eh : reindex e.symm e.symm (((B 2).submatrix (fun i : {i : Fin 2 // i.val + 1 ∣ 2} => i.val) (fun i : {i : Fin 2 // i.val + 1 ∣ 2} => i.val))) = !![1, 1; 1, 0] := by
      ext i j
      fin_cases i <;> fin_cases j <;> norm_num [e, B]
    let z : ℝ := (1 + Real.sqrt 5) / 2
    have hsqrt : (Real.sqrt 5) ^ 2 = 5 := Real.sq_sqrt (by norm_num)
    have hpos : 1 ≤ z := by
      have := Real.sqrt_nonneg 5
      nlinarith only [hsqrt, this, show z = (1 + Real.sqrt 5) / 2 by rfl]
    have heq : (z - 1) * z - 1 = 0 := by dsimp [z]; nlinarith only [hsqrt]
    have hz : (z : ℂ) ∈ (((B 2).submatrix (fun i : {i : Fin 2 // i.val + 1 ∣ 2} => i.val) (fun i : {i : Fin 2 // i.val + 1 ∣ 2} => i.val))).charpoly.roots := by
      rw [← charpoly_reindex e.symm, eh, Polynomial.mem_roots (charpoly_monic _).ne_zero,
        Polynomial.IsRoot, Matrix.eval_charpoly, Matrix.det_fin_two]
      change (((z : ℂ) - 1) * ((z : ℂ) - 0) - (0 - 1) * (0 - 1)) = 0
      norm_num
      exact_mod_cast heq
    have hsup : ‖(z : ℂ)‖₊ ≤ ((((B 2).submatrix (fun i : {i : Fin 2 // i.val + 1 ∣ 2} => i.val) (fun i : {i : Fin 2 // i.val + 1 ∣ 2} => i.val))).charpoly.roots.toFinset.sup (fun z => ‖z‖₊)) := Finset.le_sup (Multiset.mem_toFinset.mpr hz)
    exact le_trans (by
      change (1 : ℝ) ≤ ‖(z : ℂ)‖
      rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by linarith)]
      exact hpos) hsup

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/5412ce70900f7a5b3c66228db4edff1f3ef15089/reductions/oeis-a275345.R1.lean (via LTS Wiki)
private theorem radius_eq_sup (n : ℕ) :
    b n = (((B n).charpoly.roots.toFinset.sup (fun z => ‖z‖₊) : ℝ≥0) : ℝ) := by
  have hs : spectralRadius ℂ (B n) =
      (((B n).charpoly.roots.toFinset.sup (fun z => ‖z‖₊) : ℝ≥0) : ℝ≥0∞) := by
    rw [spectralRadius, ENNReal.coe_finset_sup]
    apply le_antisymm
    · refine iSup_le fun z => iSup_le fun hz => Finset.le_sup (f := fun x : ℂ => (‖x‖₊ : ℝ≥0∞)) ?_
      exact Multiset.mem_toFinset.mpr (Polynomial.mem_roots (B n).charpoly_monic.ne_zero |>.mpr
        (Matrix.mem_spectrum_iff_isRoot_charpoly.mp hz))
    · refine Finset.sup_le fun z hz => ?_
      refine le_iSup_of_le z (le_iSup_of_le ?_ le_rfl)
      exact Matrix.mem_spectrum_iff_isRoot_charpoly.mpr
        ((Polynomial.mem_roots (B n).charpoly_monic.ne_zero).mp (Multiset.mem_toFinset.mp hz))
  rw [b, hs]
  rfl

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/5412ce70900f7a5b3c66228db4edff1f3ef15089/reductions/oeis-a275345.R1.lean (via LTS Wiki)
private theorem radius_normalized {n : ℕ} (hn : 0 < n) :
    b n = ((max (((((B n).submatrix (fun i : {i : Fin n // i.val + 1 ∣ n} => i.val) (fun i : {i : Fin n // i.val + 1 ∣ n} => i.val))).charpoly.roots.toFinset.sup (fun z => ‖z‖₊))) 1 : ℝ≥0) : ℝ) := by
  rw [radius_eq_sup]
  congr 1
  apply le_antisymm
  · refine Finset.sup_le fun z hz => ?_
    rcases (root_mem_iff n z).1 (Multiset.mem_toFinset.mp hz) with h | ⟨_, rfl⟩
    · exact (Finset.le_sup (Multiset.mem_toFinset.mpr h) : ‖z‖₊ ≤ ((((B n).submatrix (fun i : {i : Fin n // i.val + 1 ∣ n} => i.val) (fun i : {i : Fin n // i.val + 1 ∣ n} => i.val))).charpoly.roots.toFinset.sup (fun z => ‖z‖₊))).trans (le_max_left ..)
    · simpa using (le_max_right (((((B n).submatrix (fun i : {i : Fin n // i.val + 1 ∣ n} => i.val) (fun i : {i : Fin n // i.val + 1 ∣ n} => i.val))).charpoly.roots.toFinset.sup (fun z => ‖z‖₊))) (1 : ℝ≥0))
  · apply max_le
    · refine Finset.sup_le fun z hz => ?_
      exact Finset.le_sup (Multiset.mem_toFinset.mpr ((root_mem_iff n z).2
        (Or.inl (Multiset.mem_toFinset.mp hz))))
    · by_cases hsmall : n ≤ 2
      · exact (dr_ge_one_small hn hsmall).trans (Finset.sup_le fun z hz =>
          Finset.le_sup (Multiset.mem_toFinset.mpr ((root_mem_iff n z).2
            (Or.inl (Multiset.mem_toFinset.mp hz)))))
      · have hnd : Fintype.card ({i : Fin n // ¬ i.val + 1 ∣ n}) ≠ 0 := by
          let t : {i : Fin n // ¬ i.val + 1 ∣ n} := ⟨⟨n - 2, by omega⟩, by
            change ¬ (n - 2 + 1) ∣ n
            intro h
            have heq : n - (n - 2 + 1) = 1 := by omega
            have h1 := Nat.dvd_sub h (dvd_refl (n - 2 + 1))
            rw [heq, Nat.dvd_one] at h1
            omega⟩
          exact (Fintype.card_pos_iff.mpr ⟨t⟩).ne'
        have hz := (root_mem_iff n 1).2 (Or.inr ⟨hnd, rfl⟩)
        simpa using (Finset.le_sup (f := fun z : ℂ => ‖z‖₊)
          (Multiset.mem_toFinset.mpr hz))
end

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/5412ce70900f7a5b3c66228db4edff1f3ef15089/proofs/oeis-a275345.R2.H2.lean (via LTS Wiki)
private def sigPolyVal (sig : Multiset ℕ) (j : ℕ) : ℕ :=
  (sig.map fun e => (e + j - 1).choose e).prod

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/5412ce70900f7a5b3c66228db4edff1f3ef15089/proofs/oeis-a275345.R2.H2.lean (via LTS Wiki)
private lemma signature_pos {n e : ℕ} (he : e ∈ signature n) : 1 ≤ e := by
  unfold signature at he
  rcases Multiset.mem_map.mp he with ⟨p, hp, rfl⟩
  have hpp : p.Prime := Nat.prime_of_mem_primeFactors hp
  have hpdvd : p ∣ n := Nat.dvd_of_mem_primeFactors hp
  have hn0 : n ≠ 0 := by
    intro h0
    subst h0
    simp at hp
  exact (hpp.dvd_iff_one_le_factorization hn0).mp hpdvd

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/5412ce70900f7a5b3c66228db4edff1f3ef15089/proofs/oeis-a275345.R2.H2.lean (via LTS Wiki)
private lemma signature_one : signature 1 = 0 := by
  simp [signature]

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/5412ce70900f7a5b3c66228db4edff1f3ef15089/proofs/oeis-a275345.R2.H2.lean (via LTS Wiki)
private lemma signature_eq_zero_iff {n : ℕ} (hn : 0 < n) : signature n = 0 ↔ n = 1 := by
  constructor
  · intro h
    have hpf : n.primeFactors = ∅ := by
      unfold signature at h
      have hcard := congrArg Multiset.card h
      simp only [Multiset.card_map, Multiset.card_zero] at hcard
      exact Finset.card_eq_zero.mp hcard
    by_contra hne1
    obtain ⟨p, hp, hpd⟩ := Nat.exists_prime_and_dvd hne1
    have hmem : p ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨hp, hpd, hn.ne'⟩
    rw [hpf] at hmem
    simp at hmem
  · rintro rfl
    exact signature_one

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/5412ce70900f7a5b3c66228db4edff1f3ef15089/proofs/oeis-a275345.R2.H2.lean (via LTS Wiki)
private lemma signature_prime_pow {p a : ℕ} (hp : p.Prime) (ha : 1 ≤ a) :
    signature (p ^ a) = {a} := by
  unfold signature
  have ha0 : a ≠ 0 := by omega
  rw [Nat.primeFactors_pow p ha0, hp.primeFactors]
  simp [Nat.Prime.factorization_pow hp]

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/5412ce70900f7a5b3c66228db4edff1f3ef15089/proofs/oeis-a275345.R2.H2.lean (via LTS Wiki)
private lemma signature_mul_of_coprime {a b : ℕ} (ha : a ≠ 0) (hb : b ≠ 0)
    (hcop : Nat.Coprime a b) :
    signature (a * b) = signature a + signature b := by
  unfold signature
  have hdisj : Disjoint a.primeFactors b.primeFactors := by
    rw [Finset.disjoint_left]
    intro p hpa hpb
    have hpp := Nat.prime_of_mem_primeFactors hpa
    have hd : p ∣ Nat.gcd a b :=
      Nat.dvd_gcd (Nat.dvd_of_mem_primeFactors hpa) (Nat.dvd_of_mem_primeFactors hpb)
    rw [hcop.gcd_eq_one] at hd
    exact hpp.not_dvd_one hd
  rw [Nat.primeFactors_mul ha hb, ← Finset.disjUnion_eq_union _ _ hdisj,
    Finset.disjUnion_val, Multiset.map_add]
  congr 1
  · refine Multiset.map_congr rfl fun p hp => ?_
    have hnot : p ∉ b.primeFactors := Finset.disjoint_left.mp hdisj hp
    have hnb : ¬ p ∣ b := fun hd =>
      hnot (Nat.mem_primeFactors.mpr ⟨Nat.prime_of_mem_primeFactors hp, hd, hb⟩)
    rw [Nat.factorization_mul ha hb, Finsupp.add_apply,
      Nat.factorization_eq_zero_of_not_dvd hnb, add_zero]
  · refine Multiset.map_congr rfl fun p hp => ?_
    have hnot : p ∉ a.primeFactors := Finset.disjoint_right.mp hdisj hp
    have hna : ¬ p ∣ a := fun hd =>
      hnot (Nat.mem_primeFactors.mpr ⟨Nat.prime_of_mem_primeFactors hp, hd, ha⟩)
    rw [Nat.factorization_mul ha hb, Finsupp.add_apply,
      Nat.factorization_eq_zero_of_not_dvd hna, zero_add]

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/5412ce70900f7a5b3c66228db4edff1f3ef15089/proofs/oeis-a275345.R2.H2.lean (via LTS Wiki)
private lemma sigPolyVal_empty (j : ℕ) : sigPolyVal 0 j = 1 := by
  simp [sigPolyVal]

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/5412ce70900f7a5b3c66228db4edff1f3ef15089/proofs/oeis-a275345.R2.H2.lean (via LTS Wiki)
private lemma sigPolyVal_singleton (e j : ℕ) : sigPolyVal {e} j = (e + j - 1).choose e := by
  simp [sigPolyVal]

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/5412ce70900f7a5b3c66228db4edff1f3ef15089/proofs/oeis-a275345.R2.H2.lean (via LTS Wiki)
private lemma sigPolyVal_add (s₁ s₂ : Multiset ℕ) (j : ℕ) :
    sigPolyVal (s₁ + s₂) j = sigPolyVal s₁ j * sigPolyVal s₂ j := by
  simp [sigPolyVal, Multiset.map_add, Multiset.prod_add]

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/5412ce70900f7a5b3c66228db4edff1f3ef15089/proofs/oeis-a275345.R2.H2.lean (via LTS Wiki)
private lemma sigPolyVal_zero_of_ne_zero {sig : Multiset ℕ} (hpos : ∀ e ∈ sig, 1 ≤ e)
    (hne : sig ≠ 0) : sigPolyVal sig 0 = 0 := by
  obtain ⟨e, he⟩ := Multiset.exists_mem_of_ne_zero hne
  have he1 : 1 ≤ e := hpos e he
  unfold sigPolyVal
  refine Multiset.prod_eq_zero (Multiset.mem_map.mpr ⟨e, he, ?_⟩)
  exact Nat.choose_eq_zero_of_lt (by omega)

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/5412ce70900f7a5b3c66228db4edff1f3ef15089/proofs/oeis-a275345.R2.H2.lean (via LTS Wiki)
private lemma sigPolyVal_one (sig : Multiset ℕ) : sigPolyVal sig 1 = 1 := by
  unfold sigPolyVal
  have h : sig.map (fun e => (e + 1 - 1).choose e) = sig.map (fun _ => 1) := by
    refine Multiset.map_congr rfl fun e _ => ?_
    simp
  rw [h, Multiset.map_const', Multiset.prod_replicate, one_pow]

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/5412ce70900f7a5b3c66228db4edff1f3ef15089/proofs/oeis-a275345.R2.H2.lean (via LTS Wiki)
private lemma sigPolyVal_pos {sig : Multiset ℕ} {j : ℕ} (hj : 1 ≤ j) :
    1 ≤ sigPolyVal sig j := by
  induction sig using Multiset.induction_on with
  | empty => simp [sigPolyVal]
  | cons e s ih =>
    rw [show e ::ₘ s = {e} + s from rfl, sigPolyVal_add, sigPolyVal_singleton]
    have h1 : 1 ≤ (e + j - 1).choose e := Nat.choose_pos (by omega)
    exact Nat.mul_pos h1 ih

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/5412ce70900f7a5b3c66228db4edff1f3ef15089/proofs/oeis-a275345.R2.H2.lean (via LTS Wiki)
private lemma sigPolyVal_mono {sig : Multiset ℕ} (hpos : ∀ e ∈ sig, 1 ≤ e) :
    Monotone (sigPolyVal sig) := by
  intro j₁ j₂ hj
  induction sig using Multiset.induction_on with
  | empty => simp [sigPolyVal]
  | cons e s ih =>
    have he1 : 1 ≤ e := hpos e (Multiset.mem_cons_self e s)
    have hs : ∀ x ∈ s, 1 ≤ x := fun x hx => hpos x (Multiset.mem_cons_of_mem hx)
    rw [show e ::ₘ s = {e} + s from rfl, sigPolyVal_add, sigPolyVal_add,
      sigPolyVal_singleton, sigPolyVal_singleton]
    exact Nat.mul_le_mul (Nat.choose_le_choose e (by omega)) (ih hs)

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/5412ce70900f7a5b3c66228db4edff1f3ef15089/proofs/oeis-a275345.R2.H2.lean (via LTS Wiki)
private lemma sigPolyVal_two_ge {sig : Multiset ℕ} (hpos : ∀ e ∈ sig, 1 ≤ e) (hne : sig ≠ 0) :
    2 ≤ sigPolyVal sig 2 := by
  obtain ⟨e, he⟩ := Multiset.exists_mem_of_ne_zero hne
  obtain ⟨s, rfl⟩ := Multiset.exists_cons_of_mem he
  have he1 : 1 ≤ e := hpos e (Multiset.mem_cons_self e s)
  rw [show e ::ₘ s = {e} + s from rfl, sigPolyVal_add, sigPolyVal_singleton]
  have h1 : 2 ≤ (e + 2 - 1).choose e := by
    rw [show e + 2 - 1 = e + 1 by omega, Nat.choose_succ_self_right]
    omega
  have h2 : 1 ≤ sigPolyVal s 2 := sigPolyVal_pos (by omega)
  exact le_trans (by omega : 2 ≤ (e + 2 - 1).choose e * 1) (Nat.mul_le_mul_left _ h2)

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/5412ce70900f7a5b3c66228db4edff1f3ef15089/proofs/oeis-a275345.R2.H2.lean (via LTS Wiki)
private lemma choose_le_pow_clean (e j : ℕ) : (e + j - 1).choose e ≤ (j + e) ^ e := by
  have h1 : (e + j - 1).choose e ≤ (e + j - 1) ^ e := by
    have hmul := Nat.descFactorial_eq_factorial_mul_choose (e + j - 1) e
    have hle : (e + j - 1).descFactorial e ≤ (e + j - 1) ^ e := Nat.descFactorial_le_pow _ _
    have hfac : 1 ≤ e.factorial := Nat.factorial_pos e
    nlinarith
  exact le_trans h1 (Nat.pow_le_pow_left (by omega) e)

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/5412ce70900f7a5b3c66228db4edff1f3ef15089/proofs/oeis-a275345.R2.H2.lean (via LTS Wiki)
private lemma sigPolyVal_le_pow (sig : Multiset ℕ) (j : ℕ) :
    sigPolyVal sig j ≤ (j + sig.sum) ^ sig.sum := by
  induction sig using Multiset.induction_on with
  | empty => simp [sigPolyVal]
  | cons e s ih =>
    rw [show e ::ₘ s = {e} + s from rfl, sigPolyVal_add, sigPolyVal_singleton,
      Multiset.sum_add, Multiset.sum_singleton, pow_add]
    have h1 : (e + j - 1).choose e ≤ (j + (e + s.sum)) ^ e :=
      le_trans (choose_le_pow_clean e j) (Nat.pow_le_pow_left (by omega) e)
    have h2 : sigPolyVal s j ≤ (j + (e + s.sum)) ^ s.sum :=
      le_trans ih (Nat.pow_le_pow_left (by omega) s.sum)
    exact Nat.mul_le_mul h1 h2

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/5412ce70900f7a5b3c66228db4edff1f3ef15089/proofs/oeis-a275345.R2.H2.lean (via LTS Wiki)
private lemma sum_choose_hockey (e j : ℕ) :
    ∑ a ∈ Finset.range (e + 1), (a + j - 1).choose a = (e + j).choose e := by
  cases j with
  | zero =>
    rw [Finset.sum_eq_single 0]
    · simp
    · intro a _ ha0
      exact Nat.choose_eq_zero_of_lt (by omega)
    · intro h0
      exact False.elim (h0 (Finset.mem_range.mpr (Nat.succ_pos e)))
  | succ j =>
    induction e with
    | zero => simp
    | succ e ih =>
      rw [Finset.sum_range_succ, ih]
      have h1 : e + 1 + (j + 1) - 1 = e + (j + 1) := by omega
      have h2 : e + 1 + (j + 1) = (e + (j + 1)) + 1 := by omega
      rw [h1, h2, Nat.choose_succ_succ]

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/5412ce70900f7a5b3c66228db4edff1f3ef15089/proofs/oeis-a275345.R2.H2.lean (via LTS Wiki)
private lemma sum_divisors_sigPolyVal {n : ℕ} (hn : 0 < n) (j : ℕ) :
    ∑ d ∈ n.divisors, sigPolyVal (signature d) j = sigPolyVal (signature n) (j + 1) := by
  suffices h : ∀ k : ℕ, ∀ n : ℕ, 0 < n → n.primeFactors.card = k →
      ∑ d ∈ n.divisors, sigPolyVal (signature d) j = sigPolyVal (signature n) (j + 1) by
    exact h n.primeFactors.card n hn rfl
  intro k
  induction k with
  | zero =>
    intro n hn hk
    have hpf : n.primeFactors = ∅ := Finset.card_eq_zero.mp hk
    have hn1 : n = 1 := (signature_eq_zero_iff hn).mp (by simp [signature, hpf])
    subst hn1
    simp [signature_one, sigPolyVal_empty]
  | succ k ih =>
    intro n hn hk
    obtain ⟨p, hp⟩ := Finset.card_pos.mp (by omega : 0 < n.primeFactors.card)
    have hpp : p.Prime := Nat.prime_of_mem_primeFactors hp
    let e := n.factorization p
    have he1 : 1 ≤ e :=
      (hpp.dvd_iff_one_le_factorization hn.ne').mp (Nat.dvd_of_mem_primeFactors hp)
    let m := n / p ^ e
    have hpe_dvd : p ^ e ∣ n := Nat.ordProj_dvd n p
    have hmul : p ^ e * m = n := Nat.mul_div_cancel' hpe_dvd
    have hm_pos : 0 < m := Nat.pos_of_ne_zero fun h0 => by
      rw [h0, mul_zero] at hmul; exact hn.ne' hmul.symm
    have hnot_pm : ¬ p ∣ m := by
      intro hpm
      have hpe1 : p ^ (e + 1) ∣ n := by
        rw [← hmul, pow_succ]
        exact Nat.mul_dvd_mul_left (p ^ e) hpm
      have hle := (hpp.pow_dvd_iff_le_factorization hn.ne').mp hpe1
      dsimp [e] at hle
      omega
    have hcop : Nat.Coprime (p ^ e) m := (hpp.coprime_iff_not_dvd.mpr hnot_pm).pow_left e
    have hm_card : m.primeFactors.card = k := by
      have hpf_eq : n.primeFactors = insert p m.primeFactors := by
        rw [← hmul, Nat.primeFactors_mul (pow_ne_zero e hpp.ne_zero) hm_pos.ne',
          Nat.primeFactors_pow p (by omega), hpp.primeFactors]
        ext x; simp
      have hpnot : p ∉ m.primeFactors := fun hmem =>
        hnot_pm (Nat.dvd_of_mem_primeFactors hmem)
      rw [hpf_eq, Finset.card_insert_of_notMem hpnot] at hk
      omega
    have hdiv_eq :
        n.divisors = ((Finset.range (e + 1)) ×ˢ m.divisors).image (fun x => p ^ x.1 * x.2) := by
      ext d
      simp only [Nat.mem_divisors, Finset.mem_image, Finset.mem_product, Finset.mem_range]
      constructor
      · rintro ⟨hdn, _⟩
        have hd0 : d ≠ 0 := fun h0 => by rw [h0, zero_dvd_iff] at hdn; exact hn.ne' hdn
        let a := d.factorization p
        have ha_le : a ≤ e := Nat.factorization_le_iff_dvd hd0 hn.ne' |>.mpr hdn p
        let d2 := d / p ^ a
        have hda_mul : p ^ a * d2 = d := Nat.mul_div_cancel' (Nat.ordProj_dvd d p)
        have hd2_dvd : d2 ∣ m := by
          have hcop_d2 : Nat.Coprime d2 (p ^ e) := by
            have hnot : ¬ p ∣ d2 := by
              intro hpd2
              have hpa1 : p ^ (a + 1) ∣ d := by
                rw [← hda_mul, pow_succ]
                exact Nat.mul_dvd_mul_left (p ^ a) hpd2
              have hle := (hpp.pow_dvd_iff_le_factorization hd0).mp hpa1
              dsimp [a] at hle; omega
            exact ((hpp.coprime_iff_not_dvd.mpr hnot).pow_left e).symm
          have hd2_n : d2 ∣ p ^ e * m := by
            rw [hmul]
            exact dvd_trans (by rw [← hda_mul]; exact dvd_mul_left d2 (p ^ a)) hdn
          exact hcop_d2.dvd_of_dvd_mul_left hd2_n
        exact ⟨(a, d2), ⟨by omega, hd2_dvd, hm_pos.ne'⟩, hda_mul⟩
      · rintro ⟨⟨a, d2⟩, ⟨ha, hd2m, _⟩, rfl⟩
        refine ⟨?_, hn.ne'⟩
        rw [← hmul]
        exact mul_dvd_mul (pow_dvd_pow p (by omega)) hd2m
    have hinj : Set.InjOn (fun x : ℕ × ℕ => p ^ x.1 * x.2)
        (((Finset.range (e + 1)) ×ˢ m.divisors : Finset (ℕ × ℕ)) : Set (ℕ × ℕ)) := by
      intro ⟨a₁, d₁⟩ h₁ ⟨a₂, d₂⟩ h₂ heq
      dsimp only at heq
      have hd1m : d₁ ∣ m := (Nat.mem_divisors.mp (Finset.mem_product.mp h₁).2).1
      have hd2m : d₂ ∣ m := (Nat.mem_divisors.mp (Finset.mem_product.mp h₂).2).1
      have hd1_0 : d₁ ≠ 0 := fun h0 => by rw [h0, zero_dvd_iff] at hd1m; exact hm_pos.ne' hd1m
      have hd2_0 : d₂ ≠ 0 := fun h0 => by rw [h0, zero_dvd_iff] at hd2m; exact hm_pos.ne' hd2m
      have hnp1 : ¬ p ∣ d₁ := fun hp1 => hnot_pm (dvd_trans hp1 hd1m)
      have hnp2 : ¬ p ∣ d₂ := fun hp2 => hnot_pm (dvd_trans hp2 hd2m)
      have ha_eq : a₁ = a₂ := by
        have hfac := congrArg (fun x => x.factorization p) heq
        rw [Nat.factorization_mul (pow_ne_zero a₁ hpp.ne_zero) hd1_0,
          Nat.factorization_mul (pow_ne_zero a₂ hpp.ne_zero) hd2_0,
          Finsupp.add_apply, Finsupp.add_apply,
          Nat.Prime.factorization_pow hpp, Nat.Prime.factorization_pow hpp,
          Finsupp.single_eq_same, Finsupp.single_eq_same,
          Nat.factorization_eq_zero_of_not_dvd hnp1,
          Nat.factorization_eq_zero_of_not_dvd hnp2, add_zero, add_zero] at hfac
        exact hfac
      subst ha_eq
      exact Prod.ext rfl (Nat.eq_of_mul_eq_mul_left (pow_pos hpp.pos a₁) heq)
    rw [hdiv_eq, Finset.sum_image (f := fun d => sigPolyVal (signature d) j) hinj,
      Finset.sum_product]
    have hsplit :
        (∑ a ∈ Finset.range (e + 1), ∑ d2 ∈ m.divisors, sigPolyVal (signature (p ^ a * d2)) j) =
        (∑ a ∈ Finset.range (e + 1), (a + j - 1).choose a) *
          (∑ d2 ∈ m.divisors, sigPolyVal (signature d2) j) := by
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun a ha => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun d2 hd2 => ?_
      have hd2m : d2 ∣ m := (Nat.mem_divisors.mp hd2).1
      have hd2_0 : d2 ≠ 0 := fun h0 => by rw [h0, zero_dvd_iff] at hd2m; exact hm_pos.ne' hd2m
      have hcop_ad2 : Nat.Coprime (p ^ a) d2 :=
        (hcop.coprime_dvd_left (pow_dvd_pow p (by have := Finset.mem_range.mp ha; omega))).coprime_dvd_right hd2m
      rw [signature_mul_of_coprime (pow_ne_zero a hpp.ne_zero) hd2_0 hcop_ad2, sigPolyVal_add]
      congr 1
      cases a with
      | zero => simp [signature_one, sigPolyVal_empty]
      | succ a =>
        rw [signature_prime_pow hpp (Nat.succ_pos a), sigPolyVal_singleton]
    rw [hsplit, sum_choose_hockey e j, ih m hm_pos hm_card, ← hmul,
      signature_mul_of_coprime (pow_ne_zero e hpp.ne_zero) hm_pos.ne' hcop,
      sigPolyVal_add, signature_prime_pow hpp he1, sigPolyVal_singleton]
    simp

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/5412ce70900f7a5b3c66228db4edff1f3ef15089/proofs/oeis-a275345.R2.H2.lean (via LTS Wiki)
private lemma summable_add_pow_mul_geom (S K : ℕ) {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) :
    Summable (fun j : ℕ => ((j + S : ℕ) : ℝ) ^ K * r ^ j) := by
  have hbase0 : Summable (fun j : ℕ => (j : ℝ) ^ K * r ^ j) :=
    summable_pow_mul_geometric_of_norm_lt_one K (by rwa [Real.norm_of_nonneg hr0])
  have hbase : Summable (fun j : ℕ => ((j + S : ℕ) : ℝ) ^ K * r ^ (j + S)) :=
    (summable_nat_add_iff S).mpr hbase0
  by_cases hr_eq : r = 0
  · subst hr_eq
    refine summable_of_ne_finset_zero (s := {0}) fun j hj => ?_
    have hj0 : j ≠ 0 := by simpa using hj
    simp [zero_pow hj0]
  · have hmul := hbase.mul_right ((r ^ S)⁻¹)
    refine hmul.congr fun j => ?_
    rw [pow_add]
    have hne : r ^ S ≠ 0 := pow_ne_zero S hr_eq
    field_simp

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/5412ce70900f7a5b3c66228db4edff1f3ef15089/proofs/oeis-a275345.R2.H2.lean (via LTS Wiki)
private lemma summable_sigPolyVal_norm (sig : Multiset ℕ) {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) :
    Summable (fun j : ℕ => (sigPolyVal sig j : ℝ) * r ^ j) := by
  have hbound := summable_add_pow_mul_geom sig.sum sig.sum hr0 hr1
  refine Summable.of_nonneg_of_le (fun j => by positivity) (fun j => ?_) hbound
  refine mul_le_mul_of_nonneg_right ?_ (pow_nonneg hr0 j)
  exact_mod_cast sigPolyVal_le_pow sig j

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/5412ce70900f7a5b3c66228db4edff1f3ef15089/proofs/oeis-a275345.R2.H2.lean (via LTS Wiki)
private lemma summable_sigPolyVal_complex (sig : Multiset ℕ) {u : ℂ} (hu : ‖u‖ < 1) :
    Summable (fun j : ℕ => (sigPolyVal sig j : ℂ) * u ^ j) := by
  refine Summable.of_norm ?_
  have h := summable_sigPolyVal_norm sig (norm_nonneg u) hu
  refine h.congr fun j => ?_
  simp [norm_pow]

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/5412ce70900f7a5b3c66228db4edff1f3ef15089/proofs/oeis-a275345.R2.H2.lean (via LTS Wiki)
private noncomputable def FC (sig : Multiset ℕ) (u : ℂ) : ℂ :=
  (1 - u) * ∑' j : ℕ, (sigPolyVal sig j : ℂ) * u ^ j

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/5412ce70900f7a5b3c66228db4edff1f3ef15089/proofs/oeis-a275345.R2.H2.lean (via LTS Wiki)
private lemma FC_empty {u : ℂ} (hu : ‖u‖ < 1) : FC 0 u = 1 := by
  unfold FC
  simp only [sigPolyVal_empty, Nat.cast_one, one_mul]
  rw [tsum_geometric_of_norm_lt_one hu]
  have hne : (1 : ℂ) - u ≠ 0 := by
    intro h
    have : u = 1 := sub_eq_zero.mp h |>.symm
    rw [this, norm_one] at hu
    linarith
  field_simp

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/5412ce70900f7a5b3c66228db4edff1f3ef15089/proofs/oeis-a275345.R2.H2.lean (via LTS Wiki)
private lemma sum_divisors_FC {n : ℕ} (hn : 2 ≤ n) {u : ℂ} (hu0 : u ≠ 0) (hu1 : ‖u‖ < 1) :
    ∑ d ∈ n.divisors, FC (signature d) u = u⁻¹ * FC (signature n) u := by
  have hn_pos : 0 < n := by omega
  have hs : ∀ d ∈ n.divisors, Summable (fun j : ℕ => (sigPolyVal (signature d) j : ℂ) * u ^ j) :=
    fun d _ => summable_sigPolyVal_complex (signature d) hu1
  unfold FC
  rw [← Finset.mul_sum, ← Summable.tsum_finsetSum hs]
  have hinner :
      (∑' j : ℕ, ∑ d ∈ n.divisors, (sigPolyVal (signature d) j : ℂ) * u ^ j) =
        ∑' j : ℕ, (sigPolyVal (signature n) (j + 1) : ℂ) * u ^ j := by
    refine tsum_congr fun j => ?_
    rw [← Finset.sum_mul]
    congr 1
    exact_mod_cast sum_divisors_sigPolyVal hn_pos j
  rw [hinner]
  have hshift :
      (∑' j : ℕ, (sigPolyVal (signature n) j : ℂ) * u ^ j) =
        u * ∑' j : ℕ, (sigPolyVal (signature n) (j + 1) : ℂ) * u ^ j := by
    have hsum := summable_sigPolyVal_complex (signature n) hu1
    rw [hsum.tsum_eq_zero_add]
    have hne : signature n ≠ 0 := by
      intro h0
      have := (signature_eq_zero_iff hn_pos).mp h0
      omega
    have h0 : sigPolyVal (signature n) 0 = 0 := sigPolyVal_zero_of_ne_zero (fun _ => signature_pos) hne
    simp only [h0, Nat.cast_zero, zero_mul, zero_add]
    rw [← tsum_mul_left]
    refine tsum_congr fun j => ?_
    rw [pow_succ']
    ring
  rw [hshift]
  field_simp

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/5412ce70900f7a5b3c66228db4edff1f3ef15089/proofs/oeis-a275345.R2.H2.lean (via LTS Wiki)
private def sigDiff (sig : Multiset ℕ) (j : ℕ) : ℕ :=
  sigPolyVal sig (j + 1) - sigPolyVal sig j

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/5412ce70900f7a5b3c66228db4edff1f3ef15089/proofs/oeis-a275345.R2.H2.lean (via LTS Wiki)
private lemma sigDiff_le (sig : Multiset ℕ) (j : ℕ) : sigDiff sig j ≤ sigPolyVal sig (j + 1) :=
  Nat.sub_le _ _

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/5412ce70900f7a5b3c66228db4edff1f3ef15089/proofs/oeis-a275345.R2.H2.lean (via LTS Wiki)
private lemma sigDiff_zero {sig : Multiset ℕ} (hpos : ∀ e ∈ sig, 1 ≤ e) (hne : sig ≠ 0) :
    sigDiff sig 0 = 1 := by
  unfold sigDiff
  rw [sigPolyVal_one, sigPolyVal_zero_of_ne_zero hpos hne]

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/5412ce70900f7a5b3c66228db4edff1f3ef15089/proofs/oeis-a275345.R2.H2.lean (via LTS Wiki)
private lemma sigDiff_one_ge {sig : Multiset ℕ} (hpos : ∀ e ∈ sig, 1 ≤ e) (hne : sig ≠ 0) :
    1 ≤ sigDiff sig 1 := by
  change 1 ≤ sigPolyVal sig 2 - sigPolyVal sig 1
  have h2 := sigPolyVal_two_ge hpos hne
  rw [sigPolyVal_one]
  omega

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/5412ce70900f7a5b3c66228db4edff1f3ef15089/proofs/oeis-a275345.R2.H2.lean (via LTS Wiki)
private noncomputable def HR (sig : Multiset ℕ) (t : ℝ) : ℝ :=
  ∑' j : ℕ, (sigDiff sig j : ℝ) * t ^ (j + 2)

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/5412ce70900f7a5b3c66228db4edff1f3ef15089/proofs/oeis-a275345.R2.H2.lean (via LTS Wiki)
private noncomputable def HC (sig : Multiset ℕ) (u : ℂ) : ℂ :=
  ∑' j : ℕ, (sigDiff sig j : ℂ) * u ^ (j + 2)

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/5412ce70900f7a5b3c66228db4edff1f3ef15089/proofs/oeis-a275345.R2.H2.lean (via LTS Wiki)
private lemma summable_sigDiff_real (sig : Multiset ℕ) {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) :
    Summable (fun j : ℕ => (sigDiff sig j : ℝ) * r ^ (j + 2)) := by
  have h1 := (summable_nat_add_iff 1).mpr (summable_sigPolyVal_norm sig hr0 hr1)
  have h2 : Summable (fun j : ℕ => (sigPolyVal sig (j + 1) : ℝ) * r ^ (j + 2)) := by
    have := h1.mul_right r
    refine this.congr fun j => ?_
    rw [pow_succ (a := r) (n := j + 1)]
    ring
  refine Summable.of_nonneg_of_le (fun j => by positivity) (fun j => ?_) h2
  refine mul_le_mul_of_nonneg_right ?_ (pow_nonneg hr0 _)
  exact_mod_cast sigDiff_le sig j

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/5412ce70900f7a5b3c66228db4edff1f3ef15089/proofs/oeis-a275345.R2.H2.lean (via LTS Wiki)
private lemma summable_sigDiff_complex (sig : Multiset ℕ) {u : ℂ} (hu : ‖u‖ < 1) :
    Summable (fun j : ℕ => (sigDiff sig j : ℂ) * u ^ (j + 2)) := by
  refine Summable.of_norm ?_
  have h := summable_sigDiff_real sig (norm_nonneg u) hu
  refine h.congr fun j => ?_
  simp [norm_pow]

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/5412ce70900f7a5b3c66228db4edff1f3ef15089/proofs/oeis-a275345.R2.H2.lean (via LTS Wiki)
private lemma HC_eq_mul_FC {sig : Multiset ℕ} (hpos : ∀ e ∈ sig, 1 ≤ e) (hne : sig ≠ 0)
    {u : ℂ} (hu : ‖u‖ < 1) :
    HC sig u = u * FC sig u := by
  have hsum := summable_sigPolyVal_complex sig hu
  have hsum1 : Summable (fun j : ℕ => (sigPolyVal sig (j + 1) : ℂ) * u ^ (j + 1)) :=
    (summable_nat_add_iff 1).mpr hsum
  have hsum2 : Summable (fun j : ℕ => (sigPolyVal sig j : ℂ) * u ^ (j + 1)) := by
    have := hsum.mul_right u
    refine this.congr fun j => ?_
    rw [pow_succ]; ring
  have hP0 : sigPolyVal sig 0 = 0 := sigPolyVal_zero_of_ne_zero hpos hne
  have hFC_diff :
      FC sig u = ∑' j : ℕ, (sigDiff sig j : ℂ) * u ^ (j + 1) := by
    unfold FC
    rw [sub_mul, one_mul, ← tsum_mul_left]
    have hmul : (∑' j : ℕ, u * ((sigPolyVal sig j : ℂ) * u ^ j)) =
        ∑' j : ℕ, (sigPolyVal sig j : ℂ) * u ^ (j + 1) := by
      refine tsum_congr fun j => ?_; rw [pow_succ]; ring
    rw [hmul, hsum.tsum_eq_zero_add]
    simp only [hP0, Nat.cast_zero, zero_mul, zero_add]
    rw [← hsum1.tsum_sub hsum2]
    refine tsum_congr fun j => ?_
    have hmono : sigPolyVal sig j ≤ sigPolyVal sig (j + 1) := sigPolyVal_mono hpos (Nat.le_succ j)
    have hcast : (sigDiff sig j : ℂ) = (sigPolyVal sig (j + 1) : ℂ) - (sigPolyVal sig j : ℂ) := by
      unfold sigDiff
      exact Nat.cast_sub hmono
    rw [hcast]
    ring
  rw [hFC_diff, ← tsum_mul_left]
  unfold HC
  refine tsum_congr fun j => ?_
  rw [pow_succ]
  ring

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/5412ce70900f7a5b3c66228db4edff1f3ef15089/proofs/oeis-a275345.R2.H2.lean (via LTS Wiki)
private lemma HC_ofReal (sig : Multiset ℕ) (t : ℝ) : HC sig (t : ℂ) = (HR sig t : ℂ) := by
  unfold HC HR
  rw [Complex.ofReal_tsum]
  refine tsum_congr fun j => ?_
  simp

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/5412ce70900f7a5b3c66228db4edff1f3ef15089/proofs/oeis-a275345.R2.H2.lean (via LTS Wiki)
private lemma norm_HC_le_HR (sig : Multiset ℕ) {u : ℂ} (hu : ‖u‖ < 1) :
    ‖HC sig u‖ ≤ HR sig ‖u‖ := by
  unfold HC HR
  have h := norm_tsum_le_tsum_norm (summable_sigDiff_complex sig hu).norm
  refine le_trans h (le_of_eq (tsum_congr fun j => ?_))
  simp [norm_pow]

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/5412ce70900f7a5b3c66228db4edff1f3ef15089/proofs/oeis-a275345.R2.H2.lean (via LTS Wiki)
private lemma HR_zero (sig : Multiset ℕ) : HR sig 0 = 0 := by
  unfold HR
  simp

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/5412ce70900f7a5b3c66228db4edff1f3ef15089/proofs/oeis-a275345.R2.H2.lean (via LTS Wiki)
private lemma HR_strictMono {sig : Multiset ℕ} (hpos : ∀ e ∈ sig, 1 ≤ e) (hne : sig ≠ 0)
    {t₁ t₂ : ℝ} (h0 : 0 ≤ t₁) (hlt : t₁ < t₂) (h2 : t₂ < 1) :
    HR sig t₁ < HR sig t₂ := by
  have hs1 := summable_sigDiff_real sig h0 (lt_trans hlt h2)
  have hs2 := summable_sigDiff_real sig (le_trans h0 (le_of_lt hlt)) h2
  unfold HR
  refine Summable.tsum_lt_tsum (i := 0) (fun j => ?_) ?_ hs1 hs2
  · refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
    exact pow_le_pow_left₀ h0 (le_of_lt hlt) (j + 2)
  · rw [sigDiff_zero hpos hne]
    simp only [Nat.cast_one, one_mul, zero_add]
    exact pow_lt_pow_left₀ hlt h0 (by norm_num)

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/5412ce70900f7a5b3c66228db4edff1f3ef15089/proofs/oeis-a275345.R2.H2.lean (via LTS Wiki)
private lemma HR_four_fifths_gt_one {sig : Multiset ℕ} (hpos : ∀ e ∈ sig, 1 ≤ e) (hne : sig ≠ 0) :
    1 < HR sig (4 / 5) := by
  have hs := summable_sigDiff_real sig (by norm_num : (0 : ℝ) ≤ 4 / 5) (by norm_num : (4 / 5 : ℝ) < 1)
  have hge :
      (∑ j ∈ Finset.range 2, (sigDiff sig j : ℝ) * (4 / 5 : ℝ) ^ (j + 2)) ≤ HR sig (4 / 5) :=
    hs.sum_le_tsum (Finset.range 2) fun j _ => by positivity
  have h0 : sigDiff sig 0 = 1 := sigDiff_zero hpos hne
  have h1 : (1 : ℝ) ≤ (sigDiff sig 1 : ℝ) := by exact_mod_cast sigDiff_one_ge hpos hne
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add, h0] at hge
  norm_num at hge ⊢
  nlinarith

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/5412ce70900f7a5b3c66228db4edff1f3ef15089/proofs/oeis-a275345.R2.H2.lean (via LTS Wiki)
private lemma HR_continuousOn (sig : Multiset ℕ) :
    ContinuousOn (HR sig) (Set.Icc (0 : ℝ) (4 / 5)) := by
  have hbound : Summable (fun j : ℕ => (sigDiff sig j : ℝ) * (4 / 5 : ℝ) ^ (j + 2)) :=
    summable_sigDiff_real sig (by norm_num) (by norm_num)
  have hcont : Continuous (fun x : Set.Icc (0 : ℝ) (4 / 5) => HR sig x.val) := by
    unfold HR
    refine continuous_tsum (fun j => ?_) hbound (fun j x => ?_)
    · exact continuous_const.mul (continuous_subtype_val.pow (j + 2))
    · rw [Real.norm_of_nonneg (mul_nonneg (Nat.cast_nonneg _) (pow_nonneg x.property.1 _))]
      refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
      exact pow_le_pow_left₀ x.property.1 x.property.2 (j + 2)
  exact continuousOn_iff_continuous_domRestrict.mpr hcont

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/5412ce70900f7a5b3c66228db4edff1f3ef15089/proofs/oeis-a275345.R2.H2.lean (via LTS Wiki)
private lemma exists_unique_HR_root {sig : Multiset ℕ} (hpos : ∀ e ∈ sig, 1 ≤ e) (hne : sig ≠ 0) :
    ∃! u : ℝ, 0 < u ∧ u < 1 ∧ HR sig u = 1 := by
  have hmem : (1 : ℝ) ∈ Set.Icc (HR sig 0) (HR sig (4 / 5)) := by
    rw [HR_zero]
    exact ⟨by norm_num, le_of_lt (HR_four_fifths_gt_one hpos hne)⟩
  obtain ⟨u, huIcc, huEq⟩ :=
    intermediate_value_Icc (by norm_num : (0 : ℝ) ≤ 4 / 5) (HR_continuousOn sig) hmem
  have hu_pos : 0 < u := by
    rcases eq_or_lt_of_le huIcc.1 with rfl | hlt
    · rw [HR_zero] at huEq; norm_num at huEq
    · exact hlt
  have hu_lt1 : u < 1 := lt_of_le_of_lt huIcc.2 (by norm_num)
  refine ⟨u, ⟨hu_pos, hu_lt1, huEq⟩, ?_⟩
  rintro v ⟨hv0, hv1, hvEq⟩
  rcases lt_trichotomy v u with hlt | heq | hgt
  · have := HR_strictMono hpos hne (le_of_lt hv0) hlt hu_lt1
    linarith
  · exact heq
  · have := HR_strictMono hpos hne (le_of_lt hu_pos) hgt hv1
    linarith

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/5412ce70900f7a5b3c66228db4edff1f3ef15089/proofs/oeis-a275345.R2.H2.lean (via LTS Wiki)
private lemma tsum_sigPolyVal_of_HR_eq_one {sig : Multiset ℕ} (hpos : ∀ e ∈ sig, 1 ≤ e)
    (hne : sig ≠ 0) {u : ℝ} (hu0 : 0 < u) (hu1 : u < 1) (hHR : HR sig u = 1) :
    (∑' j : ℕ, (sigPolyVal sig j : ℝ) * u ^ j) = (u * (1 - u))⁻¹ := by
  have hunorm : ‖(u : ℂ)‖ < 1 := by
    rw [Complex.norm_real, Real.norm_of_nonneg (le_of_lt hu0)]
    exact hu1
  have hC := HC_eq_mul_FC hpos hne hunorm
  rw [HC_ofReal, hHR] at hC
  unfold FC at hC
  have htsum_cast :
      (∑' j : ℕ, (sigPolyVal sig j : ℂ) * (u : ℂ) ^ j) =
        ((∑' j : ℕ, (sigPolyVal sig j : ℝ) * u ^ j : ℝ) : ℂ) := by
    rw [Complex.ofReal_tsum]
    refine tsum_congr fun j => ?_
    simp
  rw [htsum_cast] at hC
  have hR : (1 : ℝ) = u * ((1 - u) * ∑' j : ℕ, (sigPolyVal sig j : ℝ) * u ^ j) := by
    exact_mod_cast hC
  have hu_ne : u ≠ 0 := ne_of_gt hu0
  have h1u_ne : 1 - u ≠ 0 := by linarith
  field_simp at hR ⊢
  linarith

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/5412ce70900f7a5b3c66228db4edff1f3ef15089/proofs/oeis-a275345.R2.H2.lean (via LTS Wiki)
private lemma mem_spectrum_matrix_iff {N : ℕ} (A : Matrix (Fin N) (Fin N) ℂ) (μ : ℂ) :
    μ ∈ spectrum ℂ A ↔ ∃ v : Fin N → ℂ, v ≠ 0 ∧ A.mulVec v = μ • v := by
  rw [spectrum.mem_iff, Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero, not_not,
    ← Matrix.exists_mulVec_eq_zero_iff]
  constructor <;> rintro ⟨v, hv, hmul⟩ <;> refine ⟨v, hv, ?_⟩
  · have h1 : (algebraMap ℂ (Matrix (Fin N) (Fin N) ℂ) μ - A).mulVec v = μ • v - A.mulVec v := by
      rw [Matrix.sub_mulVec, Algebra.algebraMap_eq_smul_one, Matrix.smul_mulVec, Matrix.one_mulVec]
    rw [h1, sub_eq_zero] at hmul
    exact hmul.symm
  · rw [Matrix.sub_mulVec, Algebra.algebraMap_eq_smul_one, Matrix.smul_mulVec, Matrix.one_mulVec,
      hmul, sub_self]

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/5412ce70900f7a5b3c66228db4edff1f3ef15089/proofs/oeis-a275345.R2.H2.lean (via LTS Wiki)
private lemma B_mulVec_zero {N : ℕ} (hN : 2 ≤ N) (v : Fin N → ℂ) :
    (B N).mulVec v ⟨0, by omega⟩ = v ⟨0, by omega⟩ + v ⟨N - 1, by omega⟩ := by
  rw [Matrix.mulVec, dotProduct]
  have h1 :
      ∑ j : Fin N, B N ⟨0, by omega⟩ j * v j =
        ∑ j : Fin N,
          if j = ⟨0, by omega⟩ then v ⟨0, by omega⟩
          else if j = ⟨N - 1, by omega⟩ then v ⟨N - 1, by omega⟩
          else 0 := by
    refine Finset.sum_congr rfl fun j _ => ?_
    unfold B
    by_cases hjN : j.val + 1 = N
    · have hj_eq : j = ⟨N - 1, by omega⟩ := Fin.ext (by dsimp; omega)
      have hj_ne0 : j ≠ ⟨0, by omega⟩ := fun h => by
        have hv := congrArg Fin.val h; dsimp at hv; omega
      rw [if_pos hjN, if_pos rfl, one_mul, if_neg hj_ne0, if_pos hj_eq, hj_eq]
    · by_cases hj0 : j.val = 0
      · have hj_eq : j = ⟨0, by omega⟩ := Fin.ext hj0
        have hdvd1 : j.val + 1 ∣ 1 := by rw [hj0]
        rw [if_neg hjN, if_pos hdvd1, one_mul, if_pos hj_eq, hj_eq]
      · have hj_ne0 : j ≠ ⟨0, by omega⟩ := fun h => hj0 (congrArg Fin.val h)
        have hj_neN : j ≠ ⟨N - 1, by omega⟩ := fun h => hjN (by
          have hv := congrArg Fin.val h; dsimp at hv; omega)
        have hndvd : ¬ (j.val + 1 ∣ 1) := by
          intro h; have := Nat.le_of_dvd (by omega) h; omega
        rw [if_neg hjN, if_neg hndvd, zero_mul, if_neg hj_ne0, if_neg hj_neN]
  rw [h1]
  have hne : (⟨0, by omega⟩ : Fin N) ≠ ⟨N - 1, by omega⟩ := by
    intro h; have := congrArg Fin.val h; dsimp at this; omega
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (⟨0, by omega⟩ : Fin N))]
  simp only [ite_true]
  congr 1
  rw [Finset.sum_eq_single_of_mem ⟨N - 1, by omega⟩
    (Finset.mem_erase.mpr ⟨hne.symm, Finset.mem_univ _⟩)]
  · simp [hne.symm]
  · intro j hj hneN
    have hne0 : j ≠ ⟨0, by omega⟩ := (Finset.mem_erase.mp hj).1
    simp [hne0, hneN]

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/5412ce70900f7a5b3c66228db4edff1f3ef15089/proofs/oeis-a275345.R2.H2.lean (via LTS Wiki)
private def vNat {N : ℕ} (v : Fin N → ℂ) (d : ℕ) : ℂ :=
  if h : 1 ≤ d ∧ d ≤ N then v ⟨d - 1, by omega⟩ else 0

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/5412ce70900f7a5b3c66228db4edff1f3ef15089/proofs/oeis-a275345.R2.H2.lean (via LTS Wiki)
private lemma vNat_of_fin {N : ℕ} (v : Fin N → ℂ) (j : Fin N) : vNat v (j.val + 1) = v j := by
  unfold vNat
  rw [dif_pos ⟨Nat.succ_pos _, j.isLt⟩]
  congr 1

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/5412ce70900f7a5b3c66228db4edff1f3ef15089/proofs/oeis-a275345.R2.H2.lean (via LTS Wiki)
private lemma B_mulVec_pos {N : ℕ} (v : Fin N → ℂ) (i : Fin N) (hi : 0 < i.val) :
    (B N).mulVec v i = ∑ d ∈ (i.val + 1).divisors.erase N, vNat v d := by
  rw [Matrix.mulVec, dotProduct]
  have h1 :
      ∑ j : Fin N, B N i j * v j =
        ∑ j ∈ Finset.univ.filter (fun j : Fin N => j.val + 1 ≠ N ∧ j.val + 1 ∣ i.val + 1), v j := by
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun j _ => ?_
    unfold B
    by_cases hjN : j.val + 1 = N
    · have hi0 : i.val ≠ 0 := by omega
      simp [hjN, hi0]
    · by_cases hdvd : j.val + 1 ∣ i.val + 1
      · simp [hjN, hdvd]
      · simp [hjN, hdvd]
  rw [h1]
  have hbij :
      (Finset.univ.filter (fun j : Fin N => j.val + 1 ≠ N ∧ j.val + 1 ∣ i.val + 1)).image
        (fun j : Fin N => j.val + 1) = (i.val + 1).divisors.erase N := by
    ext d
    simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and,
      Finset.mem_erase, Nat.mem_divisors]
    constructor
    · rintro ⟨j, ⟨hjN, hdvd⟩, rfl⟩
      exact ⟨hjN, hdvd, Nat.succ_ne_zero _⟩
    · rintro ⟨hdN, hdvd, _⟩
      have hdpos : 0 < d := Nat.pos_of_ne_zero fun h0 => by
        rw [h0, zero_dvd_iff] at hdvd; exact Nat.succ_ne_zero _ hdvd
      have hdle : d ≤ i.val + 1 := Nat.le_of_dvd (Nat.succ_pos _) hdvd
      have hdlt : d - 1 < N := by omega
      have hd_sub : d - 1 + 1 = d := Nat.sub_add_cancel hdpos
      exact ⟨⟨d - 1, hdlt⟩, ⟨by dsimp; omega, by dsimp; rwa [hd_sub]⟩, by dsimp; exact hd_sub⟩
  have hinj : Set.InjOn (fun j : Fin N => j.val + 1)
      ((Finset.univ.filter (fun j : Fin N => j.val + 1 ≠ N ∧ j.val + 1 ∣ i.val + 1) : Finset (Fin N)) :
        Set (Fin N)) := by
    intro j₁ _ j₂ _ heq
    dsimp only at heq
    exact Fin.ext (by omega)
  rw [← hbij, Finset.sum_image (f := vNat v) hinj]
  refine Finset.sum_congr rfl fun j _ => (vNat_of_fin v j).symm

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/5412ce70900f7a5b3c66228db4edff1f3ef15089/proofs/oeis-a275345.R2.H2.lean (via LTS Wiki)
private lemma b_one : OMA.S_oeis_a275345.b 1 = 1 := by
  have hB1 : B 1 = 1 := by
    ext i j
    fin_cases i; fin_cases j
    simp [B]
  have hspec : spectrum ℂ (B 1) = {1} := by
    ext μ
    rw [mem_spectrum_matrix_iff, Set.mem_singleton_iff, hB1]
    constructor
    · rintro ⟨v, hv, hmul⟩
      rw [Matrix.one_mulVec] at hmul
      have hv0 : v 0 ≠ 0 := fun h0 => hv (funext fun i => by fin_cases i; exact h0)
      have h0 := congrFun hmul 0
      simp only [Pi.smul_apply, smul_eq_mul] at h0
      exact (mul_right_cancel₀ hv0 (by rw [one_mul]; exact h0)).symm
    · rintro rfl
      refine ⟨fun _ => 1, fun h => one_ne_zero (congrFun h 0), ?_⟩
      rw [Matrix.one_mulVec, one_smul]
  unfold OMA.S_oeis_a275345.b spectralRadius
  rw [hspec]
  simp

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/5412ce70900f7a5b3c66228db4edff1f3ef15089/proofs/oeis-a275345.R2.H2.lean (via LTS Wiki)
private lemma b_eq_inv_of_HR_eq_one {N : ℕ} (hN : 2 ≤ N) {u : ℝ} (hu0 : 0 < u) (hu1 : u < 1)
    (hHR : HR (signature N) u = 1) :
    OMA.S_oeis_a275345.b N = u⁻¹ := by
  have hN_pos : 0 < N := by omega
  have hsig_ne : signature N ≠ 0 := by
    intro h0; have := (signature_eq_zero_iff hN_pos).mp h0; omega
  have hsig_pos : ∀ e ∈ signature N, 1 ≤ e := fun _ => signature_pos
  have huC_norm : ‖(u : ℂ)‖ < 1 := by
    rw [Complex.norm_real, Real.norm_of_nonneg (le_of_lt hu0)]
    exact hu1
  have huC_ne : (u : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ne_of_gt hu0)

  have hmem : ((u⁻¹ : ℝ) : ℂ) ∈ spectrum ℂ (B N) := by
    rw [mem_spectrum_matrix_iff]
    let v : Fin N → ℂ := fun i =>
      if i.val + 1 = N then ((u⁻¹ - 1 : ℝ) : ℂ) else FC (signature (i.val + 1)) (u : ℂ)
    have hv0 : v ⟨0, by omega⟩ = 1 := by
      dsimp [v]
      have h0N : (0 : ℕ) + 1 ≠ N := by omega
      rw [if_neg h0N, signature_one, FC_empty huC_norm]
    refine ⟨v, fun h0 => one_ne_zero (hv0.symm.trans (congrFun h0 ⟨0, by omega⟩)), ?_⟩
    funext i
    simp only [Pi.smul_apply, smul_eq_mul]
    by_cases hi0 : i.val = 0
    · have hi_eq : i = ⟨0, by omega⟩ := Fin.ext hi0
      subst hi_eq
      rw [B_mulVec_zero hN v, hv0]
      have hvN : v ⟨N - 1, by omega⟩ = ((u⁻¹ - 1 : ℝ) : ℂ) := by
        dsimp [v]; rw [if_pos (by omega)]
      rw [hvN]
      push_cast; ring
    · have hi_pos : 0 < i.val := Nat.pos_of_ne_zero hi0
      rw [B_mulVec_pos v i hi_pos]
      have hvNat_eq : ∀ d ∈ (i.val + 1).divisors.erase N,
          vNat v d = FC (signature d) (u : ℂ) := by
        intro d hd
        have hdN : d ≠ N := (Finset.mem_erase.mp hd).1
        have hddvd : d ∣ i.val + 1 := (Nat.mem_divisors.mp (Finset.mem_erase.mp hd).2).1
        have hdpos : 1 ≤ d := Nat.pos_of_ne_zero fun h0 => by
          rw [h0, zero_dvd_iff] at hddvd; exact Nat.succ_ne_zero _ hddvd
        have hdle : d ≤ i.val + 1 := Nat.le_of_dvd (Nat.succ_pos _) hddvd
        have hdleN : d ≤ N := le_trans hdle i.isLt
        unfold vNat
        rw [dif_pos ⟨hdpos, hdleN⟩]
        dsimp [v]
        have hsub : d - 1 + 1 = d := Nat.sub_add_cancel hdpos
        rw [hsub, if_neg hdN]
      rw [Finset.sum_congr rfl hvNat_eq]
      by_cases hiN : i.val + 1 = N
      · have hNmem : N ∈ N.divisors := Nat.mem_divisors.mpr ⟨dvd_rfl, hN_pos.ne'⟩
        rw [hiN]
        have hsum_all := sum_divisors_FC hN huC_ne huC_norm
        have hsum_erase :
            ∑ d ∈ N.divisors.erase N, FC (signature d) (u : ℂ) =
              ((u : ℂ)⁻¹ - 1) * FC (signature N) (u : ℂ) := by
          have hadd := Finset.add_sum_erase N.divisors (fun d => FC (signature d) (u : ℂ)) hNmem
          rw [hsum_all] at hadd
          linear_combination hadd
        have hFC_N : FC (signature N) (u : ℂ) = (u : ℂ)⁻¹ := by
          have hHC := HC_eq_mul_FC hsig_pos hsig_ne huC_norm
          rw [HC_ofReal, hHR] at hHC
          have h1 : (1 : ℂ) = (u : ℂ) * FC (signature N) (u : ℂ) := by simpa using hHC
          field_simp [huC_ne]
          rw [mul_comm]
          exact h1.symm
        rw [hsum_erase, hFC_N]
        dsimp [v]
        rw [if_pos hiN]
        push_cast; ring
      · have hNnot : N ∉ (i.val + 1).divisors := by
          intro hmemN
          have := Nat.le_of_dvd (Nat.succ_pos _) (Nat.mem_divisors.mp hmemN).1
          omega
        rw [Finset.erase_eq_of_notMem hNnot, sum_divisors_FC (by omega) huC_ne huC_norm]
        dsimp [v]
        rw [if_neg hiN]
        push_cast; rfl

  have hub : ∀ μ ∈ spectrum ℂ (B N), ‖μ‖ ≤ u⁻¹ := by
    intro μ hμ
    by_cases hle1 : ‖μ‖ ≤ 1
    · have h1u : (1 : ℝ) ≤ u⁻¹ := (one_le_inv₀ hu0).mpr (le_of_lt hu1)
      exact le_trans hle1 h1u
    · push Not at hle1
      have hμ_ne0 : μ ≠ 0 := by
        intro h0; rw [h0, norm_zero] at hle1; linarith
      have hμ_ne1 : μ ≠ 1 := by
        intro h1; rw [h1, norm_one] at hle1; linarith
      let w : ℂ := μ⁻¹
      have hw_ne0 : w ≠ 0 := inv_ne_zero hμ_ne0
      have hw_lt1 : ‖w‖ < 1 := by
        dsimp [w]
        rw [norm_inv]
        exact inv_lt_one_of_one_lt₀ hle1
      obtain ⟨v, hv_ne, hmul⟩ := (mem_spectrum_matrix_iff (B N) μ).mp hμ

      have hind : ∀ k : ℕ, (hk : k + 1 < N) →
          v ⟨k, by omega⟩ = v ⟨0, by omega⟩ * FC (signature (k + 1)) w := by
        intro k
        induction k using Nat.strong_induction_on with
        | h k ih =>
          intro hk
          cases k with
          | zero =>
            rw [show (0 : ℕ) + 1 = 1 from rfl, signature_one, FC_empty hw_lt1, mul_one]
          | succ k =>
            have hrow := congrFun hmul ⟨k + 1, by omega⟩
            simp only [Pi.smul_apply, smul_eq_mul] at hrow
            rw [B_mulVec_pos v ⟨k + 1, by omega⟩ (Nat.succ_pos k)] at hrow
            have hNnot : N ∉ (k + 2).divisors := by
              intro hmemN
              have := Nat.le_of_dvd (Nat.succ_pos _) (Nat.mem_divisors.mp hmemN).1
              omega
            rw [Finset.erase_eq_of_notMem hNnot] at hrow
            have hself_mem : k + 2 ∈ (k + 2).divisors :=
              Nat.mem_divisors.mpr ⟨dvd_rfl, Nat.succ_ne_zero _⟩
            rw [← Finset.add_sum_erase _ _ hself_mem] at hrow
            have hv_self : vNat v (k + 2) = v ⟨k + 1, by omega⟩ := vNat_of_fin v ⟨k + 1, by omega⟩
            rw [hv_self] at hrow
            have hproper :
                ∑ d ∈ (k + 2).divisors.erase (k + 2), vNat v d =
                  v ⟨0, by omega⟩ * ∑ d ∈ (k + 2).divisors.erase (k + 2), FC (signature d) w := by
              rw [Finset.mul_sum]
              refine Finset.sum_congr rfl fun d hd => ?_
              have hd_ne : d ≠ k + 2 := (Finset.mem_erase.mp hd).1
              have hddvd : d ∣ k + 2 := (Nat.mem_divisors.mp (Finset.mem_erase.mp hd).2).1
              have hdpos : 1 ≤ d := Nat.pos_of_ne_zero fun h0 => by
                rw [h0, zero_dvd_iff] at hddvd; exact Nat.succ_ne_zero _ hddvd
              have hdlt : d < k + 2 := lt_of_le_of_ne (Nat.le_of_dvd (Nat.succ_pos _) hddvd) hd_ne
              unfold vNat
              rw [dif_pos ⟨hdpos, by omega⟩]
              have hih := ih (d - 1) (by omega) (by omega)
              simpa [Nat.sub_add_cancel hdpos] using hih
            rw [hproper] at hrow
            have hsum_all := sum_divisors_FC (n := k + 2) (by omega) hw_ne0 hw_lt1
            have hw_inv : w⁻¹ = μ := inv_inv μ
            rw [hw_inv] at hsum_all
            have hsum_er :
                ∑ d ∈ (k + 2).divisors.erase (k + 2), FC (signature d) w =
                  (μ - 1) * FC (signature (k + 2)) w := by
              have hadd := Finset.add_sum_erase (k + 2).divisors (fun d => FC (signature d) w) hself_mem
              rw [hsum_all] at hadd
              linear_combination hadd
            rw [hsum_er] at hrow
            have hdiff : (μ - 1) * v ⟨k + 1, by omega⟩ =
                (μ - 1) * (v ⟨0, by omega⟩ * FC (signature (k + 2)) w) := by
              linear_combination -hrow
            exact mul_left_cancel₀ (sub_ne_zero.mpr hμ_ne1) hdiff

      have hrow0 := congrFun hmul ⟨0, by omega⟩
      simp only [Pi.smul_apply, smul_eq_mul] at hrow0
      rw [B_mulVec_zero hN v] at hrow0
      have hvN_eq : v ⟨N - 1, by omega⟩ = (μ - 1) * v ⟨0, by omega⟩ := by
        linear_combination hrow0
      have hv0_ne : v ⟨0, by omega⟩ ≠ 0 := by
        intro hv0
        apply hv_ne
        funext i
        by_cases hiN : i.val + 1 = N
        · have hi_eq : i = ⟨N - 1, by omega⟩ := Fin.ext (by dsimp; omega)
          rw [hi_eq, hvN_eq, hv0, mul_zero]; rfl
        · have hi_lt : i.val + 1 < N := by omega
          have := hind i.val hi_lt
          simpa [hv0] using this

      have hrowN := congrFun hmul ⟨N - 1, by omega⟩
      simp only [Pi.smul_apply, smul_eq_mul] at hrowN
      rw [B_mulVec_pos v ⟨N - 1, by omega⟩ (by dsimp; omega)] at hrowN
      have hN1 : N - 1 + 1 = N := by omega
      rw [hN1] at hrowN
      have hproperN :
          ∑ d ∈ N.divisors.erase N, vNat v d =
            v ⟨0, by omega⟩ * ∑ d ∈ N.divisors.erase N, FC (signature d) w := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun d hd => ?_
        have hdN : d ≠ N := (Finset.mem_erase.mp hd).1
        have hddvd : d ∣ N := (Nat.mem_divisors.mp (Finset.mem_erase.mp hd).2).1
        have hdpos : 1 ≤ d := Nat.pos_of_ne_zero fun h0 => by
          rw [h0, zero_dvd_iff] at hddvd; exact hN_pos.ne' hddvd
        have hdlt : d < N := lt_of_le_of_ne (Nat.le_of_dvd hN_pos hddvd) hdN
        unfold vNat
        rw [dif_pos ⟨hdpos, by omega⟩]
        have hih := hind (d - 1) (by omega)
        simpa [Nat.sub_add_cancel hdpos] using hih
      rw [hproperN] at hrowN
      have hNmem : N ∈ N.divisors := Nat.mem_divisors.mpr ⟨dvd_rfl, hN_pos.ne'⟩
      have hsum_allN := sum_divisors_FC hN hw_ne0 hw_lt1
      have hw_inv : w⁻¹ = μ := inv_inv μ
      rw [hw_inv] at hsum_allN
      have hsum_erN :
          ∑ d ∈ N.divisors.erase N, FC (signature d) w = (μ - 1) * FC (signature N) w := by
        have hadd := Finset.add_sum_erase N.divisors (fun d => FC (signature d) w) hNmem
        rw [hsum_allN] at hadd
        linear_combination hadd
      rw [hsum_erN, hvN_eq] at hrowN
      have hFC_eq : FC (signature N) w = μ := by
        have hmul_cancel : (v ⟨0, by omega⟩ * (μ - 1)) * FC (signature N) w =
            (v ⟨0, by omega⟩ * (μ - 1)) * μ := by
          linear_combination hrowN
        exact mul_left_cancel₀ (mul_ne_zero hv0_ne (sub_ne_zero.mpr hμ_ne1)) hmul_cancel
      have hHC_one : HC (signature N) w = 1 := by
        rw [HC_eq_mul_FC hsig_pos hsig_ne hw_lt1, hFC_eq]
        dsimp [w]
        exact inv_mul_cancel₀ hμ_ne0
      have hHR_ge : 1 ≤ HR (signature N) ‖w‖ := by
        calc
          (1 : ℝ) = ‖HC (signature N) w‖ := by rw [hHC_one, norm_one]
          _ ≤ HR (signature N) ‖w‖ := norm_HC_le_HR (signature N) hw_lt1
      have hu_le_w : u ≤ ‖w‖ := by
        by_contra hlt
        push Not at hlt
        have := HR_strictMono hsig_pos hsig_ne (norm_nonneg w) hlt hu1
        linarith
      have hnorm_w : ‖w‖ = ‖μ‖⁻¹ := norm_inv μ
      rw [hnorm_w] at hu_le_w
      have hμ_pos : 0 < ‖μ‖ := norm_pos_iff.mpr hμ_ne0
      calc
        ‖μ‖ = (‖μ‖⁻¹)⁻¹ := (inv_inv _).symm
        _ ≤ u⁻¹ := inv_anti₀ hu0 hu_le_w

  have hsr : spectralRadius ℂ (B N) = ENNReal.ofReal (u⁻¹) := by
    unfold spectralRadius
    apply le_antisymm
    · refine iSup₂_le fun μ hμ => ?_
      rw [← ENNReal.ofReal_coe_nnreal, coe_nnnorm]
      exact ENNReal.ofReal_le_ofReal (hub μ hμ)
    · have hle := le_iSup₂ (f := fun μ (_ : μ ∈ spectrum ℂ (B N)) => (‖μ‖₊ : ENNReal))
        ((u⁻¹ : ℝ) : ℂ) hmem
      rw [← ENNReal.ofReal_coe_nnreal, coe_nnnorm, Complex.norm_real,
        Real.norm_of_nonneg (inv_nonneg.mpr (le_of_lt hu0))] at hle
      exact hle
  unfold OMA.S_oeis_a275345.b
  rw [hsr, ENNReal.toReal_ofReal (inv_nonneg.mpr (le_of_lt hu0))]

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/5412ce70900f7a5b3c66228db4edff1f3ef15089/proofs/oeis-a275345.R2.H2.lean (via LTS Wiki)
private noncomputable def sigPoly (sig : Multiset ℕ) : Polynomial ℚ :=
  (sig.map fun e =>
    Polynomial.C ((e.factorial : ℚ)⁻¹) *
      ∏ i ∈ Finset.range e, (Polynomial.X + Polynomial.C (i : ℚ))).prod

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/5412ce70900f7a5b3c66228db4edff1f3ef15089/proofs/oeis-a275345.R2.H2.lean (via LTS Wiki)
private lemma eval_prod_range_add (e j : ℕ) (hj : 1 ≤ j) :
    (∏ i ∈ Finset.range e, ((j : ℚ) + (i : ℚ))) =
      (e.factorial : ℚ) * ((e + j - 1).choose e : ℚ) := by
  have hnat :
      ∏ i ∈ Finset.range e, (j + i) = (e + j - 1).descFactorial e := by
    induction e with
    | zero => simp
    | succ e ih =>
      rw [Finset.prod_range_succ, ih]
      have h1 : (e + 1 + j - 1).descFactorial (e + 1) =
          (e + j - 1).descFactorial e * (j + e) := by
        have hstep := Nat.descFactorial_succ (e + j) e

        rw [show e + 1 + j - 1 = e + j by omega]
        have hsucc := Nat.succ_descFactorial_succ (e + j - 1) e
        rw [show e + j - 1 + 1 = e + j by omega] at hsucc

        rw [hsucc, mul_comm]
        congr 1; omega
      exact h1.symm
  have hchoose := Nat.descFactorial_eq_factorial_mul_choose (e + j - 1) e
  rw [hchoose] at hnat
  have hq : ((∏ i ∈ Finset.range e, (j + i) : ℕ) : ℚ) =
      ((e.factorial * (e + j - 1).choose e : ℕ) : ℚ) := by
    exact_mod_cast hnat
  simpa [Nat.cast_prod, Nat.cast_add, Nat.cast_mul] using hq

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/5412ce70900f7a5b3c66228db4edff1f3ef15089/proofs/oeis-a275345.R2.H2.lean (via LTS Wiki)
private lemma sigPoly_eval_nat (sig : Multiset ℕ) {j : ℕ} (hj : 1 ≤ j) :
    (sigPoly sig).eval (j : ℚ) = (sigPolyVal sig j : ℚ) := by
  induction sig using Multiset.induction_on with
  | empty => simp [sigPoly, sigPolyVal]
  | cons e s ih =>
    rw [show e ::ₘ s = {e} + s from rfl, sigPolyVal_add, sigPolyVal_singleton]
    unfold sigPoly
    rw [Multiset.map_add, Multiset.prod_add, Polynomial.eval_mul]
    have hih : (sigPoly s).eval (j : ℚ) = (sigPolyVal s j : ℚ) := ih
    rw [show (Multiset.map (fun e => C (↑e.factorial)⁻¹ * ∏ i ∈ Finset.range e, (X + C ↑i)) s).prod =
        sigPoly s from rfl, hih]
    simp only [Multiset.map_singleton, Multiset.prod_singleton, Polynomial.eval_mul,
      Polynomial.eval_C, Polynomial.eval_prod, Polynomial.eval_add, Polynomial.eval_X]
    rw [eval_prod_range_add e j hj]
    have hfac0 : (e.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero e)
    push_cast
    field_simp

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/5412ce70900f7a5b3c66228db4edff1f3ef15089/proofs/oeis-a275345.R2.H2.lean (via LTS Wiki)
private lemma sigPoly_eq_of_eval_eq {s₁ s₂ : Multiset ℕ}
    (h : ∀ j : ℕ, 1 ≤ j → sigPolyVal s₁ j = sigPolyVal s₂ j) :
    sigPoly s₁ = sigPoly s₂ := by
  by_contra hne
  let P : Polynomial ℚ := sigPoly s₁ - sigPoly s₂
  have hPne : P ≠ 0 := sub_ne_zero.mpr hne
  let R : Finset ℚ := (Finset.Icc 1 (P.natDegree + 1)).image (fun j : ℕ => (j : ℚ))
  have hinj : Set.InjOn (fun j : ℕ => (j : ℚ)) (Finset.Icc 1 (P.natDegree + 1) : Set ℕ) :=
    fun _ _ _ _ heq => Nat.cast_injective heq
  have hRcard : R.card = P.natDegree + 1 := by
    rw [Finset.card_image_of_injOn hinj, Nat.card_Icc]
    omega
  have hsub : R.val ⊆ P.roots := by
    intro r hr
    rcases Finset.mem_image.mp (Finset.mem_def.mpr hr) with ⟨j, hj, rfl⟩
    have hj1 : 1 ≤ j := (Finset.mem_Icc.mp hj).1
    rw [Polynomial.mem_roots hPne, Polynomial.IsRoot, Polynomial.eval_sub,
      sigPoly_eval_nat s₁ hj1, sigPoly_eval_nat s₂ hj1, h j hj1, sub_self]
  have hle : R.val ≤ P.roots := (Multiset.le_iff_subset R.nodup).mpr hsub
  have hc1 : R.card ≤ P.roots.card := Multiset.card_le_card hle
  have hc2 : P.roots.card ≤ P.natDegree := Polynomial.card_roots' P
  omega

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/5412ce70900f7a5b3c66228db4edff1f3ef15089/proofs/oeis-a275345.R2.H2.lean (via LTS Wiki)
private lemma factor_ne_zero (e : ℕ) :
    Polynomial.C ((e.factorial : ℚ)⁻¹) *
      ∏ i ∈ Finset.range e, (Polynomial.X + Polynomial.C (i : ℚ)) ≠ 0 := by
  refine mul_ne_zero ?_ ?_
  · rw [Polynomial.C_ne_zero]
    exact inv_ne_zero (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero e))
  · rw [Finset.prod_ne_zero_iff]
    intro i _
    have h := Polynomial.X_sub_C_ne_zero (-(i : ℚ))
    simpa [sub_neg_eq_add] using h

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/5412ce70900f7a5b3c66228db4edff1f3ef15089/proofs/oeis-a275345.R2.H2.lean (via LTS Wiki)
private lemma sigPoly_ne_zero (sig : Multiset ℕ) : sigPoly sig ≠ 0 := by
  induction sig using Multiset.induction_on with
  | empty => simp [sigPoly]
  | cons e s ih =>
    unfold sigPoly at ih ⊢
    rw [Multiset.map_cons, Multiset.prod_cons]
    exact mul_ne_zero (factor_ne_zero e) ih

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/5412ce70900f7a5b3c66228db4edff1f3ef15089/proofs/oeis-a275345.R2.H2.lean (via LTS Wiki)
private lemma rootMultiplicity_X_add_C_neg (i r : ℕ) :
    Polynomial.rootMultiplicity (-(r : ℚ)) (Polynomial.X + Polynomial.C (i : ℚ)) =
      if i = r then 1 else 0 := by
  have heq : Polynomial.X + Polynomial.C (i : ℚ) = Polynomial.X - Polynomial.C (-(i : ℚ)) := by
    simp [sub_neg_eq_add]
  rw [heq]
  by_cases hir : i = r
  · subst hir
    rw [if_pos rfl, Polynomial.rootMultiplicity_X_sub_C_self]
  · rw [if_neg hir, Polynomial.rootMultiplicity_X_sub_C]
    have hne : -(r : ℚ) ≠ -(i : ℚ) := by
      intro h
      have h1 : (r : ℚ) = (i : ℚ) := neg_inj.mp h
      exact hir (Nat.cast_injective h1).symm
    simp [hne]

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/5412ce70900f7a5b3c66228db4edff1f3ef15089/proofs/oeis-a275345.R2.H2.lean (via LTS Wiki)
private lemma rootMultiplicity_factor (e r : ℕ) :
    Polynomial.rootMultiplicity (-(r : ℚ))
      (Polynomial.C ((e.factorial : ℚ)⁻¹) *
        ∏ i ∈ Finset.range e, (Polynomial.X + Polynomial.C (i : ℚ))) =
      if r < e then 1 else 0 := by
  have hc_ne : Polynomial.C ((e.factorial : ℚ)⁻¹) ≠ 0 := by
    rw [Polynomial.C_ne_zero]
    exact inv_ne_zero (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero e))
  have hprod_ne : (∏ i ∈ Finset.range e, (Polynomial.X + Polynomial.C (i : ℚ))) ≠ 0 := by
    rw [Finset.prod_ne_zero_iff]
    intro i _
    have h := Polynomial.X_sub_C_ne_zero (-(i : ℚ))
    simpa [sub_neg_eq_add] using h
  rw [Polynomial.rootMultiplicity_mul (mul_ne_zero hc_ne hprod_ne),
    Polynomial.rootMultiplicity_C, zero_add]
  have hsum : ∀ n : ℕ,
      Polynomial.rootMultiplicity (-(r : ℚ))
        (∏ i ∈ Finset.range n, (Polynomial.X + Polynomial.C (i : ℚ))) =
      ∑ i ∈ Finset.range n,
        Polynomial.rootMultiplicity (-(r : ℚ)) (Polynomial.X + Polynomial.C (i : ℚ)) := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Finset.prod_range_succ, Finset.sum_range_succ]
      have h1 : (∏ i ∈ Finset.range n, (Polynomial.X + Polynomial.C (i : ℚ))) ≠ 0 := by
        rw [Finset.prod_ne_zero_iff]
        intro i _
        have h := Polynomial.X_sub_C_ne_zero (-(i : ℚ))
        simpa [sub_neg_eq_add] using h
      have h2 : (Polynomial.X + Polynomial.C (n : ℚ)) ≠ 0 := by
        have h := Polynomial.X_sub_C_ne_zero (-(n : ℚ))
        simpa [sub_neg_eq_add] using h
      rw [Polynomial.rootMultiplicity_mul (mul_ne_zero h1 h2), ih]
  rw [hsum e]
  have hcongr :
      ∑ i ∈ Finset.range e,
        Polynomial.rootMultiplicity (-(r : ℚ)) (Polynomial.X + Polynomial.C (i : ℚ)) =
      ∑ i ∈ Finset.range e, if i = r then 1 else 0 :=
    Finset.sum_congr rfl fun i _ => rootMultiplicity_X_add_C_neg i r
  rw [hcongr]
  simp [Finset.sum_ite_eq']

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/5412ce70900f7a5b3c66228db4edff1f3ef15089/proofs/oeis-a275345.R2.H2.lean (via LTS Wiki)
private lemma rootMultiplicity_sigPoly (sig : Multiset ℕ) (r : ℕ) :
    Polynomial.rootMultiplicity (-(r : ℚ)) (sigPoly sig) =
      (sig.filter (fun e => r < e)).card := by
  induction sig using Multiset.induction_on with
  | empty => simp [sigPoly]
  | cons e s ih =>
    have hcons : sigPoly (e ::ₘ s) =
        (Polynomial.C ((e.factorial : ℚ)⁻¹) *
          ∏ i ∈ Finset.range e, (Polynomial.X + Polynomial.C (i : ℚ))) * sigPoly s := by
      unfold sigPoly
      rw [Multiset.map_cons, Multiset.prod_cons]
    rw [hcons, Polynomial.rootMultiplicity_mul (mul_ne_zero (factor_ne_zero e) (sigPoly_ne_zero s)),
      rootMultiplicity_factor e r, ih, Multiset.filter_cons]
    by_cases hre : r < e
    · simp [hre, add_comm]
    · simp [hre]

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/5412ce70900f7a5b3c66228db4edff1f3ef15089/proofs/oeis-a275345.R2.H2.lean (via LTS Wiki)
private lemma signature_eq_of_sigPolyVal_eq {s₁ s₂ : Multiset ℕ}
    (hp₁ : ∀ e ∈ s₁, 1 ≤ e) (hp₂ : ∀ e ∈ s₂, 1 ≤ e)
    (heval : ∀ j : ℕ, 1 ≤ j → sigPolyVal s₁ j = sigPolyVal s₂ j) :
    s₁ = s₂ := by
  have hpoly : sigPoly s₁ = sigPoly s₂ := sigPoly_eq_of_eval_eq heval
  have htail : ∀ r : ℕ, (s₁.filter (fun e => r < e)).card = (s₂.filter (fun e => r < e)).card := by
    intro r
    rw [← rootMultiplicity_sigPoly s₁ r, ← rootMultiplicity_sigPoly s₂ r, hpoly]
  ext e
  cases e with
  | zero =>
    have h1 : 0 ∉ s₁ := fun h => by have := hp₁ 0 h; omega
    have h2 : 0 ∉ s₂ := fun h => by have := hp₂ 0 h; omega
    rw [Multiset.count_eq_zero.mpr h1, Multiset.count_eq_zero.mpr h2]
  | succ e =>
    have hsplit : ∀ s : Multiset ℕ,
        (s.filter (fun x => e < x)).card = s.count (e + 1) + (s.filter (fun x => e + 1 < x)).card := by
      intro s
      induction s using Multiset.induction_on with
      | empty => simp
      | cons x t ih =>
        rw [Multiset.filter_cons, Multiset.filter_cons, Multiset.count_cons]
        by_cases hx1 : e + 1 < x
        · have hx0 : e < x := by omega
          have hne : e + 1 ≠ x := by omega
          simp [hx1, hx0, hne, ih]; omega
        · by_cases hx0 : e < x
          · have heq : e + 1 = x := by omega
            simp [← heq, ih]; omega
          · have hne : e + 1 ≠ x := by omega
            simp [hx1, hx0, hne, ih]
    have h1 := hsplit s₁
    have h2 := hsplit s₂
    have ht0 := htail e
    have ht1 := htail (e + 1)
    omega
end Granvik

namespace Granvik
open Polynomial
noncomputable section

def counts (s : Multiset ℕ) (i : ℕ) : ℤ := sigPolyVal s (i+1)

def gen : ℕ → (ℕ → ℤ) → ℤ[X]
  | 0, f => C (f 0)
  | d+1, f => (1-X)^(d+1) * C (f 0) + X * gen d (fwdDiff 1 f)

lemma gen_bound (d : ℕ) (f : ℕ → ℤ) : (gen d f).natDegree ≤ d := by
  induction d generalizing f with
  | zero => simp [gen]
  | succ d ih =>
    rw [gen]
    apply natDegree_add_le_of_degree_le
    · refine natDegree_mul_le.trans ?_
      rw [natDegree_pow, natDegree_C, add_zero]
      exact (Nat.mul_le_mul_left _ (natDegree_sub_le 1 (X : ℤ[X]) |>.trans
        (by simp : max (1 : ℤ[X]).natDegree X.natDegree ≤ 1))).trans (by simp)
    · exact natDegree_mul_le.trans (by rw [natDegree_X, add_comm]; exact Nat.succ_le_succ (ih _))

lemma count_degree (s : Multiset ℕ) : (sigPoly s).natDegree ≤ s.sum := by
  induction s using Multiset.induction_on with
  | empty => simp [sigPoly]
  | cons a s ih =>
    simp only [sigPoly, Multiset.map_cons, Multiset.prod_cons, Multiset.sum_cons] at *
    refine natDegree_mul_le.trans (Nat.add_le_add (natDegree_mul_le.trans ?_) ih)
    rw [natDegree_C, zero_add]
    apply (natDegree_prod_le _ _).trans
    simp only [natDegree_X_add_C]; simp

lemma interp_diff {s : Multiset ℕ} {f : ℕ → ℤ} {a : ℚ}
    (h : ∀ i : ℕ, (f i : ℚ) = (sigPoly s).eval (a+i)) :
    (fwdDiff 1)^[s.sum+1] f = 0 := by
  have step (k i : ℕ) : (((fwdDiff 1)^[k] f i : ℤ) : ℚ) =
      (fwdDiff 1)^[k] (sigPoly s).eval (a+i) := by
    induction k generalizing i with
    | zero => exact h i
    | succ k ih =>
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
      simp only [fwdDiff, Int.cast_sub, ih, Nat.cast_add, Nat.cast_one, add_assoc]
  ext i
  have hi := step (s.sum+1) i
  rw [Polynomial.fwdDiff_iter_eq_zero_of_degree_lt (Nat.lt_succ_of_le (count_degree s))] at hi
  simpa using hi

lemma counts_diff (s : Multiset ℕ) : (fwdDiff 1)^[s.sum+1] (counts s) = 0 := by
  refine interp_diff (a := 1) fun i => ?_
  rw [add_comm, ← Nat.cast_succ, sigPoly_eval_nat s (by omega)]
  simp [counts]


lemma gen_tail (d : ℕ) (f : ℕ → ℤ) (hf : (fwdDiff 1)^[d+1] f = 0) :
    gen d f = (1-X)^(d+1) * C (f 0) + X * gen d (fun i => f (i+1)) := by
  induction d generalizing f with
  | zero =>
    have ha : f 1 - f 0 = 0 := congrFun hf 0
    simp only [gen, zero_add, sub_eq_zero.mp ha]
    ring
  | succ d ih =>
    rw [Function.iterate_succ_apply] at hf
    simp only [gen]
    rw [ih _ hf]
    unfold fwdDiff
    simp only [zero_add, map_sub]
    ring

lemma gen_sum {d : ℕ} {f : ℕ → ℤ} {u w z : ℝ}
    (hf : (fwdDiff 1)^[d+1] f = 0)
    (hs : HasSum (fun i : ℕ => w * (f i : ℝ) * u^i) z) :
    w * aeval u (gen d f) = (1-u)^(d+1) * z := by
  induction d generalizing f w z <;> have tail : HasSum (fun i : ℕ => (w*u) * ((fwdDiff 1 f i : ℤ) : ℝ) * u^i)
      (z - w * (f 0 : ℝ) - u*z) := by
    have h := ((hasSum_nat_add_iff' 1).mpr hs).sub (hs.mul_left u)
    simp only [Finset.sum_range_one, pow_zero, mul_one] at h
    refine h.congr_fun fun i => ?_
    simp only [fwdDiff, Int.cast_sub, pow_succ]
    ring
  case zero =>
    change fwdDiff 1 f = 0 at hf
    simp only [hf, Pi.zero_apply, Int.cast_zero, mul_zero, zero_mul] at tail
    have ht := tail.unique hasSum_zero
    simp [gen]
    linarith
  case succ d ih =>
    rw [Function.iterate_succ_apply] at hf
    have h := ih hf tail
    simp only [gen, map_add, map_mul, map_pow, map_sub, map_one, aeval_X, aeval_C,
      algebraMap_int_eq, Int.coe_castRingHom]
    linear_combination h


def radix (s : Multiset ℕ) : ℤ[X] := (1-X)^s.sum - X^2 * gen s.sum (counts s)

lemma radix_eval {s : Multiset ℕ} {u : ℝ} (hp : ∀ e ∈ s, 1 ≤ e) (hn : s ≠ 0)
    (hu : 0 < u) (hv : u < 1) (he : HR s u = 1) : aeval u (radix s) = 0 := by
  have h := (summable_sigPolyVal_norm s hu.le hv).hasSum
  rw [tsum_sigPolyVal_of_HR_eq_one hp hn hu hv he] at h
  have ht := (hasSum_nat_add_iff' 1).mpr h
  simp only [Finset.sum_range_one, sigPolyVal_zero_of_ne_zero hp hn, Nat.cast_zero,
    zero_mul, sub_zero] at ht
  have hs : HasSum (fun i : ℕ => u * (counts s i : ℝ) * u^i) (u * (1-u))⁻¹ := by
    refine ht.congr_fun fun i => ?_
    simp [counts, pow_succ]
    ring
  have hh := gen_sum (counts_diff s) hs
  rw [pow_succ] at hh
  have : 1-u ≠ 0 := by linarith
  field_simp at hh
  simp only [radix, map_sub, map_pow, map_one, aeval_X, map_mul]
  linear_combination -hh

end
end Granvik

namespace Granvik
open Polynomial OMA.S_oeis_a275345
noncomputable section

def padded (s : Multiset ℕ) (k : ℕ) (i : ℕ) : ℤ :=
  if i < k then 0 else counts s (i-k)

lemma padded_interp {s : Multiset ℕ} {k e : ℕ} (he : e ∈ s) (hk : k ≤ e) (i : ℕ) :
    (padded s k i : ℚ) = (sigPoly s).eval (1-(k : ℚ)+i) := by
  unfold padded
  split_ifs with hi
  · obtain ⟨t, rfl⟩ := Multiset.exists_cons_of_mem he
    rw [Int.cast_zero, sigPoly, Multiset.map_cons, Multiset.prod_cons, eval_mul, eval_mul,
      eval_prod, Finset.prod_eq_zero (Finset.mem_range.mpr (show k-i-1 < e by omega)) ?_,
      mul_zero, zero_mul]
    rw [eval_add, eval_X, eval_C, Nat.cast_sub (by omega), Nat.cast_sub (by omega)]
    push_cast
    ring
  · rw [show 1 - (k : ℚ) + i = ((i-k+1 : ℕ) : ℚ) by
          rw [Nat.cast_add, Nat.cast_sub (by omega), Nat.cast_one]; ring,
        sigPoly_eval_nat s (by omega)]
    simp [counts]

lemma padded_gen {s : Multiset ℕ} {k e : ℕ} (he : e ∈ s) (hk : k ≤ e) :
    gen s.sum (padded s k) = X^k * gen s.sum (counts s) := by
  induction k with
  | zero => simp [show padded s 0 = counts s by ext i; simp [padded]]
  | succ k ih =>
    have ht : (fun i => padded s (k+1) (i+1)) = padded s k := by
      ext i
      simp [padded]
    rw [gen_tail _ _ (interp_diff (padded_interp he hk)), ht, ih (by omega),
        show padded s (k+1) 0 = 0 by simp [padded], map_zero, mul_zero, zero_add,
        pow_succ', mul_assoc]

lemma gen_const (s : Multiset ℕ) : (gen s.sum (counts s)).eval 0 = 1 := by
  have h (d : ℕ) : (gen d (counts s)).eval 0 = 1 := by
    cases d <;> simp [gen, counts, sigPolyVal_one]
  exact h _

lemma gen_short {s : Multiset ℕ} {e : ℕ} (he : e ∈ s) :
    e + (gen s.sum (counts s)).natDegree ≤ s.sum := by
  have h := gen_bound s.sum (padded s e)
  have hne : gen s.sum (counts s) ≠ 0 := by
    intro hz
    have := gen_const s
    simp [hz] at this
  rw [padded_gen he le_rfl, natDegree_mul (pow_ne_zero _ X_ne_zero) hne, natDegree_X_pow] at h
  exact h

lemma integral_reciprocal {s : Multiset ℕ} {e : ℕ} {u : ℝ}
    (he : e ∈ s) (he3 : 3 ≤ e) (hz : aeval u (radix s) = 0) : IsIntegral ℤ u := by
  let q : ℤ[X] := (-1)^s.sum * (X^2 * gen s.sum (counts s))
  have hlt : q.natDegree < ((X - C 1 : ℤ[X])^s.sum).natDegree := by
    rw [natDegree_pow, natDegree_X_sub_C, mul_one]
    have hb := gen_short he
    unfold q
    refine lt_of_le_of_lt natDegree_mul_le ?_
    rw [natDegree_pow, natDegree_neg, natDegree_one, mul_zero, zero_add]
    refine lt_of_le_of_lt natDegree_mul_le ?_
    rw [natDegree_X_pow]
    omega
  refine ⟨_, ((monic_X_sub_C (1 : ℤ)).pow s.sum).sub_of_left (degree_lt_degree hlt), ?_⟩
  change aeval u ((X-C 1 : ℤ[X])^s.sum - q) = 0
  rw [show (X-C 1 : ℤ[X])^s.sum - q = (-1)^s.sum * radix s by
        rw [radix, mul_sub, ← mul_pow, C_1]; simp [q], map_mul, hz, mul_zero]


lemma min_degree {u : ℝ} (hu : 0 < u) (hv : u < 1) (hi : IsIntegral ℤ u) :
    2 ≤ (minpoly ℤ u).natDegree := by
  have hp := minpoly.natDegree_pos hi
  by_contra! h
  obtain ⟨z, hz⟩ := minpoly.natDegree_eq_one_iff.mp
    (show (minpoly ℤ u).natDegree = 1 by omega)
  change (z : ℝ) = u at hz
  rw [← hz] at hu hv
  have h1 : 0 < z := by exact_mod_cast hu
  have h2 : z < 1 := by exact_mod_cast hv
  omega

lemma common_mod {s t : Multiset ℕ} {u : ℝ} (hu : 0 < u) (hv : u < 1)
    (hi : IsIntegral ℤ u) (hs : aeval u (radix s) = 0) (ht : aeval u (radix t) = 0)
    (p : ℕ) [Fact p.Prime] :
    ∃ q : (ZMod p)[X], q.Monic ∧ 2 ≤ q.natDegree ∧
      q ∣ (radix s).map (Int.castRingHom (ZMod p)) ∧
      q ∣ (radix t).map (Int.castRingHom (ZMod p)) := by
  let φ := Int.castRingHom (ZMod p)
  have hm := minpoly.monic hi
  exact ⟨_, hm.map φ, (hm.natDegree_map φ).symm ▸ min_degree hu hv hi,
    Polynomial.map_dvd φ (minpoly.isIntegrallyClosed_dvd hi hs),
    Polynomial.map_dvd φ (minpoly.isIntegrallyClosed_dvd hi ht)⟩

end
end Granvik

namespace Granvik
open Polynomial OMA.S_oeis_a275345
noncomputable section

lemma low_and (a b : ℕ) :
    a &&& b = 0 ↔ (a % 2 = 0 ∨ b % 2 = 0) ∧ a / 2 &&& b / 2 = 0 := by
  have h : (a &&& b) % 2 = 1 ↔ a % 2 = 1 ∧ b % 2 = 1 := by
    simpa [Nat.testBit_zero] using congrArg (fun x : Bool => x = true) (Nat.testBit_and a b 0)
  rw [← Nat.and_div_two]
  omega

lemma choose_binary (a j : ℕ) :
    ((a+j).choose a : ZMod 2) = if a &&& j = 0 then 1 else 0 := by
  induction a using Nat.strong_induction_on generalizing j with
  | h a ih =>
    by_cases h0 : a = 0
    · simp [h0]
    have h := (ZMod.natCast_eq_natCast_iff _ _ 2).mpr
      (Choose.choose_modEq_choose_mod_mul_choose_div_nat (n := a+j) (k := a) (p := 2))
    rw [h, Nat.cast_mul]
    simp only [low_and a j]
    by_cases ha : a % 2 = 0
    · rw [ha, Nat.choose_zero_right, show (a+j)/2 = a/2+j/2 by omega, ih _ (by omega)]
      simp
    · rw [show a % 2 = 1 by omega]
      by_cases hj : j % 2 = 0
      · rw [show (a+j)%2 = 1 by omega, show (a+j)/2 = a/2+j/2 by omega, ih _ (by omega)]
        simp [hj]
      · rw [show (a+j)%2 = 0 by omega]
        simp [hj]

local instance : Std.Commutative (fun x y : ℕ => x ||| y) := ⟨Nat.or_comm⟩
local instance : Std.Associative (fun x y : ℕ => x ||| y) := ⟨Nat.or_assoc⟩

def bits (s : Multiset ℕ) : ℕ := s.fold (fun x y => x ||| y) 0

lemma bits_cons (a : ℕ) (s : Multiset ℕ) : bits (a ::ₘ s) = a ||| bits s :=
  Multiset.fold_cons_left _ _ _ _

lemma or_zero (a b : ℕ) : a ||| b = 0 ↔ a = 0 ∧ b = 0 := by
  constructor
  · intro h
    have h' (i : ℕ) := congrArg (fun n : ℕ => n.testBit i) h
    simp only [Nat.testBit_or, Nat.zero_testBit, Bool.or_eq_false_iff] at h'
    exact ⟨Nat.eq_of_testBit_eq (fun i => by simpa using (h' i).1),
      Nat.eq_of_testBit_eq (fun i => by simpa using (h' i).2)⟩
  · rintro ⟨rfl,rfl⟩
    rfl

lemma counts_bits (s : Multiset ℕ) (j : ℕ) :
    (counts s j : ZMod 2) = if bits s &&& j = 0 then 1 else 0 := by
  induction s using Multiset.induction_on with
  | empty => simp [bits, counts, sigPolyVal]
  | cons a s ih =>
    have hc : counts (a ::ₘ s) j = ((a+j).choose a : ℤ) * counts s j := by
      simp [counts, sigPolyVal, ← Nat.add_assoc]
    rw [hc, Int.cast_mul, Int.cast_natCast, ih, choose_binary, bits_cons,
        Nat.and_comm (a ||| _), Nat.and_or_distrib_left]
    simp only [or_zero, Nat.and_comm j a,
        Nat.and_comm j (bits s)]
    split_ifs <;> simp_all


lemma or_bound (a b : ℕ) : a ||| b ≤ a+b := by
  induction a using Nat.strong_induction_on generalizing b with
  | h a ih =>
    by_cases ha : a = 0
    · simp [ha]
    have h := ih (a/2) (by omega) (b/2)
    rw [← Nat.or_div_two] at h
    have h' : (a ||| b) % 2 = 1 ↔ a % 2 = 1 ∨ b % 2 = 1 := by
      simpa [Nat.testBit_zero] using congrArg (fun x : Bool => x = true) (Nat.testBit_or a b 0)
    omega

lemma bits_le (s : Multiset ℕ) : bits s ≤ s.sum := by
  induction s using Multiset.induction_on with
  | empty => simp [bits]
  | cons a s ih =>
    rw [bits_cons, Multiset.sum_cons]
    exact (or_bound _ _).trans (Nat.add_le_add_left ih _)

end
end Granvik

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

namespace Granvik
open Polynomial OMA.S_oeis_a275345
noncomputable section

lemma prime_to_X {s : Multiset ℕ} {p : ℕ} {q : (ZMod p)[X]}
    (h : q ∣ (radix s).map (Int.castRingHom (ZMod p))) : IsCoprime q X := by
  obtain ⟨g,hg⟩ := h
  have hx : X ∣ (1 - q*g) := by
    rw [← hg, X_dvd_iff, coeff_zero_eq_eval_zero]
    simp [radix]
  obtain ⟨r,hr⟩ := hx
  exact ⟨g, r, by rw [mul_comm, mul_comm r, ← hr]; ring⟩

lemma two_bound {s t : Multiset ℕ} {k : ℕ} (hd : s.sum = t.sum)
    (hk : bits s = bits t + 2^k) {q : (ZMod 2)[X]}
    (hs : q ∣ (radix s).map (Int.castRingHom (ZMod 2)))
    (ht : q ∣ (radix t).map (Int.castRingHom (ZMod 2))) :
    q ∣ (1-X)^(s.sum - bits s) := by
  have hc := prime_to_X hs
  have h1 := bits_le s
  have h2 := bits_le t
  rw [radix_mod_two, mul_sub, ← pow_add, Nat.sub_add_cancel h1] at hs
  rw [radix_mod_two, mul_sub, ← pow_add, Nat.sub_add_cancel h2,
    ← hd, show s.sum - bits t = s.sum - bits s + 2^k by omega, pow_add,
    sub_pow_char_pow (p := 2) _ _ k, one_pow] at ht
  apply (show IsCoprime q (X^(2+2^k)) from hc.pow_right).dvd_of_dvd_mul_right
  convert dvd_sub ht hs using 1
  rw [pow_add]
  ring

lemma exclude_two {s t : Multiset ℕ} {u : ℝ} {k : ℕ}
    (hd : s.sum = t.sum) (hk : bits s = bits t + 2^k) (hmax : s.sum ≤ bits s + 1)
    (hu : 0 < u) (hv : u < 1) (hi : IsIntegral ℤ u)
    (hs : aeval u (radix s) = 0) (ht : aeval u (radix t) = 0) : False := by
  obtain ⟨q, _, hq, h1, h2⟩ := common_mod hu hv hi hs ht 2
  have hx : (1-X : (ZMod 2)[X]) ≠ 0 := by
    rw [← neg_sub, neg_ne_zero, ← C_1]
    exact X_sub_C_ne_zero _
  have hb := natDegree_le_of_dvd (two_bound hd hk h1 h2) (pow_ne_zero _ hx)
  rw [natDegree_pow, ← neg_sub, natDegree_neg, ← C_1, natDegree_X_sub_C, mul_one] at hb
  omega

end
end Granvik

namespace Granvik
open Polynomial OMA.S_oeis_a275345
noncomputable section

lemma pair_formula {s : Multiset ℕ} (hp : ∀ e ∈ s, 1 ≤ e) (hb : ∀ e ∈ s, e ≤ 2)
    {j : ℕ} (hj : 1 ≤ j) :
    (sigPolyVal s j : ℝ) = (j : ℝ)^s.sum * (((j : ℝ)+1)/(2*j))^(s.count 2) := by
  induction s using Multiset.induction_on with
  | empty => simp [sigPolyVal]
  | cons a s ih =>
    have ha := hp a (Multiset.mem_cons_self _ _)
    have hu := hb a (Multiset.mem_cons_self _ _)
    have ht := ih (fun e he => hp e (Multiset.mem_cons_of_mem he))
      (fun e he => hb e (Multiset.mem_cons_of_mem he))
    have hc : sigPolyVal (a ::ₘ s) j = (a+j-1).choose a * sigPolyVal s j := by
      simp [sigPolyVal]
    rw [hc, Nat.cast_mul, ht, Multiset.sum_cons, pow_add, Multiset.count_cons]
    rcases show a = 1 ∨ a = 2 by omega with rfl | rfl
    · simp [show 1+j-1 = j by omega, mul_assoc]
    · rw [show 2+j-1 = j+1 by omega]
      have he : (((j+1).choose 2 : ℕ) : ℝ) * 2 = (j+1 : ℝ)*j := by
        have h := (Nat.add_one_mul_choose_eq j 1).symm
        rw [Nat.choose_one_right] at h
        exact_mod_cast h
      have hj' : (j : ℝ) ≠ 0 := by positivity
      simp only [if_true, pow_succ]
      field_simp
      linear_combination he

structure MatchAt (s t : Multiset ℕ) (u : ℝ) : Prop where
  hs : ∀ e ∈ s, 1 ≤ e
  ht : ∀ e ∈ t, 1 ≤ e
  sn : s ≠ 0
  tn : t ≠ 0
  hd : s.sum = t.sum
  ne : s ≠ t
  hu : 0 < u
  hv : u < 1
  es : HR s u = 1
  et : HR t u = 1

variable {s t : Multiset ℕ} {u : ℝ}

lemma MatchAt.flip (h : MatchAt s t u) : MatchAt t s u :=
  ⟨h.ht, h.hs, h.tn, h.sn, h.hd.symm, h.ne.symm, h.hu, h.hv, h.et, h.es⟩

lemma MatchAt.above (h : MatchAt s t u) :
    ∃ j : ℕ, 1 ≤ j ∧ sigPolyVal t j < sigPolyVal s j := by
  by_contra! hle
  have ho (i : ℕ) : sigPolyVal s i ≤ sigPolyVal t i := by
    cases i with
    | zero => simp [sigPolyVal_zero_of_ne_zero h.hs h.sn, sigPolyVal_zero_of_ne_zero h.ht h.tn]
    | succ i => exact hle _ (by omega)
  apply h.ne
  apply signature_eq_of_sigPolyVal_eq h.hs h.ht
  intro j _
  refine (ho j).eq_of_not_lt (fun hj => ?_)
  have hs := summable_sigPolyVal_norm s h.hu.le h.hv
  have ht := summable_sigPolyVal_norm t h.hu.le h.hv
  have he := Summable.tsum_lt_tsum (i := j)
    (fun i => mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (ho i)) (pow_nonneg h.hu.le i))
    (mul_lt_mul_of_pos_right (Nat.cast_lt.mpr hj) (pow_pos h.hu j)) hs ht
  rw [tsum_sigPolyVal_of_HR_eq_one h.hs h.sn h.hu h.hv h.es,
    tsum_sigPolyVal_of_HR_eq_one h.ht h.tn h.hu h.hv h.et] at he
  exact lt_irrefl _ he

lemma MatchAt.fewer (h : MatchAt s t u) (hs : ∀ e ∈ s, e ≤ 2) (ht : ∀ e ∈ t, e ≤ 2) :
    s.count 2 < t.count 2 := by
  obtain ⟨j,hj,hlt⟩ := h.above
  have hx : (sigPolyVal t j : ℝ) < sigPolyVal s j := by exact_mod_cast hlt
  rw [pair_formula h.hs hs hj, pair_formula h.ht ht hj, h.hd] at hx
  by_contra! hc
  apply hx.not_ge
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  apply pow_le_pow_of_le_one (by positivity) _ hc
  rw [div_le_iff₀ (by positivity)]
  have : (1 : ℝ) ≤ j := by exact_mod_cast hj
  linarith

lemma MatchAt.integral (h : MatchAt s t u) : IsIntegral ℤ u := by
  by_cases hs : ∀ e ∈ s, e ≤ 2
  · by_cases ht : ∀ e ∈ t, e ≤ 2
    · exact ((h.fewer hs ht).not_ge (h.flip.fewer ht hs).le).elim
    push Not at ht
    obtain ⟨e,he,hl⟩ := ht
    exact integral_reciprocal he hl (radix_eval h.ht h.tn h.hu h.hv h.et)
  push Not at hs
  obtain ⟨e,he,hl⟩ := hs
  exact integral_reciprocal he hl (radix_eval h.hs h.sn h.hu h.hv h.es)

end
end Granvik

namespace Granvik
open Polynomial OMA.S_oeis_a275345
noncomputable section

variable {s t : Multiset ℕ} {u : ℝ}

lemma MatchAt.common (h : MatchAt s t u) (p : ℕ) [Fact p.Prime] :
    ∃ q : (ZMod p)[X], q.Monic ∧ 2 ≤ q.natDegree ∧
      q ∣ (radix s).map (Int.castRingHom (ZMod p)) ∧
      q ∣ (radix t).map (Int.castRingHom (ZMod p)) :=
  common_mod h.hu h.hv h.integral (radix_eval h.hs h.sn h.hu h.hv h.es)
    (radix_eval h.ht h.tn h.hu h.hv h.et) p

lemma MatchAt.deficit (h : MatchAt s t u) {k : ℕ} (hk : bits s = bits t + 2^k) :
    bits s + 2 ≤ s.sum := by
  by_contra! hmax
  exact exclude_two h.hd hk (by omega) h.hu h.hv h.integral
    (radix_eval h.hs h.sn h.hu h.hv h.es) (radix_eval h.ht h.tn h.hu h.hv h.et)

lemma sig_total (n : ℕ) (hn : 0 < n) : (signature n).sum = 0 ↔ n = 1 := by
  rw [← signature_eq_zero_iff hn]
  refine ⟨fun h => ?_, fun h => by simp [h]⟩
  by_contra hne
  obtain ⟨e,he⟩ := Multiset.exists_mem_of_ne_zero hne
  have hh := Multiset.sum_eq_zero_iff.mp h e he
  have h1 := signature_pos he
  omega

lemma at_radius {n : ℕ} (hn : 2 ≤ n) : ∃ u : ℝ, 0 < u ∧ u < 1 ∧
    HR (signature n) u = 1 ∧ b n = u⁻¹ := by
  have hne : signature n ≠ 0 := by rw [Ne, signature_eq_zero_iff (by omega)]; omega
  obtain ⟨u,⟨hu,hv,he⟩,_⟩ := exists_unique_HR_root (fun _ => signature_pos) hne
  exact ⟨u,hu,hv,he,b_eq_inv_of_HR_eq_one hn hu hv he⟩

lemma possible_match {m n : ℕ} (hm : 0 < m) (hn : 0 < n)
    (hd : (signature m).sum = (signature n).sum) (hr : b m = b n)
    (hne : signature m ≠ signature n) : ∃ u, MatchAt (signature m) (signature n) u := by
  have he : m = 1 ↔ n = 1 := by rw [← sig_total _ hm, hd, sig_total _ hn]
  have hm' : 2 ≤ m := by
    by_contra! h
    exact hne (congrArg signature (by omega))
  have hn' : 2 ≤ n := by omega
  obtain ⟨u, hu, hv, hs, h1⟩ := at_radius hm'
  obtain ⟨v, _, _, ht, h2⟩ := at_radius hn'
  rw [h1,h2,inv_inj] at hr
  subst v
  refine ⟨u, fun _ => signature_pos, fun _ => signature_pos, ?_, ?_, hd, hne, hu, hv, hs, ht⟩
  · rw [Ne, signature_eq_zero_iff hm]; omega
  · rw [Ne, signature_eq_zero_iff hn]; omega

lemma sufficient (h : ∀ s t u, MatchAt s t u → False) : OMA.R_oeis_a275345_R1.H2 := by
  intro m n hm hn hd B' r hr
  have he : b m = b n := by
    rw [radius_normalized hm, radius_normalized hn]
    exact congrArg (fun x : NNReal => (x : ℝ)) hr
  by_contra hne
  obtain ⟨u,hu⟩ := possible_match hm hn hd he hne
  exact h _ _ _ hu

end
end Granvik

namespace Granvik
open Polynomial OMA.S_oeis_a275345
noncomputable section

variable {s t : Multiset ℕ} {u : ℝ}

lemma offset_diff (s : Multiset ℕ) (r : ℕ) :
    (fwdDiff 1)^[s.sum+1] (fun i => counts s (r+i)) = 0 := by
  refine interp_diff (a := (r : ℚ)+1) fun i => ?_
  rw [show (r : ℚ) + 1 + i = ((r+i+1 : ℕ) : ℚ) by push_cast; ring,
      sigPoly_eval_nat s (by omega)]
  simp [counts]

def offsetGen (s : Multiset ℕ) (r : ℕ) := gen s.sum (fun i => counts s (r+i))

lemma offset_step (s : Multiset ℕ) (r : ℕ) :
    offsetGen s r = (1-X)^(s.sum+1) * C (counts s r) + X * offsetGen s (r+1) := by
  unfold offsetGen
  rw [gen_tail _ _ (offset_diff s r)]
  simp only [add_zero, add_assoc, add_comm 1]

lemma offset_zero (s : Multiset ℕ) (r : ℕ) :
    (offsetGen s r).eval 0 = counts s r := by
  rw [offset_step]
  simp

lemma offset_base (s : Multiset ℕ) : offsetGen s 0 = gen s.sum (counts s) := by
  simp [offsetGen]

lemma MatchAt.gen_ne (h : MatchAt s t u) : gen s.sum (counts s) ≠ gen t.sum (counts t) := by
  intro he
  have hall (r : ℕ) : offsetGen s r = offsetGen t r := by
    induction r with
    | zero => rwa [offset_base, offset_base]
    | succ r ih =>
      have hh := congrArg (eval 0) ih
      rw [offset_zero, offset_zero] at hh
      rw [offset_step s r, offset_step t r, h.hd, hh] at ih
      exact mul_left_cancel₀ X_ne_zero (add_left_cancel ih)
  apply h.ne
  apply signature_eq_of_sigPolyVal_eq h.hs h.ht
  rintro (_|r) hr
  · omega
  have hh := congrArg (eval 0) (hall r)
  rw [offset_zero, offset_zero] at hh
  simpa [counts] using hh

lemma offset_gap (hd : s.sum = t.sum) {r : ℕ}
    (hr : ∀ i < r, counts s i = counts t i) :
    gen s.sum (counts s) - gen t.sum (counts t) =
      X^r * (offsetGen s r - offsetGen t r) := by
  induction r with
  | zero => simp [offset_base]
  | succ r ih =>
    rw [ih (fun i hi => hr i (by omega)), offset_step s r, offset_step t r, hd,
      hr r (by omega), add_sub_add_left_eq_sub, ← mul_sub, pow_succ, mul_assoc]

lemma MatchAt.gen_eval (h : MatchAt s t u) :
    aeval u (gen s.sum (counts s)) = aeval u (gen t.sum (counts t)) := by
  have hs := radix_eval h.hs h.sn h.hu h.hv h.es
  have ht := radix_eval h.ht h.tn h.hu h.hv h.et
  unfold radix at hs ht
  rw [show (1-X : ℤ[X])^s.sum = (1-X)^t.sum by rw [h.hd]] at hs
  simp only [map_sub, sub_eq_zero, map_mul, map_pow, aeval_X] at hs ht
  exact mul_left_cancel₀ (pow_ne_zero _ h.hu.ne') (hs.symm.trans ht)

lemma MatchAt.upper (h : MatchAt s t u) {a b r : ℕ} (ha : a ∈ s) (hb : b ∈ t)
    (hr : ∀ i < r, counts s i = counts t i) :
    (minpoly ℤ u).natDegree + r + min a b ≤ s.sum := by
  have he := offset_gap h.hd hr
  have hn : offsetGen s r - offsetGen t r ≠ 0 := by
    intro hz
    exact h.gen_ne (sub_eq_zero.mp (he.trans (by rw [hz, mul_zero])))
  have hv := congrArg (aeval u) he
  rw [map_sub, h.gen_eval, sub_self, map_mul, map_pow, aeval_X] at hv
  have hz := (mul_eq_zero.mp hv.symm).resolve_left (pow_ne_zero _ h.hu.ne')
  have hdeg := natDegree_le_of_dvd (minpoly.isIntegrallyClosed_dvd h.integral hz) hn
  have hd := natDegree_sub_le (gen s.sum (counts s)) (gen t.sum (counts t))
  rw [he, natDegree_mul (pow_ne_zero _ X_ne_zero) hn, natDegree_X_pow] at hd
  have h1 := gen_short ha
  have h2 := gen_short hb
  have ht := h.hd
  omega


lemma MatchAt.shorter (h : MatchAt s t u) {a b : ℕ} (ha : a ∈ s) (hb : b ∈ t) :
    (minpoly ℤ u).natDegree + min a b < s.sum := by
  have h1 : ∀ i < 1, counts s i = counts t i := by
    intro i hi
    obtain rfl : i = 0 := by omega
    simp [counts, sigPolyVal_one]
  have := h.upper ha hb h1
  omega

lemma MatchAt.reducible (h : MatchAt s t u) {a : ℕ} (ha : a ∈ s) (h3 : 3 ≤ a) :
    ¬ Irreducible (radix s) := by
  intro hi
  have hh := minpoly.isIntegrallyClosed_dvd h.integral (radix_eval h.hs h.sn h.hu h.hv h.es)
  have hm := min_degree h.hu h.hv h.integral
  have hne := minpoly.ne_zero h.integral
  have hdeg : (radix s).natDegree = s.sum := by
    have hy : ((1-X : ℤ[X]) ^ s.sum).natDegree = s.sum := by
      rw [natDegree_pow, ← neg_sub, natDegree_neg, ← C_1, natDegree_X_sub_C, mul_one]
    have hl : (X^2 * gen s.sum (counts s)).natDegree < ((1-X : ℤ[X])^s.sum).natDegree := by
      rw [hy]
      refine lt_of_le_of_lt natDegree_mul_le ?_
      rw [natDegree_X_pow]
      have := gen_short ha
      omega
    rw [radix, natDegree_sub_eq_left_of_natDegree_lt hl, hy]
  obtain ⟨b,hb⟩ := Multiset.exists_mem_of_ne_zero h.tn
  have hb' := h.shorter ha hb
  rcases hi.dvd_iff.mp hh with hunit | hassoc
  · have := natDegree_eq_zero_of_isUnit hunit
    omega
  · have := natDegree_le_of_dvd hassoc.dvd hne
    omega

end
end Granvik

namespace Granvik
open Polynomial OMA.S_oeis_a275345
noncomputable section

def denominator (s : Multiset ℕ) := (s.map Nat.factorial).prod

lemma count_exact (s : Multiset ℕ) : (sigPoly s).natDegree = s.sum := by
  induction s using Multiset.induction_on with
  | empty => simp [sigPoly]
  | cons a s ih =>
    have h (i : ℕ) (_ : i ∈ Finset.range a) : (X + C (i : ℚ)) ≠ 0 := by
      simpa using X_sub_C_ne_zero (-(i : ℚ))
    have hn := sigPoly_ne_zero s
    unfold sigPoly at ih hn ⊢
    rw [Multiset.map_cons, Multiset.prod_cons, Multiset.sum_cons,
      natDegree_mul (factor_ne_zero a) hn, ih,
      natDegree_mul (C_ne_zero.mpr (inv_ne_zero (by positivity))) (Finset.prod_ne_zero_iff.mpr h),
      natDegree_C, zero_add, natDegree_prod _ _ h]
    simp only [natDegree_X_add_C]
    simp

lemma leading_count (s : Multiset ℕ) : (sigPoly s).leadingCoeff * (denominator s : ℚ) = 1 := by
  induction s using Multiset.induction_on with
  | empty => simp [sigPoly, denominator]
  | cons a s ih =>
    unfold sigPoly denominator at ih ⊢
    rw [Multiset.map_cons, Multiset.prod_cons, Multiset.map_cons, Multiset.prod_cons,
      Nat.cast_mul, leadingCoeff_mul, leadingCoeff_mul, leadingCoeff_C, leadingCoeff_prod]
    simp only [leadingCoeff_X_add_C, Finset.prod_const_one, mul_one]
    rw [mul_mul_mul_comm, inv_mul_cancel₀ (by positivity), one_mul, ih]

lemma gen_at_one (d : ℕ) (f : ℕ → ℤ) :
    (gen d f).eval 1 = (fwdDiff 1)^[d] f 0 := by
  induction d generalizing f with
  | zero => simp [gen]
  | succ d ih => simp [gen, Function.iterate_succ_apply, ih]

lemma count_discrete (s : Multiset ℕ) (k i : ℕ) :
    (((fwdDiff 1)^[k] (counts s) i : ℤ) : ℚ) =
      (fwdDiff 1)^[k] (sigPoly s).eval ((i : ℚ)+1) := by
  induction k generalizing i with
  | zero =>
    simp only [Function.iterate_zero_apply, ← Nat.cast_succ, sigPoly_eval_nat s (Nat.succ_pos i)]
    simp [counts]
  | succ k ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
    simp only [fwdDiff, Int.cast_sub, ih, Nat.cast_add, Nat.cast_one]

lemma top_count (s : Multiset ℕ) :
    (gen s.sum (counts s)).eval 1 * (denominator s : ℤ) = s.sum.factorial := by
  rw [gen_at_one]
  apply Int.cast_injective (α := ℚ)
  rw [Int.cast_mul, count_discrete, ← count_exact s,
    Polynomial.fwdDiff_iter_degree_eq_factorial, Pi.smul_apply, smul_eq_mul,
    count_exact, Int.cast_natCast, Int.cast_natCast]
  rw [mul_right_comm, leading_count, one_mul]
  simp


lemma radix_at_one {s : Multiset ℕ} (hd : 0 < s.sum) :
    (radix s).eval 1 * (denominator s : ℤ) = -(s.sum.factorial : ℤ) := by
  simp [radix, zero_pow hd.ne', top_count]

lemma radix_at_zero (s : Multiset ℕ) : (radix s).eval 0 = 1 := by
  simp [radix]

lemma factor_unit {s : Multiset ℕ} {q : ℤ[X]} (hq : q ∣ radix s) :
    IsUnit (q.eval 0) := by
  obtain ⟨g,hg⟩ := hq
  have h := radix_at_zero s
  rw [hg, eval_mul] at h
  exact isUnit_iff_dvd_one.mpr ⟨_,h.symm⟩

end
end Granvik

namespace Granvik
open Polynomial OMA.S_oeis_a275345
noncomputable section

variable {p : ℕ} [Fact p.Prime]

def red (p : ℕ) (q : ℤ[X]) := q.map (Int.castRingHom (ZMod p))

lemma red_one (p : ℕ) (q : ℤ[X]) : (red p q).eval 1 = 0 ↔ (p : ℤ) ∣ q.eval 1 := by
  have h := eval_map_apply (p := q) (Int.castRingHom (ZMod p)) 1
  rw [map_one, Int.coe_castRingHom] at h
  rw [red, h, ZMod.intCast_zmod_eq_zero_iff_dvd]

lemma avoid_one {q : (ZMod p)[X]} (h : q.eval 1 ≠ 0) : IsCoprime (1-X) q := by
  have hc := (irreducible_X_sub_C (1 : ZMod p)).coprime_iff_not_dvd.mpr
    (mt dvd_iff_isRoot.mp h)
  rw [C_1] at hc
  rw [← neg_sub]
  exact hc.neg_left

lemma ramified_factor {F Q : ℤ[X]} (hd : Q ∣ F) (hp : ¬ (p : ℤ)^2 ∣ F.eval 1)
    (hq : (p : ℤ) ∣ Q.eval 1) {k : ℕ} (hk : (1-X)^k ∣ red p F) :
    (1-X)^k ∣ red p Q := by
  obtain ⟨R,rfl⟩ := hd
  have hn : ¬ (p : ℤ) ∣ R.eval 1 := by
    intro hr
    apply hp
    rw [eval_mul, sq]
    exact mul_dvd_mul hq hr
  have hc := avoid_one (mt (red_one p R).mp hn)
  rw [show red p (Q*R) = red p Q * red p R from Polynomial.map_mul _] at hk
  exact hc.pow_left.dvd_of_dvd_mul_right hk

lemma vanishes_one {Q : ℤ[X]} (hm : Q.Monic) (hdeg : 0 < Q.natDegree) {k : ℕ}
    (hk : red p Q ∣ (1-X)^k) : (p : ℤ) ∣ Q.eval 1 := by
  by_contra h
  have hc := avoid_one (mt (red_one p Q).mp h)
  have hunit : IsUnit (red p Q) := by
    rw [isUnit_iff_dvd_one]
    exact hc.symm.pow_right.dvd_of_dvd_mul_left (by rw [mul_one]; exact hk)
  have hd := natDegree_eq_zero_of_isUnit hunit
  rw [red, hm.natDegree_map] at hd
  omega

lemma degree_at_one {F Q : ℤ[X]} (hd : Q ∣ F) (hm : Q.Monic) (hdeg : 0 < Q.natDegree)
    (hp : ¬ (p : ℤ)^2 ∣ F.eval 1) {k : ℕ}
    (hf : (1-X)^k ∣ red p F) (hq : red p Q ∣ (1-X)^k) : Q.natDegree = k := by
  have hv := vanishes_one hm hdeg hq
  have hr := ramified_factor hd hp hv hf
  have hx : (1-X : (ZMod p)[X]) ≠ 0 := by
    rw [← neg_sub, neg_ne_zero, ← C_1]
    exact X_sub_C_ne_zero _
  have he := le_antisymm (natDegree_le_of_dvd hq (pow_ne_zero _ hx))
    (natDegree_le_of_dvd hr (hm.map _).ne_zero)
  rw [red, hm.natDegree_map, natDegree_pow, ← neg_sub, natDegree_neg, ← C_1,
    natDegree_X_sub_C, mul_one] at he
  exact he


variable {s t : Multiset ℕ} {u : ℝ}

lemma MatchAt.left_dvd (h : MatchAt s t u) : minpoly ℤ u ∣ radix s :=
  minpoly.isIntegrallyClosed_dvd h.integral (radix_eval h.hs h.sn h.hu h.hv h.es)

lemma MatchAt.red_dvd (h : MatchAt s t u) (p : ℕ) :
    red p (minpoly ℤ u) ∣ red p (radix s) :=
  Polynomial.map_dvd _ h.left_dvd

lemma MatchAt.bits_pow (h : MatchAt s t u) {k : ℕ} (hk : bits s = bits t + 2^k) :
    red 2 (minpoly ℤ u) ∣ (1-X)^(s.sum - bits s) :=
  two_bound h.hd hk (h.red_dvd 2) (h.flip.red_dvd 2)

lemma MatchAt.two_degree (h : MatchAt s t u) {k : ℕ} (hk : bits s = bits t + 2^k)
    (hv : ¬ (2:ℤ)^2 ∣ (radix s).eval 1) :
    (minpoly ℤ u).natDegree = s.sum - bits s := by
  refine degree_at_one h.left_dvd (minpoly.monic h.integral)
    (minpoly.natDegree_pos h.integral) (p := 2) (by simpa using hv) ?_ (h.bits_pow hk)
  rw [red, radix_mod_two]
  exact dvd_mul_right _ _

lemma MatchAt.four_dvd (h : MatchAt s t u) {k : ℕ} (hk : bits s = bits t + 2^k) :
    (2:ℤ)^2 ∣ (radix t).eval 1 := by
  by_contra hn
  have hp := h.bits_pow hk
  have hl := bits_le s
  have hd := h.hd
  have hlt : bits t < bits s := by rw [hk]; exact Nat.lt_add_of_pos_right (by positivity)
  have hv := vanishes_one (minpoly.monic h.integral) (minpoly.natDegree_pos h.integral) hp
  have hf : (1-X)^(t.sum - bits t) ∣ red 2 (radix t) := by
    rw [red, radix_mod_two]
    exact dvd_mul_right _ _
  have hh := ramified_factor h.flip.left_dvd (by simpa using hn) hv hf
  have hx : (1-X : (ZMod 2)[X]) ≠ 0 := by
    rw [← neg_sub, neg_ne_zero, ← C_1]
    exact X_sub_C_ne_zero _
  have hle := natDegree_le_of_dvd (hh.trans hp) (pow_ne_zero _ hx)
  rw [natDegree_pow, natDegree_pow, ← neg_sub, natDegree_neg, ← C_1, natDegree_X_sub_C,
    mul_one, mul_one] at hle
  have : 0 < 2^k := by positivity
  omega

end
end Granvik

namespace Granvik
open Polynomial OMA.S_oeis_a275345
noncomputable section

variable {s : Multiset ℕ} {p : ℕ} [Fact p.Prime]

lemma counts_cons (a : ℕ) (s : Multiset ℕ) (j : ℕ) :
    counts (a ::ₘ s) j = ((a+j).choose a : ℤ) * counts s j := by
  simp [counts, sigPolyVal, ← Nat.add_assoc]

lemma lucas_low {a : ℕ} (ha : a < p) (n : ℕ) :
    (n.choose a : ZMod p) = ((n%p).choose a : ZMod p) := by
  have h := (ZMod.natCast_eq_natCast_iff _ _ p).mpr
    (Choose.choose_modEq_choose_mod_mul_choose_div_nat (n := n) (k := a) (p := p))
  simpa [Nat.mod_eq_of_lt ha, Nat.div_eq_of_lt ha] using h

lemma periodic_counts (hp : ∀ e ∈ s, e < p) (i : ℕ) :
    (counts s (p+i) : ZMod p) = (counts s i : ZMod p) := by
  induction s using Multiset.induction_on with
  | empty => simp [counts,sigPolyVal]
  | cons a s ih =>
    have ha := hp a (Multiset.mem_cons_self _ _)
    rw [counts_cons, counts_cons, Int.cast_mul, Int.cast_mul, Int.cast_natCast,
      Int.cast_natCast, ih (fun e he => hp e (Multiset.mem_cons_of_mem he)),
      lucas_low ha, lucas_low ha (a+i), show a+(p+i) = p+(a+i) by omega, Nat.add_mod_left]

def chunk (s : Multiset ℕ) (r : ℕ) : ℤ[X] :=
  ∑ i ∈ Finset.range r, C (counts s i) * X^i

lemma chunk_sum (s : Multiset ℕ) (r : ℕ) :
    gen s.sum (counts s) = (1-X)^(s.sum+1) * chunk s r + X^r * offsetGen s r := by
  induction r with
  | zero => simp [chunk,offset_base]
  | succ r ih =>
    rw [ih, offset_step]
    unfold chunk
    rw [Finset.sum_range_succ]
    ring

lemma chunk_red (hp : ∀ e ∈ s, e < p) (hd : p ≤ s.sum + 1) :
    red p (gen s.sum (counts s)) = (1-X)^(s.sum+1-p) * red p (chunk s p) := by
  have ht : red p (offsetGen s p) = red p (gen s.sum (counts s)) :=
    gen_mod (periodic_counts hp) _
  have hc := congrArg (red p) (chunk_sum s p)
  unfold red at hc ht
  simp only [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_sub,
    map_X, Polynomial.map_one, ht] at hc
  have hx : (1-X : (ZMod p)[X]) ≠ 0 := by
    rw [← neg_sub, neg_ne_zero, ← C_1]
    exact X_sub_C_ne_zero _
  apply mul_left_cancel₀ (pow_ne_zero p hx)
  rw [← mul_assoc, ← pow_add, Nat.add_sub_of_le hd, sub_pow_char (p := p) _ _, one_pow, sub_mul, one_mul]
  exact sub_eq_of_eq_add hc

lemma radix_chunk (hp : ∀ e ∈ s, e < p) (hd : p ≤ s.sum + 1) :
    red p (radix s) = (1-X)^(s.sum+1-p) *
      ((1-X)^(p-1) - X^2 * red p (chunk s p)) := by
  have he := chunk_red hp hd
  have hpos := (Fact.out : p.Prime).pos
  unfold red at he ⊢
  simp only [radix, Polynomial.map_sub, Polynomial.map_pow, Polynomial.map_mul, Polynomial.map_one,
    map_X, he]
  rw [mul_sub, ← pow_add, show s.sum+1-p+(p-1) = s.sum by omega, mul_left_comm (X^2)]

end
end Granvik

namespace Granvik
open Polynomial OMA.S_oeis_a275345
noncomputable section

variable {s : Multiset ℕ} {p : ℕ} [Fact p.Prime]

lemma counts_no_zero {j : ℕ} (h : ∀ e ∈ s, e+j < p) : (counts s j : ZMod p) ≠ 0 := by
  induction s using Multiset.induction_on with
  | empty => simp [counts,sigPolyVal]
  | cons e s ih =>
    rw [counts_cons, Int.cast_mul, Int.cast_natCast]
    refine mul_ne_zero ?_ (ih (fun a ha => h a (Multiset.mem_cons_of_mem ha)))
    rw [Ne, ZMod.natCast_eq_zero_iff]
    intro hd
    have h' := dvd_mul_of_dvd_left (dvd_mul_of_dvd_left hd e.factorial) j.factorial
    rw [Nat.choose_symm_add, Nat.add_choose_mul_factorial_mul_factorial] at h'
    exact (h e (Multiset.mem_cons_self _ _)).not_ge
      ((Fact.out : p.Prime).dvd_factorial.mp h')

lemma chunk_coeff (s : Multiset ℕ) (p i : ℕ) : (red p (chunk s p)).coeff i =
    if i < p then (counts s i : ZMod p) else 0 := by
  by_cases h : i < p <;> simp [red, chunk, coeff_map, finsetSum_coeff, h]

lemma chunk_degree {a : ℕ} (ha : a ∈ s) (hm : ∀ e ∈ s, e ≤ a) (hp : a < p) :
    (red p (chunk s p)).natDegree = p - 1 - a := by
  apply le_antisymm
  · rw [natDegree_le_iff_coeff_eq_zero]
    intro i hi
    rw [chunk_coeff]
    split_ifs with h
    · obtain ⟨s,rfl⟩ := Multiset.exists_cons_of_mem ha
      rw [counts_cons, Int.cast_mul, Int.cast_natCast]
      have hd := (Fact.out : p.Prime).dvd_choose_add hp h (by omega)
      rw [(ZMod.natCast_eq_zero_iff _ _).mpr hd, zero_mul]
    · rfl
  · apply le_natDegree_of_ne_zero
    rw [chunk_coeff, if_pos (by omega)]
    exact counts_no_zero (fun e he => by have := hm e he; omega)

lemma large_prime_once {d : ℕ} (hd : d < 2*p) : ¬ p^2 ∣ d.factorial := by
  have hp := (Fact.out : p.Prime)
  have hh : d < p^2 := hd.trans_le (by have := hp.two_le; nlinarith)
  rw [hp.pow_dvd_iff_le_factorization (Nat.factorial_ne_zero _),
    Nat.factorization_factorial hp (Nat.log_lt_of_lt_pow' (by decide : 2 ≠ 0) hh)]
  rw [show Finset.Ico 1 2 = {1} by decide, Finset.sum_singleton, pow_one]
  exact not_le.mpr ((Nat.div_lt_iff_lt_mul hp.pos).mpr hd)

lemma once_radix (hd : 0 < s.sum) (h : s.sum < 2*p) : ¬ (p : ℤ)^2 ∣ (radix s).eval 1 := by
  intro hv
  have hh := dvd_mul_of_dvd_left hv (denominator s : ℤ)
  rw [radix_at_one hd, Int.dvd_neg] at hh
  apply large_prime_once h
  exact_mod_cast hh

end
end Granvik

namespace Granvik
open Polynomial OMA.S_oeis_a275345
noncomputable section

variable {s t : Multiset ℕ} {u : ℝ} {p : ℕ} [Fact p.Prime]

lemma MatchAt.small_avoid (h : MatchAt s t u) (hp : ∀ e ∈ s, e < p)
    (hd : s.sum < 2*p) (hg : (minpoly ℤ u).natDegree < s.sum+1-p) :
    IsCoprime (red p (minpoly ℤ u)) (1-X) := by
  apply IsCoprime.symm
  apply avoid_one
  intro hz
  have hq := (red_one p _).mp hz
  have hpos := (Fact.out : p.Prime).pos
  have hf : (1-X)^(s.sum+1-p) ∣ red p (radix s) := by
    rw [radix_chunk hp (by omega)]
    exact dvd_mul_right _ _
  have hdiv := ramified_factor h.left_dvd (once_radix (by omega) hd) hq hf
  have hm := minpoly.monic h.integral
  have hdeg := natDegree_le_of_dvd hdiv (hm.map _).ne_zero
  rw [red, hm.natDegree_map, natDegree_pow, ← neg_sub, natDegree_neg, ← C_1,
    natDegree_X_sub_C, mul_one] at hdeg
  omega

lemma MatchAt.block_dvd (h : MatchAt s t u) (hs : ∀ e ∈ s, e < p) (ht : ∀ e ∈ t, e < p)
    (hd : s.sum < 2*p) (hg : (minpoly ℤ u).natDegree < s.sum+1-p) :
    red p (minpoly ℤ u) ∣ red p (chunk s p) - red p (chunk t p) := by
  have hc := h.small_avoid hs hd hg
  have hx : IsCoprime (red p (minpoly ℤ u)) X := prime_to_X (h.red_dvd p)
  have l := h.red_dvd p
  have r := h.flip.red_dvd p
  rw [radix_chunk hs (by omega)] at l
  rw [radix_chunk ht (by rw [← h.hd]; omega), ← h.hd] at r
  have hm := dvd_sub (hc.pow_right.dvd_of_dvd_mul_left r) (hc.pow_right.dvd_of_dvd_mul_left l)
  rw [sub_sub_sub_cancel_left, ← mul_sub] at hm
  exact hx.pow_right.dvd_of_dvd_mul_left hm

lemma MatchAt.gap (h : MatchAt s t u) {a b : ℕ}
    (ha : a ∈ s) (hb : b ∈ t) (hsa : ∀ e ∈ s, e ≤ a) (htb : ∀ e ∈ t, e ≤ b)
    (hpa : a < p) (hpb : b < p) (hd : s.sum < 2*p)
    (hne : red p (chunk s p) ≠ red p (chunk t p)) :
    s.sum+1-p ≤ (minpoly ℤ u).natDegree ∨
      (minpoly ℤ u).natDegree + min a b + 2 ≤ p := by
  by_cases hg : s.sum+1-p ≤ (minpoly ℤ u).natDegree
  · exact Or.inl hg
  right
  have hdiv := h.block_dvd (fun e he => lt_of_le_of_lt (hsa e he) hpa)
    (fun e he => lt_of_le_of_lt (htb e he) hpb) hd (lt_of_not_ge hg)
  have hx : X ∣ red p (chunk s p) - red p (chunk t p) := by
    rw [X_dvd_iff, coeff_sub, chunk_coeff, chunk_coeff]
    simp [counts,sigPolyVal_one]
  have hc : IsCoprime (red p (minpoly ℤ u)) X := prime_to_X (h.red_dvd p)
  have hle := natDegree_le_of_dvd (hc.mul_dvd hdiv hx) (sub_ne_zero.mpr hne)
  have hm := minpoly.monic h.integral
  rw [natDegree_mul (show red p (minpoly ℤ u) ≠ 0 from (hm.map _).ne_zero) X_ne_zero, natDegree_X, red, hm.natDegree_map] at hle
  have hle' := hle.trans (natDegree_sub_le _ _)
  rw [chunk_degree ha hsa hpa, chunk_degree hb htb hpb] at hle'
  omega


lemma MatchAt.gap_of_ne (h : MatchAt s t u) {a b : ℕ}
    (ha : a ∈ s) (hb : b ∈ t) (hsa : ∀ e ∈ s, e ≤ a) (htb : ∀ e ∈ t, e ≤ b)
    (hpa : a < p) (hpb : b < p) (hd : s.sum < 2*p) (hne : a ≠ b) :
    s.sum+1-p ≤ (minpoly ℤ u).natDegree ∨
      (minpoly ℤ u).natDegree + min a b + 2 ≤ p := by
  apply h.gap ha hb hsa htb hpa hpb hd
  intro he
  have hh := congrArg natDegree he
  rw [chunk_degree ha hsa hpa, chunk_degree hb htb hpb] at hh
  omega

end
end Granvik

namespace Granvik
open Polynomial OMA.S_oeis_a275345
noncomputable section

variable {s t : Multiset ℕ} {u : ℝ} {p : ℕ} [Fact p.Prime]

lemma red_value (p : ℕ) (q : ℤ[X]) : (red p q).eval 1 = ((q.eval 1 : ℤ) : ZMod p) := by
  simpa [red] using eval_map_apply (p := q) (Int.castRingHom (ZMod p)) 1

lemma red_split {Q R : ℤ[X]} {H : (ZMod p)[X]}
    (hp : ∀ e ∈ s, e < p) (hd : p ≤ s.sum+1)
    (hq : radix s = Q*R) (hH : red p Q = (1-X)^(s.sum+1-p) * H) :
    -(red p (chunk s p)).eval 1 = H.eval 1 * ((R.eval 1 : ℤ) : ZMod p) := by
  have h := radix_chunk hp hd
  rw [hq, show red p (Q*R) = red p Q * red p R from Polynomial.map_mul _,
    hH, mul_assoc] at h
  have hx : (1-X : (ZMod p)[X]) ≠ 0 := by
    rw [← neg_sub, neg_ne_zero, ← C_1]
    exact X_sub_C_ne_zero _
  have he := congrArg (eval 1) (mul_left_cancel₀ (pow_ne_zero _ hx) h)
  have hp' : p-1 ≠ 0 := by have := (Fact.out : p.Prime).two_le; omega
  rw [eval_mul, red_value, eval_sub, eval_pow, eval_sub, eval_one, eval_X, sub_self,
    zero_pow hp', eval_mul, eval_pow, eval_X, one_pow, one_mul, zero_sub] at he
  exact he.symm

def weighted (s : Multiset ℕ) (p : ℕ) : ZMod p :=
  (red p (chunk s p)).eval 1 * (denominator s : ZMod p)

lemma MatchAt.weights (h : MatchAt s t u) (hs : ∀ e ∈ s, e < p) (ht : ∀ e ∈ t, e < p)
    (hd : s.sum < 2*p) (hp : p ≤ s.sum+1) (hv : (p : ℤ) ∣ (minpoly ℤ u).eval 1) :
    weighted s p = weighted t p := by
  have hpos : 0 < s.sum := by have := (Fact.out : p.Prime).two_le; omega
  have hf : (1-X)^(s.sum+1-p) ∣ red p (radix s) := by
    rw [radix_chunk hs hp]
    exact dvd_mul_right _ _
  obtain ⟨H,hH⟩ := ramified_factor h.left_dvd (once_radix hpos hd) hv hf
  obtain ⟨R,hR⟩ := h.left_dvd
  obtain ⟨S,hS⟩ := h.flip.left_dvd
  have he := red_split hs hp hR hH
  rw [h.hd] at hH hp
  have he' := red_split ht hp hS hH
  have hr := radix_at_one hpos
  have ht' := radix_at_one (show 0 < t.sum by rwa [← h.hd])
  rw [hR, eval_mul, mul_assoc, h.hd] at hr
  rw [hS, eval_mul, mul_assoc] at ht'
  have hn : (minpoly ℤ u).eval 1 ≠ 0 := by
    intro hz
    rw [hz,zero_mul] at hr
    have : (0 : ℤ) < t.sum.factorial := by positivity
    omega
  have hev := mul_left_cancel₀ hn (hr.trans ht'.symm)
  have hc := congrArg (Int.castRingHom (ZMod p)) hev
  simp only [map_mul, Int.coe_castRingHom, Int.cast_natCast] at hc
  unfold weighted
  apply neg_injective
  rw [← neg_mul, ← neg_mul, he, he', mul_assoc, mul_assoc, hc]


lemma MatchAt.mismatch (h : MatchAt s t u) (hs : ∀ e ∈ s, e < p) (ht : ∀ e ∈ t, e < p)
    (hd : s.sum < 2*p) (hp : p ≤ s.sum+1) (hw : weighted s p ≠ weighted t p) :
    red p (minpoly ℤ u) ∣ red p (chunk s p) - red p (chunk t p) := by
  have hc : IsCoprime (red p (minpoly ℤ u)) (1-X) := by
    apply IsCoprime.symm
    apply avoid_one
    exact fun hz => hw (h.weights hs ht hd hp ((red_one p _).mp hz))
  have hx : IsCoprime (red p (minpoly ℤ u)) X := prime_to_X (h.red_dvd p)
  have l := h.red_dvd p
  have r := h.flip.red_dvd p
  rw [radix_chunk hs hp] at l
  rw [radix_chunk ht (by rwa [← h.hd]), ← h.hd] at r
  have hm := dvd_sub (hc.pow_right.dvd_of_dvd_mul_left r) (hc.pow_right.dvd_of_dvd_mul_left l)
  rw [sub_sub_sub_cancel_left, ← mul_sub] at hm
  exact hx.pow_right.dvd_of_dvd_mul_left hm

lemma MatchAt.mismatch_bound (h : MatchAt s t u) {a b : ℕ}
    (ha : a ∈ s) (hb : b ∈ t) (hsa : ∀ e ∈ s, e ≤ a) (htb : ∀ e ∈ t, e ≤ b)
    (hpa : a < p) (hpb : b < p) (hd : s.sum < 2*p) (hp : p ≤ s.sum+1)
    (hw : weighted s p ≠ weighted t p) (hne : red p (chunk s p) ≠ red p (chunk t p)) :
    (minpoly ℤ u).natDegree + min a b + 2 ≤ p := by
  have hdiv := h.mismatch (fun e he => lt_of_le_of_lt (hsa e he) hpa)
    (fun e he => lt_of_le_of_lt (htb e he) hpb) hd hp hw
  have hx : X ∣ red p (chunk s p) - red p (chunk t p) := by
    rw [X_dvd_iff, coeff_sub, chunk_coeff, chunk_coeff]
    simp [counts,sigPolyVal_one]
  have hc : IsCoprime (red p (minpoly ℤ u)) X := prime_to_X (h.red_dvd p)
  have hle := natDegree_le_of_dvd (hc.mul_dvd hdiv hx) (sub_ne_zero.mpr hne)
  have hm := minpoly.monic h.integral
  rw [natDegree_mul (show red p (minpoly ℤ u) ≠ 0 from (hm.map _).ne_zero) X_ne_zero,
    natDegree_X, red, hm.natDegree_map] at hle
  have hle' := hle.trans (natDegree_sub_le _ _)
  rw [chunk_degree ha hsa hpa, chunk_degree hb htb hpb] at hle'
  omega

lemma MatchAt.near_prime (h : MatchAt s t u) {a b : ℕ}
    (ha : a ∈ s) (hb : b ∈ t) (hsa : ∀ e ∈ s, e ≤ a) (htb : ∀ e ∈ t, e ≤ b)
    (hpa : a < p) (hpb : b < p) (hd : s.sum < 2*p) (hp : p ≤ s.sum+1)
    (hnear : p ≤ min a b + 3) (hne : a ≠ b) : weighted s p = weighted t p := by
  by_contra hw
  have hdiff : red p (chunk s p) ≠ red p (chunk t p) := by
    intro he
    have hh := congrArg natDegree he
    rw [chunk_degree ha hsa hpa, chunk_degree hb htb hpb] at hh
    omega
  have hg := h.mismatch_bound ha hb hsa htb hpa hpb hd hp hw hdiff
  have hm := min_degree h.hu h.hv h.integral
  omega

end
end Granvik

namespace Granvik
open Polynomial OMA.S_oeis_a275345
noncomputable section

def growth (s : Multiset ℕ) (j : ℕ) : ℝ :=
  (s.map (fun e : ℕ => 1+(e : ℝ)/j)).prod

lemma ratio_one (a j : ℕ) (hj : 1 ≤ j) :
    (((a+j).choose a : ℕ) : ℝ) = ((a+j-1).choose a : ℝ) * (1+(a : ℝ)/j) := by
  obtain ⟨i, rfl⟩ := Nat.exists_eq_add_of_le hj
  have hh := Nat.add_one_mul_choose_eq (a+i) i
  rw [show a+(1+i) = a+i+1 by omega, Nat.add_sub_cancel, Nat.choose_symm_add,
    show a+i+1 = a+(i+1) by omega, Nat.choose_symm_add]
  rw [show a+i+1 = a+(i+1) by omega] at hh
  have he : ((a : ℝ)+(i+1)) * ((a+i).choose i : ℝ) =
      ((a+(i+1)).choose (i+1) : ℝ) * (i+1) := by exact_mod_cast hh
  push_cast
  field_simp
  linarith

lemma growth_step (s : Multiset ℕ) (j : ℕ) (hj : 1 ≤ j) :
    (sigPolyVal s (j+1) : ℝ) = (sigPolyVal s j : ℝ) * growth s j := by
  induction s using Multiset.induction_on with
  | empty => simp [growth, sigPolyVal]
  | cons a s ih =>
    unfold sigPolyVal growth at ih ⊢
    simp only [Multiset.map_cons, Multiset.prod_cons, Nat.cast_mul, ih,
      show a+(j+1)-1 = a+j by omega, ratio_one a j hj]
    ring

lemma growth_min (s : Multiset ℕ) (j : ℕ) :
    1+(s.sum : ℝ)/j ≤ growth s j := by
  induction s using Multiset.induction_on with
  | empty => simp [growth]
  | cons a s ih =>
    rw [Multiset.sum_cons, Nat.cast_add, add_div]
    have he : growth (a ::ₘ s) j = (1+(a : ℝ)/j)*growth s j := by simp [growth]
    rw [he]
    refine le_trans ?_ (mul_le_mul_of_nonneg_left ih (by positivity))
    nlinarith [show 0 ≤ ((a : ℝ)/j)*((s.sum : ℝ)/j) by positivity]

variable {s t : Multiset ℕ} {u : ℝ}

lemma MatchAt.growth_cross (h : MatchAt s t u) :
    ∃ j : ℕ, 1 ≤ j ∧ growth t j < growth s j := by
  by_contra! hg
  obtain ⟨j,hj,hlt⟩ := h.above
  suffices (sigPolyVal s j : ℝ) ≤ sigPolyVal t j by exact hlt.not_ge (by exact_mod_cast this)
  clear hlt
  induction j, hj using Nat.le_induction with
  | base => simp [sigPolyVal_one]
  | succ j hj ih =>
    rw [growth_step s j hj, growth_step t j hj]
    apply mul_le_mul ih (hg j hj) _ (by positivity)
    exact le_trans (by positivity) (growth_min s j)

lemma MatchAt.multi (h : MatchAt s t u) : 2 ≤ s.card := by
  by_contra! hd
  have hp := Multiset.card_pos.mpr h.sn
  obtain ⟨a,rfl⟩ := Multiset.card_eq_one.mp (show s.card = 1 by omega)
  obtain ⟨j,_,hj⟩ := h.growth_cross
  have he := growth_min t j
  rw [← h.hd, Multiset.sum_singleton] at he
  exact hj.not_ge (by simpa [growth] using he)

lemma MatchAt.large_part (h : MatchAt s t u) :
    (∃ a ∈ s, 3 ≤ a) ∨ (∃ a ∈ t, 3 ≤ a) := by
  by_contra! hn
  have hs : ∀ a ∈ s, a ≤ 2 := fun a ha => by have := hn.1 a ha; omega
  have ht : ∀ a ∈ t, a ≤ 2 := fun a ha => by have := hn.2 a ha; omega
  exact (h.fewer hs ht).not_ge (h.flip.fewer ht hs).le

end
end Granvik

namespace Granvik
open Polynomial OMA.S_oeis_a275345
noncomputable section

lemma growth_max (s : Multiset ℕ) (j : ℕ) :
    growth s j ≤ (1+1/(j : ℝ))^s.sum := by
  induction s using Multiset.induction_on with
  | empty => simp [growth]
  | cons a s ih =>
    have h : 1+(a : ℝ)/j ≤ (1+1/(j : ℝ))^a := by
      have hx : -2 ≤ 1/(j : ℝ) := le_trans (by norm_num : (-2 : ℝ) ≤ 0) (by positivity)
      simpa only [mul_one_div] using one_add_mul_le_pow hx a
    rw [Multiset.sum_cons, pow_add, show growth (a ::ₘ s) j =
      (1+(a : ℝ)/j)*growth s j by simp [growth]]
    exact mul_le_mul h ih ((show (0 : ℝ) ≤ 1+(s.sum : ℝ)/j by positivity).trans
      (growth_min s j)) (by positivity)

variable {s t : Multiset ℕ} {u : ℝ}

lemma MatchAt.repeated (h : MatchAt s t u) : ∃ a ∈ s, 2 ≤ a := by
  by_contra! he
  have hh : ∀ a ∈ s, a = 1 := fun a ha => by have := h.hs a ha; have := he a ha; omega
  obtain ⟨j,_,hj⟩ := h.flip.growth_cross
  have hu := growth_max t j
  rw [← h.hd, Multiset.eq_replicate_card.mpr hh] at hu
  rw [Multiset.eq_replicate_card.mpr hh] at hj
  exact hj.not_ge (by simpa [growth] using hu)

lemma MatchAt.degree_bounds (h : MatchAt s t u) :
    2 ≤ (minpoly ℤ u).natDegree ∧ (minpoly ℤ u).natDegree + 3 ≤ s.sum := by
  obtain ⟨a,ha,ha'⟩ := h.repeated
  obtain ⟨b,hb,hb'⟩ := h.flip.repeated
  have := h.shorter ha hb
  exact ⟨min_degree h.hu h.hv h.integral, by omega⟩

lemma MatchAt.consistent_degree (h : MatchAt s t u) :
    ∃ g : ℕ, 2 ≤ g ∧ g+3 ≤ s.sum ∧ ∀ p : ℕ, p.Prime →
      ∃ q : (ZMod p)[X], q.Monic ∧ q.natDegree = g ∧
        q ∣ red p (radix s) ∧ q ∣ red p (radix t) := by
  refine ⟨_, h.degree_bounds.1,h.degree_bounds.2, ?_⟩
  intro p hp
  let _ : Fact p.Prime := ⟨hp⟩
  have hm := minpoly.monic h.integral
  exact ⟨_, hm.map (Int.castRingHom (ZMod p)), hm.natDegree_map _, h.red_dvd p,
    h.flip.red_dvd p⟩

lemma MatchAt.proper_factor (h : MatchAt s t u) :
    ∃ q : ℤ[X], q.Monic ∧ Irreducible q ∧ IsUnit (q.eval 0) ∧
      2 ≤ q.natDegree ∧ q.natDegree + 3 ≤ s.sum ∧
      q ∣ radix s ∧ q ∣ radix t ∧ aeval u q = 0 :=
  ⟨minpoly ℤ u, minpoly.monic h.integral, minpoly.irreducible h.integral,
    factor_unit h.left_dvd, h.degree_bounds.1, h.degree_bounds.2, h.left_dvd,
    h.flip.left_dvd, minpoly.aeval _ _⟩

lemma reduce_to_large (excl : ∀ (s t : Multiset ℕ) (u : ℝ), MatchAt s t u →
    2 ≤ s.card → 2 ≤ t.card → (∃ a ∈ s, 3 ≤ a) → ¬ Irreducible (radix s) →
    5 ≤ s.sum → False) : OMA.R_oeis_a275345_R1.H2 := by
  apply sufficient
  intro s t u h
  have he := h.degree_bounds
  have htot := h.hd
  rcases h.large_part with ⟨a,ha,h3⟩ | ⟨a,ha,h3⟩
  · exact excl s t u h h.multi h.flip.multi ⟨a,ha,h3⟩ (h.reducible ha h3) (by omega)
  · exact excl t s u h.flip h.flip.multi h.multi ⟨a,ha,h3⟩
      (h.flip.reducible ha h3) (by omega)

end
end Granvik

namespace Granvik
open Polynomial OMA.S_oeis_a275345
noncomputable section

def residual (s : Multiset ℕ) (p : ℕ) : (ZMod p)[X] :=
  (1-X)^(p-1) - X^2 * red p (chunk s p)

lemma residual_ne (s : Multiset ℕ) (p : ℕ) [Fact p.Prime] : residual s p ≠ 0 := by
  intro h
  have h0 := congrArg (eval 0) h
  simp [residual] at h0

variable {s t : Multiset ℕ} {u : ℝ} {p : ℕ} [Fact p.Prime]

lemma MatchAt.gcd_bound (h : MatchAt s t u) :
    (minpoly ℤ u).natDegree ≤ (gcd (red p (radix s)) (red p (radix t))).natDegree := by
  have hn : red p (radix s) ≠ 0 := by
    intro h0
    have := congrArg (eval 0) h0
    simp [red, radix] at this
  have hd := natDegree_le_of_dvd (dvd_gcd (h.red_dvd p) (h.flip.red_dvd p))
    (ne_zero_of_dvd_ne_zero hn (gcd_dvd_left _ _))
  rwa [red, (minpoly.monic h.integral).natDegree_map] at hd

lemma MatchAt.residual_bound (h : MatchAt s t u) (hs : ∀ e ∈ s, e < p)
    (ht : ∀ e ∈ t, e < p) (hp : p ≤ s.sum+1)
    (hc : IsCoprime (red p (minpoly ℤ u)) (1-X)) :
    (minpoly ℤ u).natDegree ≤ (gcd (residual s p) (residual t p)).natDegree := by
  have l := h.red_dvd p
  have r := h.flip.red_dvd p
  rw [radix_chunk hs hp] at l
  rw [radix_chunk ht (by rwa [← h.hd])] at r
  have hv : red p (minpoly ℤ u) ∣ gcd (residual s p) (residual t p) :=
    dvd_gcd (hc.pow_right.dvd_of_dvd_mul_left l) (hc.pow_right.dvd_of_dvd_mul_left r)
  have hd := natDegree_le_of_dvd hv
    (ne_zero_of_dvd_ne_zero (residual_ne s p) (gcd_dvd_left _ _))
  rwa [red, (minpoly.monic h.integral).natDegree_map] at hd

lemma MatchAt.residual_test (h : MatchAt s t u) (hs : ∀ e ∈ s, e < p) (ht : ∀ e ∈ t, e < p)
    (hd : s.sum < 2*p) (hp : p ≤ s.sum+1) :
    (minpoly ℤ u).natDegree ≤ (gcd (residual s p) (residual t p)).natDegree ∨
    (weighted s p = weighted t p ∧ s.sum+1-p ≤ (minpoly ℤ u).natDegree) := by
  by_cases hc : IsCoprime (red p (minpoly ℤ u)) (1-X)
  · exact Or.inl (h.residual_bound hs ht hp hc)
  have hz : (red p (minpoly ℤ u)).eval 1 = 0 :=
    by_contra fun hn => hc (avoid_one hn).symm
  exact Or.inr ⟨h.weights hs ht hd hp ((red_one p _).mp hz),
    le_of_not_gt (fun hg => hc (h.small_avoid hs hd hg))⟩


lemma MatchAt.straddle (h : MatchAt s t u) {a : ℕ} (ha : a ∈ s) (ha' : p ≤ a)
    (ht : ∀ e ∈ t, e < p) (hd : s.sum < 2*p) :
    (minpoly ℤ u).natDegree ≤ (gcd (red p (radix s)) (residual t p)).natDegree := by
  have hp := (Fact.out : p.Prime)
  have hle := Multiset.le_sum_of_mem ha
  have hpos : 0 < s.sum := hp.pos.trans_le (ha'.trans hle)
  have hden : (p : ℤ) ∣ (denominator s : ℤ) := by
    obtain ⟨r,rfl⟩ := Multiset.exists_cons_of_mem ha
    have hv : p ∣ denominator (a ::ₘ r) := by
      rw [denominator, Multiset.map_cons, Multiset.prod_cons]
      exact dvd_mul_of_dvd_left (hp.dvd_factorial.mpr ha') _
    exact_mod_cast hv
  have hc : IsCoprime (red p (minpoly ℤ u)) (1-X) := by
    apply IsCoprime.symm
    apply avoid_one
    intro hz
    have hq := (red_one p _).mp hz
    obtain ⟨r,hr⟩ := h.left_dvd
    have hv : (p : ℤ) ∣ (radix s).eval 1 := by
      rw [hr, eval_mul]
      exact dvd_mul_of_dvd_left hq _
    have hbad := mul_dvd_mul hv hden
    rw [radix_at_one hpos, Int.dvd_neg, ← sq] at hbad
    exact large_prime_once hd (by exact_mod_cast hbad)
  have hr := h.flip.red_dvd p
  rw [radix_chunk ht (by rw [← h.hd]; omega)] at hr
  have hv : red p (minpoly ℤ u) ∣ gcd (red p (radix s)) (residual t p) :=
    dvd_gcd (h.red_dvd p) (hc.pow_right.dvd_of_dvd_mul_left hr)
  have hg := natDegree_le_of_dvd hv
    (ne_zero_of_dvd_ne_zero (residual_ne t p) (gcd_dvd_right _ _))
  rwa [red, (minpoly.monic h.integral).natDegree_map] at hg

end
end Granvik

namespace Granvik
open Polynomial OMA.S_oeis_a275345
noncomputable section

variable {s t : Multiset ℕ} {u : ℝ} {p : ℕ} [Fact p.Prime]

lemma MatchAt.lift_dvd (h : MatchAt s t u) {A B J : ℤ[X]}
    (he : radix s * B - radix t * A = C (p : ℤ) * J) :
    minpoly ℤ u ∣ J := by
  apply minpoly.isIntegrallyClosed_dvd h.integral
  have hz := congrArg (aeval u) he
  rw [map_sub, map_mul, map_mul, map_mul, radix_eval h.hs h.sn h.hu h.hv h.es,
    radix_eval h.ht h.tn h.hu h.hv h.et, zero_mul, zero_mul, sub_zero, aeval_C] at hz
  apply (mul_eq_zero.mp hz.symm).resolve_left
  have hp := (Fact.out : p.Prime).pos
  simp [hp.ne']

lemma MatchAt.lift_test (h : MatchAt s t u) {A B J : ℤ[X]}
    (he : radix s * B - radix t * A = C (p : ℤ) * J)
    (hs : ∀ e ∈ s, e < p) (ht : ∀ e ∈ t, e < p) (hd : s.sum < 2*p)
    (hp : p ≤ s.sum+1) :
    (minpoly ℤ u).natDegree ≤ (gcd (residual s p) (residual t p)).natDegree ∨
      (1-X)^(s.sum+1-p) ∣ red p J := by
  by_cases hz : (red p (minpoly ℤ u)).eval 1 = 0
  · have hv := (red_one p _).mp hz
    have hpos : 0 < s.sum := by have := (Fact.out : p.Prime).two_le; omega
    have hf : (1-X)^(s.sum+1-p) ∣ red p (radix s) := by
      rw [radix_chunk hs hp]
      exact dvd_mul_right _ _
    have hh := ramified_factor h.left_dvd (once_radix hpos hd) hv hf
    exact Or.inr (hh.trans (Polynomial.map_dvd _ (h.lift_dvd he)))
  exact Or.inl (h.residual_bound hs ht hp (avoid_one hz).symm)

end
end Granvik

#print axioms Granvik.sufficient
#print axioms Granvik.MatchAt.deficit
#print axioms Granvik.reduce_to_large
#print axioms Granvik.MatchAt.proper_factor
#print axioms Granvik.MatchAt.near_prime
#print axioms Granvik.MatchAt.gap_of_ne
#print axioms Granvik.MatchAt.residual_test
#print axioms Granvik.MatchAt.straddle
#print axioms Granvik.MatchAt.lift_test
