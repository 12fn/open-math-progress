import LiftG
namespace Granvik
open Polynomial OMA.S_oeis_a275345
noncomputable section

def slope (s : Multiset ℕ) (p i : ℕ) : ℤ :=
  (counts s (p+i)-counts s i) / p

variable {p a i : ℕ} {s : Multiset ℕ} [Fact p.Prime]

lemma slope_mul (hs : ∀ e ∈ s, e < p) (j : ℕ) :
    (p : ℤ) * slope s p j = counts s (p+j) - counts s j := by
  apply Int.mul_ediv_cancel'
  rw [← ZMod.intCast_zmod_eq_zero_iff_dvd,Int.cast_sub,periodic_counts hs,sub_self]

lemma fraction_step (s : Multiset ℕ) (a i : ℕ) :
    ((a : ℤ)+1) * counts ((a+1) ::ₘ s) i = (a+i+1 : ℤ) * counts (a ::ₘ s) i := by
  rw [counts_cons, counts_cons, show a+1+i = a+i+1 by omega,
      ← mul_assoc, ← mul_assoc]
  have h := Nat.add_one_mul_choose_eq (a+i) a
  rw [mul_comm _ (a+1)] at h
  congr 1
  exact_mod_cast h.symm

lemma slope_step (hs : ∀ e ∈ s, e < p) (ha : a+1 < p) (i : ℕ) :
    ((a : ZMod p)+1) * (slope ((a+1) ::ₘ s) p i : ZMod p) =
    ((a : ZMod p)+i+1) * (slope (a ::ₘ s) p i : ZMod p) + counts (a ::ₘ s) i := by
  have hs' : ∀ e ∈ a ::ₘ s, e < p := by simp [show a < p by omega]; exact hs
  have he : ((a : ℤ)+1) * slope ((a+1) ::ₘ s) p i =
      ((a : ℤ)+i+1) * slope (a ::ₘ s) p i + counts (a ::ₘ s) (p+i) := by
    have hp : (p : ℤ) ≠ 0 := by exact_mod_cast (Fact.out : p.Prime).ne_zero
    apply mul_left_cancel₀ hp
    rw [mul_left_comm, slope_mul (by simp [ha]; exact hs), mul_add (p : ℤ), mul_left_comm (p : ℤ),
      slope_mul hs', mul_sub, fraction_step, fraction_step]
    push_cast
    ring
  have hv := congrArg (Int.castRingHom (ZMod p)) he
  simpa only [Int.coe_castRingHom, Int.cast_add, Int.cast_one, Int.cast_mul, Int.cast_natCast,
    periodic_counts hs'] using hv


lemma small_succ_ne (ha : a+1 < p) : (a : ZMod p)+1 ≠ 0 := by
  rw [← Nat.cast_add_one,Ne,ZMod.natCast_eq_zero_iff]
  exact fun h => ha.not_ge (Nat.le_of_dvd (by omega) h)

lemma slope_period (hs : ∀ e ∈ s, e < p) (i : ℕ) :
    (slope s p (p+i) : ZMod p) = (slope s p i : ZMod p) := by
  induction s using Multiset.induction_on with
  | empty => simp [slope,counts,sigPolyVal]
  | cons a s ih =>
    rw [Multiset.forall_mem_cons] at hs
    specialize ih hs.2
    obtain ⟨ha,hs⟩ := hs
    induction a with
    | zero => simpa [slope,counts_cons] using ih
    | succ a hi =>
      apply mul_left_cancel₀ (small_succ_ne ha)
      have hs' : ∀ e ∈ a ::ₘ s, e < p := Multiset.forall_mem_cons.mpr ⟨by omega,hs⟩
      rw [slope_step hs ha, slope_step hs ha, hi (by omega), periodic_counts hs']
      simp

lemma slope_gen (hs : ∀ e ∈ s, e < p) :
    C (p : ℤ) * gen s.sum (slope s p) = offsetGen s p - gen s.sum (counts s) := by
  suffices hl : ∀ (d : ℕ) (f g l : ℕ → ℤ), (∀ i, (p : ℤ) * l i = f i - g i) →
      C (p : ℤ) * gen d l = gen d f - gen d g from hl _ _ _ _ (slope_mul hs)
  intro d
  induction d with
  | zero =>
    intro f g l h
    rw [gen,gen,gen,← map_mul,h, map_sub]
  | succ d ih =>
    intro f g l h
    have h1 := ih (fwdDiff 1 f) (fwdDiff 1 g) (fwdDiff 1 l) (by
      intro i
      simp only [fwdDiff,mul_sub,h]
      ring)
    have h2 := congrArg (C : ℤ →+* ℤ[X]) (h 0)
    rw [map_mul,map_sub] at h2
    simp only [gen]
    linear_combination (1-X)^(d+1) * h2 + X*h1


lemma slope_diff (hs : ∀ e ∈ s, e < p) :
    (fwdDiff 1)^[s.sum+1] (slope s p) = 0 := by
  have hf : (p : ℤ) • slope s p = (fun i => counts s (p+i)) - counts s :=
    funext (slope_mul hs)
  have he := congrArg ((fwdDiff 1)^[s.sum+1]) hf
  have hh (f g : ℕ → ℤ) (n : ℕ) : (fwdDiff 1)^[n] (f-g) =
      (fwdDiff 1)^[n] f - (fwdDiff 1)^[n] g := by
    induction n with
    | zero => rfl
    | succ n ih =>
      rw [Function.iterate_succ_apply',Function.iterate_succ_apply',Function.iterate_succ_apply',ih]
      ext
      simp [fwdDiff]
      ring
  rw [hh, counts_diff, offset_diff, sub_zero, fwdDiff_iter_const_smul] at he
  exact (smul_eq_zero.mp he).resolve_left (by exact_mod_cast (Fact.out : p.Prime).ne_zero)

def secondBlock (s : Multiset ℕ) (p : ℕ) : ℤ[X] :=
  ∑ i ∈ Finset.range p, C (slope s p i) * X^i

lemma slope_block (hs : ∀ e ∈ s, e < p) (hd : p ≤ s.sum+1) :
    red p (gen s.sum (slope s p)) = (1-X)^(s.sum+1-p) * red p (secondBlock s p) := by
  have he (r : ℕ) : gen s.sum (slope s p) =
      (1-X)^(s.sum+1) * (∑ i ∈ Finset.range r, C (slope s p i) * X^i) +
       X^r * gen s.sum (fun i => slope s p (r+i)) := by
    induction r with
    | zero => simp
    | succ r ih =>
      have hh : (fwdDiff 1)^[s.sum+1] (fun i => slope s p (r+i)) = 0 := by
        rw [show (fun i => slope s p (r+i)) = (fun i => slope s p (i+r)) by ext;rw [add_comm r]]
        ext i
        rw [fwdDiff_iter_comp_add,slope_diff hs]; rfl
      rw [ih, gen_tail _ _ hh, Finset.sum_range_succ]
      rw [show (fun i : ℕ => slope s p (r+(i+1))) = (fun i => slope s p (r+1+i)) by
        ext i; rw [show r+(i+1)=r+1+i by omega],add_zero]
      ring
  have ht : red p (gen s.sum (fun i => slope s p (p+i))) = red p (gen s.sum (slope s p)) :=
    gen_mod (slope_period hs) _
  have hc := congrArg (red p) (he p)
  unfold secondBlock red at *
  simp only [Polynomial.map_add,Polynomial.map_mul,Polynomial.map_pow,Polynomial.map_sub,
    map_X,Polynomial.map_one,ht] at hc
  have hx : (1-X : (ZMod p)[X]) ≠ 0 := by
    rw [← neg_sub, neg_ne_zero, ← C_1]
    exact X_sub_C_ne_zero _
  apply mul_left_cancel₀ (pow_ne_zero p hx)
  rw [← mul_assoc, ← pow_add, Nat.add_sub_of_le hd, sub_pow_char (p := p) _ _, one_pow,
    sub_mul, one_mul]
  exact sub_eq_of_eq_add hc

end
end Granvik
