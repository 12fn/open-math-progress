import SlopeG
namespace Granvik
open Polynomial OMA.S_oeis_a275345
noncomputable section

variable {p a b i : ℕ} {s : Multiset ℕ} [Fact p.Prime]

lemma big_zero (ha : a < p) (hi : i < p) (hai : p ≤ a+i) (s : Multiset ℕ) :
    (counts (a ::ₘ s) i : ZMod p) = 0 := by
  rw [counts_cons,Int.cast_mul,Int.cast_natCast,
    (ZMod.natCast_eq_zero_iff _ _).mpr ((Fact.out : p.Prime).dvd_choose_add ha hi hai),zero_mul]

lemma slope_zero (hs : ∀ e ∈ s, e < p) (ha : a < p) (hb : b < p)
    (hi : i < p) (hai : p ≤ a+i) (hbi : p ≤ b+i) :
    (slope (a ::ₘ b ::ₘ s) p i : ZMod p) = 0 := by
  have hbase : ∀ e ∈ b ::ₘ s, e < p := Multiset.forall_mem_cons.mpr ⟨hb,hs⟩
  induction a with
  | zero => omega
  | succ a ih =>
    apply mul_left_cancel₀ (small_succ_ne ha)
    rw [slope_step hbase ha, counts_cons, Int.cast_mul,big_zero hb hi hbi, mul_zero,add_zero,mul_zero]
    by_cases h : p ≤ a+i
    · rw [ih (by omega) h, mul_zero]
    · rw [← Nat.cast_add, ← Nat.cast_add_one, show a+i+1=p by omega, ZMod.natCast_self, zero_mul]

lemma slope_not_zero (hs : ∀ e ∈ s, e+i < p) (ha : a < p) (hi : i < p) (hai : p ≤ a+i) :
    (slope (a ::ₘ s) p i : ZMod p) ≠ 0 := by
  have hx : ∀ e ∈ s, e < p := fun e he => by have := hs e he; omega
  induction a with
  | zero => omega
  | succ a ih =>
    intro hz
    have he := slope_step hx ha i
    rw [hz,mul_zero] at he
    by_cases h : p ≤ a+i
    · rw [big_zero (by omega : a < p) hi h, add_zero] at he
      have hn : (a : ZMod p)+i+1 ≠ 0 := by
        rw [← Nat.cast_add,← Nat.cast_add_one,Ne,ZMod.natCast_eq_zero_iff]
        intro hd
        have hl := Nat.le_of_dvd (by omega : 0 < a+i+1-p) (Nat.dvd_sub hd (dvd_refl p))
        omega
      exact mul_ne_zero hn (ih (by omega) h) he.symm
    · rw [← Nat.cast_add, ← Nat.cast_add_one, show a+i+1=p by omega, ZMod.natCast_self,
        zero_mul,zero_add] at he
      exact counts_no_zero (s := a ::ₘ s) (j := i) (p := p)
        (Multiset.forall_mem_cons.mpr ⟨by omega,hs⟩) he.symm


lemma second_coeff (s : Multiset ℕ) (p i : ℕ) : (red p (secondBlock s p)).coeff i =
    if i < p then (slope s p i : ZMod p) else 0 := by
  by_cases h : i < p <;> simp [red, secondBlock, coeff_map, finsetSum_coeff, h]

lemma second_le (hs : ∀ e ∈ s, e ≤ b) (ha : a < p) (hb : b ≤ a) :
    (red p (secondBlock (a ::ₘ b ::ₘ s) p)).natDegree ≤ p-1-b := by
  rw [natDegree_le_iff_coeff_eq_zero]
  intro i hi
  rw [second_coeff]
  split_ifs with h
  · apply slope_zero _ ha (by omega) h (by omega) (by omega)
    intro e he
    have := hs e he
    omega
  · rfl

lemma second_deg (hs : ∀ e ∈ s, e ≤ b) (ha : a < p) (hb : b < a) :
    (red p (secondBlock (a ::ₘ b ::ₘ s) p)).natDegree = p-1-b := by
  apply le_antisymm (second_le hs ha hb.le)
  apply le_natDegree_of_ne_zero
  rw [second_coeff,if_pos (by omega)]
  apply slope_not_zero _ ha (by omega) (by omega)
  rw [Multiset.forall_mem_cons]
  exact ⟨by omega,fun e he => by have := hs e he; omega⟩

lemma topDegree (hs : ∀ e ∈ s, e ≤ b) (ha : a < p) (hb : b ≤ a) :
    (red p (chunk (a ::ₘ b ::ₘ s) p)).natDegree = p-1-a := by
  apply chunk_degree (Multiset.mem_cons_self _ _) _ ha
  exact Multiset.forall_mem_cons.mpr ⟨le_rfl,Multiset.forall_mem_cons.mpr
    ⟨hb, fun e he => (hs e he).trans hb⟩⟩

lemma chunk_ne (s : Multiset ℕ) (p : ℕ) [Fact p.Prime] : red p (chunk s p) ≠ 0 := by
  intro hz
  have hh := congrArg (fun f => coeff f 0) hz
  change (red p (chunk s p)).coeff 0 = (0 : (ZMod p)[X]).coeff 0 at hh
  rw [chunk_coeff, if_pos (Fact.out : p.Prime).pos] at hh
  simp [counts,sigPolyVal_one] at hh

end
end Granvik
