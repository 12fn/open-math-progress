import J20
namespace A239428.Cyclic
open OMA.S_oeis_a239428 Finset ZMod AddChar
open scoped Classical ComplexConjugate
noncomputable section
variable {P : ℕ} [NeZero P] {A : Finset (ZMod P)} {L T : Finset ℕ} {a b m n k r d : ℕ}

theorem untwist_insert (ha : a ∉ L) (hp : a ≤ P) :
    twist P (insert a L) 0 =
      twist P L 0 + (twist P L a + twist P L (P-a))/16 := by
  unfold twist
  rw [← sum_add_distrib,Finset.sum_div,← sum_add_distrib]
  apply sum_congr rfl
  intro x hx
  rw [riesz,prod_insert ha,Complex.ofReal_mul,split_phase,phase_origin,phase_cancel a x hp,riesz]
  ring

theorem Spaced.total (ht : Spaced L) (hp : ∀ a ∈ L, 2*a ≤ P) :
    twist P L 0 = P := by
  induction L using Finset.strongInductionOn with
  | _ L ih =>
    rcases L.eq_empty_or_nonempty with he|he
    · simp [he,twist,riesz,phase_origin]
    let a := L.max' he
    have ha : a ∈ L := L.max'_mem he
    have hl : ∑ x ∈ L.erase a, x < a := ht.remove he
    have hu := hp a ha
    have hv : twist P (L.erase a) a = 0 := twist_vanish hl (by omega)
    have hw : twist P (L.erase a) (P-a) = 0 := twist_vanish (by omega) (by omega)
    have hs := ih _ (erase_ssubset ha) (ht.sub (erase_subset ..)) (fun _ h => hp _ (mem_erase.mp h).2)
    have hh := untwist_insert (notMem_erase a L) (by omega : a ≤ P)
    rw [insert_erase ha,hv,hw,hs] at hh
    simpa using hh

theorem Spaced.sum (ht : Spaced L) (hp : ∀ a ∈ L, 2*a ≤ P) :
    ∑ x : ZMod P, riesz L x = (P:ℝ) := by
  apply Complex.ofReal_injective
  simpa only [Complex.ofReal_sum,Complex.ofReal_natCast,twist,phase_origin,mul_one]
    using ht.total hp

theorem phase_range (a : ℕ) (x : ZMod P) : |(phase a x).re| ≤ 1 :=
  (Complex.abs_re_le_norm _).trans_eq (phase_unit ..)

theorem riesz_nonneg (L : Finset ℕ) (x : ZMod P) : 0 ≤ riesz L x := by
  exact prod_nonneg fun a _ => by linarith only [(abs_le.mp (phase_range a x)).1]

end
end A239428.Cyclic
