import J25
namespace A239428.Cyclic
open OMA.S_oeis_a239428 Finset ZMod AddChar
open scoped Classical ComplexConjugate
noncomputable section
variable {P : ℕ} [NeZero P] {A : Finset (ZMod P)} {L T : Finset ℕ} {a b m n k r d : ℕ}

variable {z w : ZMod P}

theorem High.strong (ha : A.Nonempty) (hz : High A z) (hw : High A w) :
    Strong A (z-w).val := by
  have he (x : ZMod P) (_ : x ∈ A) :
      2*(stdAddChar (z*x)).re+2*(stdAddChar (w*x)).re-3 ≤ (phase (z-w).val x).re := by
    rw [phase,ZMod.natCast_zmod_val,sub_mul,sub_eq_add_neg (z*x),map_add_eq_mul,map_neg_eq_conj]
    exact gap (norm_apply ..) (norm_apply ..)
  have h := sum_le_sum he
  rw [sum_sub_distrib,sum_add_distrib,sum_const,nsmul_eq_mul,← mul_sum,← mul_sum,
    ← mu_real ha,← mu_real ha] at h
  have hp := Nat.cast_pos (α:=ℝ) |>.mpr (card_pos.mpr ha)
  unfold High at hz hw
  unfold Strong
  linarith only [h,mul_lt_mul_of_pos_right hz hp,mul_lt_mul_of_pos_right hw hp]

def important (A : Finset (ZMod P)) :=
  (Icc 1 (P/2)).filter (Strong A)

theorem High.orient (ha : A.Nonempty) (hz : High A z) (hw : High A w) (hne : z ≠ w) :
    (z-w).val ∈ important A ∨ (w-z).val ∈ important A := by
  have hp : 0 < (z-w).val := ZMod.val_pos.mpr (sub_ne_zero.mpr hne)
  have hn : 0 < (w-z).val := ZMod.val_pos.mpr (sub_ne_zero.mpr (Ne.symm hne))
  have ht : (w-z).val = P-(z-w).val := by
    have : NeZero (z-w) := ⟨sub_ne_zero.mpr hne⟩
    rw [← neg_sub z w,ZMod.val_neg_of_ne_zero]
  rcases le_or_gt (z-w).val (P/2) with hu|hu
  · exact Or.inl (mem_filter.mpr ⟨mem_Icc.mpr ⟨hp,hu⟩,High.strong ha hz hw⟩)
  exact Or.inr (mem_filter.mpr ⟨mem_Icc.mpr ⟨hn,by omega⟩,High.strong ha hw hz⟩)

theorem bands (hd : P ≤ 2^d*A.card) :
    ∃ L : Finset ℕ, L.card ≤ 32*d ∧ (∀ a ∈ L, 0 < a ∧ 2*a ≤ P) ∧
      ∀ b ∈ important A, ∃ a ∈ L, a ≤ b ∧ b < 2*a := by
  obtain ⟨L,hL,hl,hc⟩ := select (important A)
    (fun a h => (mem_Icc.mp (mem_filter.mp h).1).1)
  have ht (a) (ha : a ∈ L) : 2*a ≤ P := by
    have := (mem_Icc.mp (mem_filter.mp (hL ha)).1).2
    omega
  exact ⟨L,hl.size ht (fun a h => (mem_filter.mp (hL h)).2) hd,
    fun a h => ⟨(hl a h).1,ht a h⟩,hc⟩

end
end A239428.Cyclic
