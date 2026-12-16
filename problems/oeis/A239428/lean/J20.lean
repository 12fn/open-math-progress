import J19
namespace A239428.Cyclic
open OMA.S_oeis_a239428 Finset ZMod AddChar
open scoped Classical ComplexConjugate
noncomputable section
variable {P : ℕ} [NeZero P] {A : Finset (ZMod P)} {L T : Finset ℕ} {a b m n k r d : ℕ}

def riesz (L : Finset ℕ) (x : ZMod P) : ℝ :=
  ∏ a ∈ L, (1 + (phase a x).re / 8)

def twist (P : ℕ) [NeZero P] (L : Finset ℕ) (a : ℕ) : ℂ :=
  ∑ x : ZMod P, (riesz L x:ℂ) * phase a x

theorem split_phase (z : ℂ) :
    ((1+z.re/8:ℝ):ℂ) = 1 + (z + conj z)/16 := by
  apply Complex.ext <;> simp; ring

theorem twist_insert (ha : a ∉ L) (h : a ≤ b) :
    twist P (insert a L) b =
      twist P L b + (twist P L (b+a) + twist P L (b-a))/16 := by
  unfold twist
  rw [← sum_add_distrib,Finset.sum_div,← sum_add_distrib]
  apply sum_congr rfl
  intro x hx
  rw [riesz,prod_insert ha,Complex.ofReal_mul,split_phase,phase_plus,phase_sub h,riesz]
  ring

theorem twist_empty (hb : 0 < b) (hp : b < P) : twist P ∅ b = 0 := by
  have h : (b:ZMod P) ≠ 0 := by
    intro he
    have hh := congrArg ZMod.val he
    rw [val_natCast_of_lt hp,val_zero] at hh
    omega
  simp only [twist,riesz,prod_empty,Complex.ofReal_one,one_mul,phase,Spectrum.orth,if_neg h]

theorem twist_vanish (hl : (∑ a ∈ L, a) < b) (hu : b+(∑ a ∈ L, a) < P) :
    twist P L b = 0 := by
  induction L using Finset.induction_on generalizing b with
  | empty => simp only [sum_empty,add_zero] at hl hu;exact twist_empty hl hu
  | @insert a L ha ih =>
    rw [sum_insert ha] at hl hu
    rw [twist_insert ha (by omega),ih (b:=b) (by omega) (by omega),
      ih (b:=b+a) (by omega) (by omega),ih (b:=b-a) (by omega) (by omega)]
    norm_num

end
end A239428.Cyclic
