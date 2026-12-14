import J18
namespace A239428.Cyclic
open OMA.S_oeis_a239428 Finset ZMod AddChar
open scoped Classical ComplexConjugate
noncomputable section
variable {P : ℕ} [NeZero P] {A : Finset (ZMod P)} {L T : Finset ℕ} {a b m n k r d : ℕ}

theorem Spaced.small (h : Spaced L) (hl : L.Nonempty) :
    ∑ a ∈ L, a < 2*L.max' hl := by
  induction L using Finset.strongInductionOn with
  | _ L ih =>
    let x := L.max' hl
    have hx : x ∈ L := max'_mem .. 
    have hp := (h x hx).1
    have he : (∑ a ∈ L, a) = x + ∑ a ∈ L.erase x, a :=
      (add_sum_erase _ (fun a => a) hx).symm
    rw [he]
    change x+_ < 2*x
    rcases (L.erase x).eq_empty_or_nonempty with hh|hh
    · simp only [hh,sum_empty];omega
    have ht := ih _ (erase_ssubset hx) (h.sub (erase_subset ..)) hh
    have hu := mem_erase.mp ((L.erase x).max'_mem hh)
    have hs := (h x hx).2 _ hu.2 (lt_of_le_of_ne (le_max' _ _ hu.2) hu.1)
    omega

theorem Spaced.remove (h : Spaced L) (hl : L.Nonempty) :
    ∑ a ∈ L.erase (L.max' hl), a < L.max' hl := by
  have ht := h.small hl
  rw [← add_sum_erase _ (fun a => a) (L.max'_mem hl)] at ht
  omega

def phase (a : ℕ) (x : ZMod P) : ℂ := stdAddChar ((a:ZMod P)*x)

theorem phase_unit (a : ℕ) (x : ZMod P) : ‖phase a x‖ = 1 := norm_apply ..

theorem phase_plus (a b : ℕ) (x : ZMod P) :
    phase (a+b) x = phase a x * phase b x := by
  simp only [phase,Nat.cast_add,add_mul,map_add_eq_mul]

theorem phase_cancel (a : ℕ) (x : ZMod P) (ha : a ≤ P) :
    phase (P-a) x = conj (phase a x) := by
  simp only [phase,Nat.cast_sub ha,ZMod.natCast_self,zero_sub,neg_mul,map_neg_eq_conj]

theorem phase_sub (ha : a ≤ b) (x : ZMod P) :
    phase (b-a) x = phase b x * conj (phase a x) := by
  simp only [phase,Nat.cast_sub ha,sub_eq_add_neg,add_mul,neg_mul,map_add_eq_mul,map_neg_eq_conj]

theorem phase_origin (x : ZMod P) : phase 0 x = 1 := by simp [phase]

end
end A239428.Cyclic
