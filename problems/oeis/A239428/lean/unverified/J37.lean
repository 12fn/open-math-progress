import J36
namespace A239428.Cyclic
open OMA.S_oeis_a239428 Finset ZMod AddChar
open scoped Classical ComplexConjugate
noncomputable section
variable {P : ℕ} [NeZero P] {A : Finset (ZMod P)} {L T : Finset ℕ} {a b m n k r d : ℕ}

variable {ι : Type*} [Fintype ι] {M : ι → Move P}

theorem mix_bound (hs : Separate A M) (hl : Fintype.card ι ≤ 32*d)
    (ha : A.Nonempty) (hd : P ≤ 2^d*A.card) :
    ∑ z, ‖mix A M d z‖ ≤ 7/4 := by
  have hh := sum_filter_add_sum_filter_not (univ : Finset (ZMod P)) (High A)
    (fun z => ‖mix A M d z‖)
  linarith only [hh,mix_high hs hl,mix_low ha hd M]

def evalAt (f : ZMod P → ℂ) (t : ZMod P) : ℂ := ∑ z, f z * stdAddChar (z*(-t))

theorem nonzero {f : ZMod P → ℂ} (h₀ : f 0 = 1) (h : ∑ z, ‖f z‖ ≤ 7/4)
    (t : ZMod P) : evalAt f t ≠ 0 := by
  let g := fun z => f z * stdAddChar (z*(-t))
  have hg : g 0 = 1 := by simp [g,h₀]
  have hn (z) : ‖g z‖ = ‖f z‖ := by rw [show g z = _ from rfl,norm_mul,norm_apply,mul_one]
  intro he
  have hh := add_sum_erase univ g (mem_univ 0)
  rw [hg,show ∑ z, g z = 0 from he] at hh
  have hs : ∑ z ∈ univ.erase 0, g z = -1 := by exact eq_neg_of_add_eq_zero_right hh
  have ht := norm_sum_le (univ.erase 0) g
  simp only [hn,hs,norm_neg,norm_one] at ht
  rw [← add_sum_erase univ (fun z => ‖f z‖) (mem_univ 0),h₀,norm_one] at h
  linarith

theorem mix_everywhere (hs : Separate A M) (hl : Fintype.card ι ≤ 32*d)
    (ha : A.Nonempty) (hd : P ≤ 2^d*A.card) (t : ZMod P) :
    evalAt (mix A M d) t ≠ 0 :=
  nonzero (mix_zero ha M d) (mix_bound hs hl ha hd) t

end
end A239428.Cyclic
