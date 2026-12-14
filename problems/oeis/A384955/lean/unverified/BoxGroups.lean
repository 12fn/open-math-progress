import Box

namespace OMA.DecimalMultinomial

def boxGroup (s u x w g : ℕ) : Bool :=
  (List.range w).all fun j =>
    let v := w*g+j
    if 4*s/9 < v then true else boxRow s u x v

theorem boxFromGroups (s u w g : ℕ) (hw : 0 < w) (hc : 4*s/9 < w*g)
    (h : ∀ x : Fin (s/7+1), ∀ k : Fin g, boxGroup s u x.val w k.val = true) :
    boxTable s u = true := by
  apply List.all_eq_true.mpr
  intro x hx
  apply List.all_eq_true.mpr
  intro v hv
  have hv' := List.mem_range.mp hv
  have hk : v/w < g := (Nat.div_lt_iff_lt_mul hw).mpr (by rw [Nat.mul_comm]; omega)
  have H := h ⟨x,List.mem_range.mp hx⟩ ⟨v/w,hk⟩
  have r := List.all_eq_true.mp H (v%w) (List.mem_range.mpr (Nat.mod_lt _ hw))
  dsimp only at r
  simpa only [Nat.div_add_mod, if_neg (by omega : ¬4*s/9 < v)] using r

end OMA.DecimalMultinomial
