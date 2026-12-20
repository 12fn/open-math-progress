import Supports

noncomputable section
namespace Cel
variable {I : Type} [LinearOrder I] [OrderTop I] [Fintype I]

def toPoint (H : Heights I) (p : AllFits (terms H)) : {s // Good H s} :=
  ⟨pt p.val.1 p.val.2, fits_good H _ _ p.property⟩

lemma toPoint_bij (H : Heights I) : Function.Bijective (toPoint H) := by
  constructor
  · rintro ⟨⟨u,z⟩,hu⟩ ⟨⟨v,w⟩,hv⟩ e
    have he : pt u z = pt v w := congrArg Subtype.val e
    have eq (j : Axes I) : (u ((Pi.basisFun ℝ _) j),z j) = (v ((Pi.basisFun ℝ _) j),w j) := by
      rw [← evVar,← evVar]
      rcases j with i|i|i
      · exact congrArg (fun s => s.a i) he
      · exact congrArg (fun s => s.b i) he
      · exact congrArg (fun s => s.w i) he
    exact Subtype.ext (Prod.ext ((Pi.basisFun ℝ _).ext fun j => congrArg Prod.fst (eq j))
      (funext fun j => congrArg Prod.snd (eq j)))
  · rintro ⟨s,g⟩
    let d : Axes I → D := Sum.elim s.a (Sum.elim s.b s.w)
    let z := fun j => (d j).2
    let u := (Pi.basisFun ℝ (Axes I)).constr ℝ (fun j => (d j).1)
    have ev (j) : evHom u z (varT j) = d j := by
      rw [evVar]
      unfold u
      rw [Module.Basis.constr_basis]
    have e : pt u z = s := by
      apply Point.ext
      · exact (ev (.inl ⊤)).trans (g.a ⊤).top
      · exact (ev (.inr (.inl ⊤))).trans (g.b ⊤).top
      · exact funext fun i => ev (.inl i)
      · exact funext fun i => ev (.inr (.inl i))
      · exact funext fun i => ev (.inr (.inr i))
    have h : Good H (pt u z) := e.symm ▸ g
    exact ⟨⟨(u,z),fun j => (good_sharp H u z h j).tie⟩,Subtype.ext e⟩

/-- The actual Newton supports, with the distance rows scaled back up. -/
def supports (m : ℕ) := newton (terms (heights m)) scale

/-- Conjecture 1, arXiv:2106.11416, with n = m + 1.
The LHS is the alternating sum of Lebesgue volumes of Minkowski sums
of convex hulls, with the normalization of Bernshtein's theorem. -/
theorem mixed_volume (m : ℕ) :
    mv (supports m) = (9*((m:ℝ)+1)^2 + ((m:ℝ)+1) + 2) * 2^m := by
  let H := heights m
  let e := Equiv.ofBijective (toPoint H) (toPoint_bij H)
  have fg : Finite {s // Good H s} := finite_cells m
  have fa := Finite.of_equiv _ e.symm
  have h (j : Axes (Fin (m+1))) : 0 < scale j := by
    rcases j with i|i|i <;> norm_num [scale]
  have sc : (∏ j : Axes (Fin (m+1)), scale j) = (2:ℝ)^(m+1) := by
    rw [Fintype.prod_sum_type,Fintype.prod_sum_type]
    simp [scale]
  change mv (newton (terms H) scale) = _
  rw [rule (terms H) scale h (fun u hu => good_sharp H u 0 (fits_good H u 0 hu)),
    sc,Nat.card_congr e]
  have res := formula m
  unfold mixedCellSum at res
  exact_mod_cast res

#print axioms mixed_volume
end Cel
