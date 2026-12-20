import Model
import Mathlib.RingTheory.MvPolynomial.MonomialOrder
import Mathlib.Data.Prod.Lex

noncomputable section
namespace Seven

abbrev E := Word7 →₀ ℕ
abbrev tie : MonomialOrder Word7 := MonomialOrder.lex
def Ranked (_ : Shape) := E

instance (T : Shape) : AddCommMonoid (Ranked T) := inferInstanceAs (AddCommMonoid E)

def back (T : Shape) : Ranked T ≃+ E where
  toFun x := x
  invFun x := x
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl

def rank (T : Shape) (x : Ranked T) : ℕ ×ₗ tie.syn :=
  toLex ((wt T (Finsupp.toMultiset (back T x))).toNat, tie.toSyn x)

instance (T : Shape) : LinearOrder (Ranked T) := LinearOrder.lift' (rank T) (by
  intro x y h
  exact tie.toSyn.injective (congrArg (fun a => (ofLex a).2) h))

instance (T : Shape) : WellFoundedLT (Ranked T) :=
  ⟨InvImage.wf (rank T) wellFounded_lt⟩

theorem ranked_le (T : Shape) (x y : Ranked T) : x ≤ y ↔
    wt T (Finsupp.toMultiset (back T x)) < wt T (Finsupp.toMultiset (back T y)) ∨
    wt T (Finsupp.toMultiset (back T x)) = wt T (Finsupp.toMultiset (back T y)) ∧ tie.toSyn (back T x) ≤ tie.toSyn (back T y) := by
  change rank T x ≤ rank T y ↔ _
  unfold rank
  rw [Prod.Lex.toLex_le_toLex]
  dsimp only
  have hx := wt_nonneg T (Finsupp.toMultiset (back T x))
  have hy := wt_nonneg T (Finsupp.toMultiset (back T y))
  apply or_congr
  · omega
  · exact and_congr (by omega) Iff.rfl

instance (T : Shape) : IsOrderedAddMonoid (Ranked T) where
  add_le_add_left x y h z := by
    rw [ranked_le] at h ⊢
    simp only [map_add,wt_add]
    rcases h with h|⟨e,h⟩
    · exact .inl (add_lt_add_left h _)
    · exact .inr ⟨congrArg (· + _) e, add_le_add_left h _⟩

def order (T : Shape) : MonomialOrder Word7 where
  syn := Ranked T
  toSyn := (back T).symm
  toSyn_monotone := by
    intro x y h
    rw [ranked_le]
    simp only [AddEquiv.apply_symm_apply]
    obtain ⟨z,hz⟩ := Multiset.le_iff_exists_add.mp (Finsupp.toMultiset_strictMono.monotone h)
    have hw : wt T x.toMultiset ≤ wt T y.toMultiset := by
      rw [hz,wt_add]
      exact le_add_of_nonneg_right (wt_nonneg T z)
    exact hw.lt_or_eq.imp_right (fun eq => ⟨eq, tie.toSyn_monotone h⟩)

theorem wt_le {T : Shape} {x y : E} (h : (order T).toSyn x ≤ (order T).toSyn y) :
    wt T x.toMultiset ≤ wt T y.toMultiset := by
  change ((back T).symm x ≤ (back T).symm y) at h
  rw [ranked_le] at h
  simp only [AddEquiv.apply_symm_apply] at h
  rcases h with h|⟨e,_⟩
  · exact h.le
  · exact e.le

theorem lt_order {T : Shape} {x y : E} (h : wt T x.toMultiset < wt T y.toMultiset) :
    (order T).toSyn x < (order T).toSyn y := lt_of_not_ge fun he => (not_le.mpr h) (wt_le he)

end Seven
