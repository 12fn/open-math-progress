import Oriented
import InvolutionCount
import ReflectionArithmetic
namespace OMA.A198014Work
open OMA.S_oeis_a198014

def MirrorClasses (w : List ℕ) := Quotient (involutionSetoid (reflectClass w) (reflectClass_involutive w))

def mirrorClassesToClasses (w : List ℕ) : MirrorClasses w → Classes w :=
  Quotient.lift (forgetOrientation w) (by
    intro a b h
    rcases h with h | h
    · exact congrArg (forgetOrientation w) h
    · rw [h,forgetOrientation_reflect])

def classesToMirrorClasses (w : List ℕ) : Classes w → MirrorClasses w :=
  Quot.lift (fun P => Quotient.mk _ (Quotient.mk (orientedSetoid w) P)) (by
    intro P Q h
    apply Quotient.sound
    rcases (isomorphic_iff_oriented_or_mirror (fun d => (Q.property.1 d).1)).mp h with hp | hn
    · exact Or.inl (Quotient.sound hp)
    · exact Or.inr (Quotient.sound hn))

def classesEquivMirrorClasses (w : List ℕ) : Classes w ≃ MirrorClasses w where
  toFun := classesToMirrorClasses w
  invFun := mirrorClassesToClasses w
  left_inv q := by
    refine Quot.inductionOn q ?_
    intro P
    rfl
  right_inv q := by
    refine Quotient.inductionOn q ?_
    intro c
    refine Quotient.inductionOn c ?_
    intro P
    rfl

theorem forgetOrientation_surjective (w : List ℕ) : Function.Surjective (forgetOrientation w) := by
  intro q
  refine Quot.inductionOn q ?_
  intro P
  exact ⟨Quotient.mk (orientedSetoid w) P,rfl⟩

theorem classes_finite_of_oriented (w : List ℕ) [Finite (OrientedClasses w)] : Finite (Classes w) :=
  Finite.of_surjective (forgetOrientation w) (forgetOrientation_surjective w)

theorem count_by_reflection (w : List ℕ) [Finite (OrientedClasses w)] :
    Nat.card (OrientedClasses w) + Nat.card {c : OrientedClasses w // reflectClass w c=c} =
      2*Nat.card (Classes w) := by
  have hh := involution_quotient_count (reflectClass w) (reflectClass_involutive w)
  have heq := Nat.card_congr (classesEquivMirrorClasses w)
  change Nat.card (OrientedClasses w) + Nat.card {c : OrientedClasses w // reflectClass w c=c} =
    2*Nat.card (MirrorClasses w) at hh
  rw [← heq] at hh
  exact hh

theorem markedCount_pos {n : ℕ} (hn : 0<n) : 0 < markedCount n := by
  unfold markedCount
  apply Nat.div_pos
  · nlinarith [sq_nonneg n]
  · decide

theorem target_of_oriented_and_reflection_counts
    (hm : ∀ n : ℕ, 0<n → Nat.card (OrientedClasses (boundary n))=markedCount n)
    (hr : ∀ n : ℕ, 0<n →
      Nat.card {c : OrientedClasses (boundary n) // reflectClass (boundary n) c=c}=reflectedCount n) :
    (∀ n : ℕ, 0<n → Finite (Classes (boundary n))) ∧
      series * ((1-PowerSeries.X)^4*(1+PowerSeries.X)^2*(1+PowerSeries.X+PowerSeries.X^2)) =
        (3*PowerSeries.X^5+2*PowerSeries.X^4+5*PowerSeries.X^3+6*PowerSeries.X^2+6*PowerSeries.X+2)*PowerSeries.X := by
  apply target_iff_count_formula.mpr
  intro n hn
  letI : Finite (OrientedClasses (boundary n)) :=
    (Nat.card_pos_iff.mp ((hm n hn).symm ▸ markedCount_pos hn)).2
  have hh := count_by_reflection (boundary n)
  rw [hm n hn,hr n hn] at hh
  have hp := predicted_double n
  omega

end OMA.A198014Work
