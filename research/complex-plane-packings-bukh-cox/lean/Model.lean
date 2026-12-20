import Bridge

namespace Plane
open Complex
open scoped ComplexConjugate

theorem model_exists : ∃ Z, Model (Real.sqrt 3) Z := by
  obtain ⟨x,hx,hp,h0,h1,h2,h3,H⟩ := Lift.exists_twelve_system
  have sq := sqrtRow x hx H
  rw [← sq,Real.sqrt_sq hp.le]
  refine ⟨readZ x, ?_, ?_, ?_, ?_⟩
  · intro j
    fin_cases j
    · exact simple0 x hx H h0
    · exact simple1 x hx H h1
    · exact simple2 x hx H h2
    · exact simple3 x hx H h3
  · refine upper B0 _ _ _ sym0 ?_ (x 1) ?_ (target0 sq)
    · intro j k
      fin_cases j <;> fin_cases k <;> simp +decide only [true_implies, false_implies] <;>
        first | exact g000 x hx H | exact g001 x hx H | exact g002 x hx H |
          exact g011 x hx H | exact g012 x hx H | exact g022 x hx H
    · intro j
      unfold B0
      linear_combination
        conj (readZ x j 0) * dep00 x hx H +
        conj (readZ x j 8) * dep08 x hx H +
        conj (readZ x j 9) * dep09 x hx H
  · apply complete1
    intro j k
    fin_cases j <;> fin_cases k <;> simp +decide only [true_implies, false_implies] <;>
      first | exact g100 x hx H | exact g101 x hx H | exact g102 x hx H | exact g103 x hx H |
        exact g111 x hx H | exact g112 x hx H | exact g113 x hx H |
        exact g122 x hx H | exact g123 x hx H | exact g133 x hx H
  · refine upper B2 _ _ _ sym2 ?_ 0 ?_ (target2 _)
    · intro j k
      fin_cases j <;> fin_cases k <;> simp +decide only [true_implies, false_implies] <;>
        first | exact g200 x hx H | exact g201 x hx H | exact g202 x hx H |
          exact g211 x hx H | exact g212 x hx H | exact g222 x hx H
    · intro j
      unfold B2
      linear_combination
        conj (readZ x j 3) * dep23 x hx H +
        conj (readZ x j 6) * dep26 x hx H +
        conj (readZ x j 7) * dep27 x hx H

#print axioms Plane.model_exists
end Plane
