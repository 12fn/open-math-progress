import Upper
import Witness
import Generated.All
namespace MM

theorem noBest : Closed [] := N0 rules

theorem four_collision (x y z w : Word)
    (hx : x.length = 7) (hy : y.length = 7) (hz : z.length = 7) (hw : w.length = 7) :
    ∃ s t : Word, s.length = 7 ∧ t.length = 7 ∧ s ≠ t ∧
      (∀ a : Colour, freq a s = freq a t) ∧
      answers [x,y,z,w] s = answers [x,y,z,w] t := by
  let p := matrix x y z w
  have u := hx.trans hy.symm
  have v := hx.trans hz.symm
  have r := hx.trans hw.symm
  have len : p.length = 7 := (matrix_len x y z w u v r).trans hx
  apply Classical.byContradiction
  intro no
  have good : Good p := by
    intro s t hs ht e
    apply Classical.byContradiction
    intro ne
    have counts (a : Colour) : freq a s = freq a t := by
      rw [← hist_eq a _ s hs,← hist_eq a _ t ht]
      exact e _ (by omega)
    refine no ⟨s,t,hs.trans len,ht.trans len,ne,counts,?_⟩
    obtain ⟨a,b,c,d⟩ := matrix_black x y z w s u v r
    obtain ⟨j,k,m,n⟩ := matrix_black x y z w t u v r
    unfold p at e
    simp only [answers,List.map_cons,List.map_nil,response,overlap,counts,
      ← a,← b,← c,← d,← j,← k,← m,← n,e 0 (by decide),e 1 (by decide),
      e 2 (by decide),e 3 (by decide)]
  obtain ⟨q,b⟩ := has_best p len (matrix_valid x y z w) good
  exact noBest q (by simpa)

theorem exact_minimum :
    (∃ qs : List Word, qs.length = 5 ∧ Solves qs) ∧
    (∀ qs : List Word, Solves qs → 5 ≤ qs.length) :=
  ⟨⟨five, rfl, five_solves⟩, no_short noBest⟩

#print axioms four_collision
#print axioms exact_minimum
#print axioms five_solves
end MM
