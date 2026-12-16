import BoundaryAudit

namespace OMA.S_oeis_a197988
open BoundaryAudit

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/9c78af60dc77f888606d0b5edc810fc1c735f783/proofs/oeis-a198016.lean (via LTS Wiki)
lemma boundary_curvature (p : ℕ) (word : List ℕ) (M : MapData)
    (hflip : ∀ d, M.flip (M.flip d)=d ∧ M.flip d≠d)
    (heuler : (orbits M.turn).card+(orbits (face M)).card=M.size/2+2)
    (hsimple : ∀ d e, (face M).SameCycle d e → M.turn.SameCycle d e → d=e)
    (hdegree : ∀ d, degree M d=3 ∨ (degree M d=2 ∧ ∃ e ∈ outside M, M.turn.SameCycle d e))
    (hfaces : ∀ F ∈ inside M, F.card=5 ∨ F.card=6)
    (hpent : ((inside M).filter (fun F => F.card=5)).card=p)
    (d : Fin M.size) (hd : d ∈ outside M)
    (hword : boundaryWord M d=word ∨ boundaryWord M d=word.reverse) :
    2*word.count 2+p=word.length+6 := by
  have hdegreeBoundary (e : Fin M.size) (he : degree M e = 2) :
      ∃ f ∈ outside M, M.turn.SameCycle e f := by
    rcases hdegree e with h₃ | ⟨_, hf⟩
    · omega
    · exact hf
  have hcount := (count_boundaryWord M d hd).trans (count_degreeTwo M hsimple hdegreeBoundary)
  have hcountWord : word.count 2 = ((orbits M.turn).filter (fun V => V.card = 2)).card := by
    rcases hword with hword | hword <;> simpa [hword] using hcount
  have hlength : word.length = (outside M).card := by
    have hlength' : (boundaryWord M d).length = (outside M).card := by simp [boundaryWord]
    rcases hword with hword | hword <;> simpa [hword] using hlength'
  have hvertexSizes (V : Finset (Fin M.size)) (hV : V ∈ orbits M.turn) :
      V.card = 2 ∨ V.card = 2 + 1 := by
    obtain ⟨e, _, rfl⟩ := Finset.mem_image.mp hV
    rcases hdegree e with he | ⟨he, _⟩
    · exact Or.inr he
    · exact Or.inl he
  have hvertices := sum_card_add_filter (orbits M.turn) 2 hvertexSizes
  rw [sum_card_orbits, ← hcountWord] at hvertices
  have hinside := sum_card_add_filter (inside M) 5 hfaces
  rw [hpent] at hinside
  have houtside : outside M ∈ orbits (face M) := orbit_mem_orbits _ _
  have hfaceDarts : (∑ F ∈ inside M, F.card) + (outside M).card = M.size := by
    rw [inside, Finset.sum_erase_add _ _ houtside, sum_card_orbits]
  have hfaceCount : (inside M).card + 1 = (orbits (face M)).card :=
    Finset.card_erase_add_one houtside
  have hflipPow : M.flip ^ 2 = 1 := by
    apply Equiv.ext
    intro e
    simpa [pow_two, Equiv.Perm.mul_apply] using (hflip e).1
  have hsupp : M.flip.support = Finset.univ := by
    ext e
    simp [(hflip e).2]
  have heven := Equiv.Perm.two_dvd_card_support hflipPow
  rw [hsupp, Finset.card_univ, Fintype.card_fin] at heven
  obtain ⟨edges, hedges⟩ := heven
  omega

lemma side_degree_excess (s : ℕ) : 2*(side s).count 2=(side s).length+1 := by
  simp [side,List.count_flatten,List.count_replicate,List.length_flatten,List.map_replicate]
  omega

lemma sides_degree_excess (ss : List ℕ) :
    2*(ss.flatMap side).count 2=(ss.flatMap side).length+ss.length := by
  induction ss with
  | nil => simp
  | cons s ss ih =>
    simp only [List.flatMap_cons,List.count_append,List.length_append,List.length_cons]
    have hh := side_degree_excess s
    omega

lemma pentagons_plus_sides (p : ℕ) (ss : List ℕ)
    (h : 2*(ss.flatMap side).count 2+p=(ss.flatMap side).length+6) :
    p+ss.length=6 := by
  have hh := sides_degree_excess ss
  omega

end OMA.S_oeis_a197988
