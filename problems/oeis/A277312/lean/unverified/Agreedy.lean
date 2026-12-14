import Arain
namespace OMA.A277312
open Finset Filter Real ArithmeticFunction

def Allowed (s : Finset ℕ) (p : ℕ) :=
  (∃ k < p^2, k - carmichael k = p) → Avoids s p

lemma independent_insert {s : Finset ℕ} {p : ℕ} (hs : Independent s)
    (h2 : ∀ q ∈ s, 2 < q ∧ q < p) (hp : p.Prime) (hp2 : 2 < p) (ha : Allowed s p) :
    Independent (insert p s) := by
  intro q hq
  have hh : q.Prime ∧ 2 < q ∧ q ≤ p ∧ Allowed s q := by
    rcases mem_insert.mp hq with h | h
    · subst q; exact ⟨hp,hp2,le_rfl,ha⟩
    · exact ⟨(hs q h).1,(h2 q h).1,(h2 q h).2.le,(hs q h).2⟩
  obtain ⟨hpr,hq2,hqp,hallow⟩ := hh
  refine ⟨hpr,fun hw => ?_⟩
  obtain ⟨k,hk,he,hd⟩ := hallow hw
  refine ⟨k,hk,he,disjoint_left.mpr ?_⟩
  intro r hr hr'
  rcases mem_insert.mp hr' with h | h
  · have := witness_factor_lt hpr hq2 hk he hr
    omega
  · exact disjoint_left.mp hd hr h

lemma blocked_rainbow {p : ℕ} {C : Finset ℕ} {F : ℕ → Finset ℕ}
    (hc : C.Nonempty) (h : ¬ ∃ i ∈ C, Allowed (F i) p) : Rainbow C F p := by
  classical
  obtain ⟨i,hi⟩ := hc
  have hw : ∃ k < p^2, k - carmichael k = p := by
    by_contra hn
    exact h ⟨i,hi,fun he => (hn he).elim⟩
  obtain ⟨k,hk,he⟩ := hw
  refine ⟨k,hk,he,fun j hj => ?_⟩
  by_contra! hq
  exact h ⟨j,hj,fun _ => ⟨k,hk,he,disjoint_left.mpr hq⟩⟩

lemma greedy (C : Finset ℕ) (hc : C.Nonempty) (s : Finset ℕ)
    (hs : ∀ p ∈ s, Nat.Prime p ∧ 2 < p) :
    ∃ F : ℕ → Finset ℕ, Sep C F ∧ (∀ i ∈ C, F i ⊆ s ∧ Independent (F i)) ∧
      ∀ p ∈ s, p ∉ C.biUnion F → Rainbow C F p := by
  classical
  induction s using Finset.strongInductionOn with
  | _ s ih =>
    by_cases hne : s.Nonempty
    · let p := s.max' hne
      have hp : p ∈ s := max'_mem s hne
      have ha : ∀ q ∈ s.erase p, q < p := by
        intro q hq
        obtain ⟨hn,hm⟩ := mem_erase.mp hq
        exact lt_of_le_of_ne (le_max' s _ hm) hn
      obtain ⟨F,hF,hsub,hcov⟩ := ih (s.erase p) (erase_ssubset hp)
        (fun q hq => hs q (mem_of_mem_erase hq))
      have hmiss : ∀ i ∈ C, p ∉ F i := fun i hi hh =>
        notMem_erase _ _ ((hsub i hi).1 hh)
      by_cases h : ∃ i ∈ C, Allowed (F i) p
      · obtain ⟨i,hi,hallow⟩ := h
        let G := fun j => if j = i then insert p (F j) else F j
        have mono (j : ℕ) : F j ⊆ G j := by unfold G; split <;> simp
        refine ⟨G,?_,?_,?_⟩
        · intro j hj k hk hjk
          have hd := hF j hj k hk hjk
          unfold G
          split <;> split
          · exfalso; exact hjk (by simp_all)
          · exact disjoint_insert_left.mpr ⟨hmiss k hk,hd⟩
          · exact disjoint_insert_right.mpr ⟨hmiss j hj,hd⟩
          · exact hd
        · intro j hj
          have h1 := (hsub j hj).1.trans (erase_subset ..)
          unfold G
          split
          · rename_i he
            subst j
            refine ⟨insert_subset hp h1,independent_insert (hsub i hi).2 ?_
              (hs p hp).1 (hs p hp).2 hallow⟩
            exact fun q hq => ⟨(hs q (h1 hq)).2,ha q ((hsub i hi).1 hq)⟩
          · exact ⟨h1,(hsub j hj).2⟩
        · intro q hq hnot
          have hqp : q ≠ p := by
            rintro rfl
            exact hnot (mem_biUnion.mpr ⟨i,hi,by simp [G]⟩)
          have hnot' : q ∉ C.biUnion F := by
            intro hq'
            obtain ⟨j,hj,h⟩ := mem_biUnion.mp hq'
            exact hnot (mem_biUnion.mpr ⟨j,hj,mono j h⟩)
          obtain ⟨k,hk,he,hh⟩ := hcov q (mem_erase.mpr ⟨hqp,hq⟩) hnot'
          refine ⟨k,hk,he,fun j hj => ?_⟩
          obtain ⟨r,hr,hr'⟩ := hh j hj
          exact ⟨r,hr,mono j hr'⟩
      · refine ⟨F,hF,fun i hi => ⟨(hsub i hi).1.trans (erase_subset ..),(hsub i hi).2⟩,?_⟩
        intro q hq hnot
        by_cases hqp : q = p
        · exact hqp.symm ▸ blocked_rainbow hc h
        · exact hcov q (mem_erase.mpr ⟨hqp,hq⟩) hnot
    · rw [not_nonempty_iff_eq_empty.mp hne]
      refine ⟨fun _ => ∅,?_,?_,?_⟩ <;> simp [Sep,Independent]

#print axioms greedy
