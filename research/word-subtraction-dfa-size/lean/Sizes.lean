import Words

namespace Subtraction

variable {α : Type} [DecidableEq α] {n : ℕ}

theorem distinctMoves (hn : 0 < n) : (base ++ wires.map (cost n)).Nodup := by
  apply List.Nodup.of_map (fun s => s%200)
  rw [List.map_append,List.map_map]
  have e : (wires.map ((fun s => s%200) ∘ cost n)) =
           (wires.map ((fun s => s%200) ∘ cost 1)) := by
    apply List.map_congr_left
    intro w hw
    have a := (wireCost hn hw).2.2
    have b := (wireCost (show 0 < 1 by decide) hw).2.2
    simp only [Function.comp_apply]
    omega
  rw [e]
  decide +kernel

omit [DecidableEq α] in
theorem wordInj (a : α) : Function.Injective (fun i => List.replicate i a) := by
  intro x y e
  simpa using congrArg List.length e

theorem exactCard (a : α) (hn : 0 < n) : (family a n).card = 122 := by
  rw [family,Finset.card_image_of_injective _ (wordInj a),rules,
    List.toFinset_card_of_nodup (distinctMoves hn),List.length_append,List.length_map]
  decide +kernel

theorem exactTotal (a : α) (hn : 0 < n) : totalLen (family a n) = 600*n + 11571 := by
  rw [totalLen,family,Finset.sum_image (wordInj a).injOn,rules,
      List.sum_toFinset _ (distinctMoves hn)]
  simp only [List.length_replicate]
  change (List.map id (base ++ wires.map (cost n))).sum = _
  rw [List.map_id,List.sum_append]
  rw [show base.sum = 10800 by decide +kernel]
  simp only [wires,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,cost,delay]
  omega

theorem exactMax (a : α) (_hn : 0 < n) : maxLen (family a n) = max 240 (200*n-18) := by
  rw [maxLen,family,Finset.sup_image]
  simp only [Function.comp_def,List.length_replicate]
  apply le_antisymm
  · apply Finset.sup_le
    intro s hs
    rcases mem_rules.mp hs with hb|⟨e,he,rfl⟩
    · have h := baseBounds hb
      omega
    simp only [wires,List.mem_cons,List.not_mem_nil,or_false] at he
    rcases he with h|h|h|h|h|h|h|h|h|h|h|h|h|h <;> subst e <;>
      simp [cost,delay] <;> omega
  · have h1 : 240 ∈ rules n :=
      mem_rules.mpr (.inr ⟨⟨0,40,.prev⟩,by simp [wires],rfl⟩)
    have h2 : 200*n-18 ∈ rules n :=
      mem_rules.mpr (.inr ⟨⟨188,170,.long⟩,by simp [wires],by simp [cost,delay]⟩)
    exact max_le (Finset.le_sup (f := fun i => i) h1) (Finset.le_sup (f := fun i => i) h2)

#print axioms exactCard
#print axioms exactTotal
#print axioms exactMax
end Subtraction
