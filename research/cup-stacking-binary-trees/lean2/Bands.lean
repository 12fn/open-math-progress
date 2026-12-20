import Levels
import Primer89
import Primer90
import Primer199
import Primer200

namespace Cup.Large

lemma mid {w s F v} (st : IsState w s v)
    (h1 : v.n0+v.n1+v.n2+v.n3 ≤ F*v.n1)
    (h2 : v.n0+v.n1+v.n2+v.n3 ≤ F*v.n2) : Rich w s F := by
  have hw := st.1
  refine rich_of_state st (u := w-2) (by omega) (by omega) ?_ ?_
  · simp only [packets,Multiset.card_add,Multiset.card_replicate]
    apply h2.trans; apply Nat.mul_le_mul_left
    simp only [Multiset.count_add,Multiset.count_replicate_self]
    omega
  · rw [show w-2+1=w-1 by omega]
    simp only [packets,Multiset.card_add,Multiset.card_replicate]
    apply h1.trans; apply Nat.mul_le_mul_left
    simp only [Multiset.count_add,Multiset.count_replicate_self]
    omega

theorem donor89 : Rich 89 12 5 := mid Primer89 (by decide +kernel) (by decide +kernel)
theorem donor90 : Rich 90 12 5 := mid Primer90 (by decide +kernel) (by decide +kernel)
theorem donor199 : Rich 199 14 10 :=
  (mid Primer199 (F := 10) (by decide +kernel) (by decide +kernel)).lift (by decide)
theorem donor200 : Rich 200 14 10 := mid Primer200 (by decide +kernel) (by decide +kernel)

theorem resources (w : ℕ) (hw : 65536 ≤ w) : ∃ s F, Resources w (level w) s F := by
  induction w using Nat.strong_induction_on with
  | _ w ih =>
    by_cases e : w < 2^20
    · rw [level, if_pos e]
      exact ⟨_,_,small45 hw e donor90 donor89⟩
    by_cases f : w < 2^46
    · rw [level, if_neg e,if_pos f]
      exact ⟨_,_,small100 (by omega) f donor200 donor199⟩
    apply tower (by omega)
    intro v h₁ h₂
    obtain ⟨_,_,r⟩ := ih v h₂ h₁
    exact ⟨r.tall, band_step r⟩

/-- The large-weight band theorem of grind3, with at least two fifths
of the stacks at each of heights zero and one. -/
theorem bandTheorem (w : ℕ) (hw : 65536 ≤ w) :
    4*level w ≤ w ∧ Balanced w (level w) ∧ Band w 3 (level w) := by
  obtain ⟨_,_,r⟩ := resources w hw
  exact ⟨r.tall, band_step r, (band_step r).band⟩

end Cup.Large
#print axioms Cup.Large.bandTheorem
