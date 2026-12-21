import Fluid

open Finset
namespace OrdinalSched
variable {m : ℕ}

-- Diagonal choice of a word approximated on each prefix by unbounded indices.
theorem diagonal (v : ℕ → ℕ → Fin m) :
    ∃ u : ℕ → Fin m, ∀ k B, ∃ n ≥ B, ∀ j < k, v n j = u j := by
  let Often := fun (a : ℕ → Fin m) (k : ℕ) => ∀ B, ∃ n ≥ B, ∀ j < k, v n j = a j
  let State := fun k => {a // Often a k}
  have step (k : ℕ) (s : State k) :
      ∃ t : State (k+1), ∀ j < k, t.val j = s.val j := by
    have pick : ∃ i, ∀ B, ∃ n ≥ B, (∀ j < k, v n j = s.val j) ∧ v n k = i := by
      by_contra! h
      choose bound hb using h
      obtain ⟨n,hn,he⟩ := s.property (univ.sup bound)
      exact hb (v n k) n ((le_sup (f := bound) (mem_univ _)).trans hn) he rfl
    obtain ⟨i,hi⟩ := pick
    let a := fun j => if j = k then i else s.val j
    refine ⟨⟨a,?_⟩,fun j hj => if_neg hj.ne⟩
    intro B
    obtain ⟨n,hn,he,eq⟩ := hi B
    refine ⟨n,hn,fun j hj => ?_⟩
    by_cases h : j = k
    · subst j; simpa [a] using eq
    · simpa [a,h] using he j (by omega)
  let S : ∀ k, State k := Nat.rec (motive := State)
    ⟨v 0,fun B => ⟨B,le_rfl,by simp⟩⟩ (fun k s => (step k s).choose)
  let u := fun j => (S (j+1)).val j
  have same (j k : ℕ) (hj : j < k) : (S k).val j = u j := by
    induction k with
    | zero => omega
    | succ k ih =>
      by_cases lt : j < k
      · exact ((step k (S k)).choose_spec j lt).trans (ih lt)
      · have eq : k = j := by omega
        subst k; rfl
  refine ⟨u,fun k B => ?_⟩
  obtain ⟨n,hn,he⟩ := (S k).property B
  exact ⟨n,hn,fun j hj => (he j hj).trans (same j k hj)⟩

theorem optimum (hm : 0 < m) :
    IsLeast {r | ∃ u : ℕ → Fin m, competitive u r} (ratio m) := by
  have near (n : ℕ) : ∃ v : ℕ → Fin m, competitive v (ratio m + 1 / ((n:ℝ)+1)) := by
    have ep : 0 < 1 / ((n:ℝ)+1) := by positivity
    obtain ⟨v,_,ok⟩ := short_word hm ep
    have hK : 0 < ⌈2*(m:ℝ)/(1/((n:ℝ)+1))⌉₊ := Nat.ceil_pos.mpr (by positivity)
    exact ⟨v,competitive_mono ok (add_le_add_left (share_lower hm hK) _)⟩
  choose v hv using near
  obtain ⟨u,hu⟩ := diagonal v
  have ok : competitive u (ratio m) := by
    apply normalized 0
    intro k _ p hp dec b fit i
    apply le_of_forall_pos_le_add
    intro ε ep
    obtain ⟨B,hB⟩ := exists_nat_one_div_lt ep
    obtain ⟨n,hn,he⟩ := hu k B
    have eq : work u k p i = work (v n) k p i := by
      apply sum_congr rfl
      intro j hj
      rw [he j (mem_range.mp hj)]
    rw [eq]
    apply (restrict k (hv n) p hp dec b fit i).trans
    have h : (B:ℝ)+1 ≤ (n:ℝ)+1 := by exact_mod_cast Nat.add_le_add_right hn 1
    exact add_le_add_right ((one_div_le_one_div_of_le (by positivity) h).trans hB.le) _
  exact ⟨⟨u,ok⟩,fun _ h => csInf_le
    ⟨0,by rintro _ ⟨_,h'⟩; exact horizon_zero (restrict 0 h')⟩ h⟩

#print axioms optimum
end OrdinalSched
